/-
Finite-list iteration of the balanced refinements of §8.2.  Roots are part of
the pieces: the root of a piece is its attachment to the suffix of the
assembly.  Thus a balanced two-child refinement can be flattened without
changing the assembly order.
-/
module

public import Burning.Explicit.BalancedRefinement
public import Burning.Explicit.RefinementBudget
public import Burning.MassLengthBridge
public import Burning.FiniteAtomicMass

@[expose] public section

namespace Burning.RefinementTree

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped ENNReal BigOperators

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- A finite-span compact piece with its attached finite measure and a root.
The deficit is part of the invariant, so unchanged pieces need no extra
nonnegativity hypothesis. -/
structure Piece (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] where
  carrier : Set X
  mass : Measure X
  root : X
  root_mem : root ∈ carrier
  compact : IsCompact carrier
  mass_finite : mass carrier ≠ ∞
  finiteSpan : ∃ (n : ℕ) (sample : Fin (n + 1) → X), carrier = RealTree.span sample
  deficit_nonneg :
    0 ≤ (RealTree.lengthMeasure X carrier).toReal - (mass carrier).toReal

namespace Piece

/-- Skeletal length of a measured piece. -/
noncomputable def length (p : Piece X) : ℝ :=
  (RealTree.lengthMeasure X p.carrier).toReal

/-- Length minus attached mass. -/
noncomputable def deficit (p : Piece X) : ℝ :=
  (RealTree.lengthMeasure X p.carrier).toReal - (p.mass p.carrier).toReal

theorem nonneg (p : Piece X) : 0 ≤ deficit p := p.deficit_nonneg

/-- The pieces refined at a level. -/
def NeedsCut (p : Piece X) : Prop :=
  FixedMesh.typicalDeficit < deficit p ∧ 24 < length p

end Piece

/-- A point assembly whose final root is recorded, and whose head root is its
attachment to the remainder. -/
inductive RootedAssembly : (List (Piece X)) → Set X → X → Prop
  | singleton (p : Piece X) : RootedAssembly [p] p.carrier p.root
  | adjoin {p : Piece X} {parts : List (Piece X)} {S : Set X} {r : X}
      (tail : RootedAssembly parts S r) (hinter : p.carrier ∩ S = {p.root}) :
      RootedAssembly (p :: parts) (p.carrier ∪ S) r

namespace RootedAssembly

theorem root_mem {parts : List (Piece X)} {S : Set X} {r : X}
    (h : RootedAssembly parts S r) : r ∈ S := by
  induction h with
  | singleton p => exact p.root_mem
  | adjoin _ _ ih => exact Or.inr ih

theorem toPointAssembly {parts : List (Piece X)} {S : Set X} {r : X}
    (h : RootedAssembly parts S r) : PointAssembly (parts.map Piece.carrier) S := by
  induction h with
  | singleton p => exact .singleton ⟨p.root, p.root_mem⟩
  | adjoin _ hinter ih => exact .adjoin _ ih hinter

/-- Append two rooted assemblies at the root of the first one. -/
theorem append {ps qs : List (Piece X)} {P Q : Set X} {r s : X}
    (hp : RootedAssembly ps P r) (hq : RootedAssembly qs Q s)
    (hrQ : r ∈ Q) (hinter : P ∩ Q = {r}) :
    RootedAssembly (ps ++ qs) (P ∪ Q) s := by
  induction hp generalizing Q with
  | singleton p =>
      exact .adjoin hq hinter
  | @adjoin a ts R r htail haR ih =>
      have hrR : r ∈ R := htail.root_mem
      have hRQ : R ∩ Q = {r} := by
        apply Set.Subset.antisymm
        · intro z hz
          have hz' : z ∈ (a.carrier ∪ R) ∩ Q := ⟨Or.inr hz.1, hz.2⟩
          rwa [hinter] at hz'
        · intro z hz
          rw [mem_singleton_iff] at hz
          subst z
          exact ⟨hrR, hrQ⟩
      have haRQ : a.carrier ∩ (R ∪ Q) = {a.root} := by
        apply Set.Subset.antisymm
        · intro z hz
          rcases hz.2 with hzR | hzQ
          · have hz' : z ∈ a.carrier ∩ R := ⟨hz.1, hzR⟩
            rwa [haR] at hz'
          · have hzr : z = r := by
              have hz' : z ∈ (a.carrier ∪ R) ∩ Q := ⟨Or.inl hz.1, hzQ⟩
              simpa only [hinter, mem_singleton_iff] using hz'
            have hr_a : r ∈ a.carrier := hzr ▸ hz.1
            have har : r ∈ a.carrier ∩ R := ⟨hr_a, hrR⟩
            have hra : r = a.root := by simpa only [haR, mem_singleton_iff] using har
            rw [mem_singleton_iff, hzr, hra]
        · intro z hz
          rw [mem_singleton_iff] at hz
          subst z
          have hh : a.root ∈ a.carrier ∩ R := by rw [haR]; exact mem_singleton _
          exact ⟨hh.1, Or.inl hh.2⟩
      simpa only [List.cons_append, Set.union_assoc] using
        RootedAssembly.adjoin (ih hq hrQ hRQ) haRQ

end RootedAssembly

/-- The result of refining one piece.  A cut has two children and an
unchanged piece has one.  Length is preserved exactly and deficits can only
decrease (by the cut atom in the geometric instance). -/
structure Refinement (p : Piece X) where
  children : List (Piece X)
  assembly : RootedAssembly children p.carrier p.root
  deficit_sum_le : (children.map Piece.deficit).sum ≤ p.deficit
  length_sum : (children.map Piece.length).sum = p.length
  child_length : p.NeedsCut → ∀ q ∈ children, q.length ≤ (2 / 3 : ℝ) * p.length
  cut_card : p.NeedsCut → children.length = 2
  uncut : ¬p.NeedsCut → children = [p]

namespace Refinement

private theorem le_sum_of_mem_real {l : List ℝ} (hn : ∀ x ∈ l, 0 ≤ x)
    {x : ℝ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · have hs : 0 ≤ l.sum := List.sum_nonneg fun z hz => hn z (List.mem_cons_of_mem _ hz)
        linarith [hn _ List.mem_cons_self]
      · have hrec := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz)) hx
        linarith [hn _ List.mem_cons_self]

/-- Every child has at most the parent's deficit. -/
theorem child_deficit_le {p : Piece X} (r : Refinement p)
    {q : Piece X} (hq : q ∈ r.children) : q.deficit ≤ p.deficit := by
  have hle : q.deficit ≤ (r.children.map Piece.deficit).sum := by
    apply le_sum_of_mem_real
    · intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact a.nonneg
    · exact List.mem_map_of_mem hq
  exact hle.trans r.deficit_sum_le

/-- One-point two-child data used to make a refinement. -/
structure BalancedCut (p : Piece X) where
  left : Piece X
  right : Piece X
  cutPoint : X
  left_root : left.root = cutPoint
  right_root : right.root = p.root
  union : left.carrier ∪ right.carrier = p.carrier
  inter : left.carrier ∩ right.carrier = {cutPoint}
  length_left : left.length ≤ (2 / 3 : ℝ) * p.length
  length_right : right.length ≤ (2 / 3 : ℝ) * p.length
  length_sum : left.length + right.length = p.length
  deficit_sum_le : left.deficit + right.deficit ≤ p.deficit

namespace BalancedCut

variable {p : Piece X}

/-- A two-child cut is a rooted local assembly, with the right child carrying
the incoming root. -/
theorem assembly (c : BalancedCut p) :
    RootedAssembly [c.left, c.right] p.carrier p.root := by
  rw [← c.right_root, ← c.union]
  apply RootedAssembly.adjoin (p := c.left) (RootedAssembly.singleton c.right)
  simpa only [c.left_root] using c.inter

/-- Package a two-child balanced cut as a refinement. -/
def toRefinement (c : BalancedCut p) (hp : p.NeedsCut) : Refinement p where
  children := [c.left, c.right]
  assembly := c.assembly
  deficit_sum_le := by simpa only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] using c.deficit_sum_le
  length_sum := by simpa only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] using c.length_sum
  child_length := by
    intro _ q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact c.length_left
    · exact c.length_right
  cut_card := by intro _; rfl
  uncut := by intro h; exact (h hp).elim

/-- Do not change a piece which does not need a cut. -/
def keep (p : Piece X) (hp : ¬p.NeedsCut) : Refinement p where
  children := [p]
  assembly := .singleton p
  deficit_sum_le := by simp
  length_sum := by simp
  child_length := by intro h; exact (hp h).elim
  cut_card := by intro h; exact (hp h).elim
  uncut := by intro _; rfl

end BalancedCut

/-- Choose the checked two-child callback exactly on the long atypical pieces. -/
noncomputable def ofBalancedCut
    (cut : ∀ p : Piece X, p.NeedsCut → BalancedCut p) (p : Piece X) : Refinement p := by
  classical
  by_cases hp : p.NeedsCut
  · exact (cut p hp).toRefinement hp
  · exact BalancedCut.keep p hp

end Refinement

/-- Simultaneously refine every member of a finite list. -/
noncomputable def refineList (rule : ∀ p : Piece X, Refinement p)
    (ps : List (Piece X)) : List (Piece X) :=
  ps.flatMap fun p => (rule p).children

/-- Iterate simultaneous refinement level by level. -/
noncomputable def iterate (rule : ∀ p : Piece X, Refinement p) :
    ℕ → List (Piece X) → List (Piece X)
  | 0, ps => ps
  | n + 1, ps => refineList rule (iterate rule n ps)

/-- Number of long atypical cuts in a level. -/
noncomputable def cutCount (ps : List (Piece X)) : ℕ := by
  classical
  exact (ps.filter fun p => p.NeedsCut).length

/-- Sum of the deficits in a finite list. -/
noncomputable def totalDeficit (ps : List (Piece X)) : ℝ :=
  (ps.map Piece.deficit).sum

/-- Sum of skeletal lengths in a finite list. -/
noncomputable def totalLength (ps : List (Piece X)) : ℝ :=
  (ps.map Piece.length).sum

namespace RefinementTreeProofs

variable (rule : ∀ p : Piece X, Refinement p)

theorem refineList_assembly {ps : List (Piece X)} {S : Set X} {r : X}
    (h : RootedAssembly ps S r) :
    RootedAssembly (refineList rule ps) S r := by
  induction h with
  | singleton p => simpa [refineList] using (rule p).assembly
  | @adjoin p parts S r htail hinter ih =>
      change RootedAssembly ((rule p).children ++ refineList rule parts)
        (p.carrier ∪ S) r
      apply RootedAssembly.append (rule p).assembly ih ?_ hinter
      have hp : p.root ∈ p.carrier ∩ S := by rw [hinter]; exact mem_singleton _
      exact hp.2

theorem iterate_assembly {ps : List (Piece X)} {S : Set X} {r : X}
    (h : RootedAssembly ps S r) (n : ℕ) :
    RootedAssembly (iterate rule n ps) S r := by
  induction n with
  | zero => exact h
  | succ n ih => exact refineList_assembly rule ih

theorem refineList_length (ps : List (Piece X)) :
    (refineList rule ps).length = ps.length + cutCount ps := by
  classical
  induction ps with
  | nil => simp [refineList, cutCount]
  | cons p ps ih =>
      change ((rule p).children ++ refineList rule ps).length =
        (p :: ps).length + cutCount (p :: ps)
      rw [List.length_append, ih]
      by_cases hp : p.NeedsCut
      · have hc := (rule p).cut_card hp
        simp [cutCount, hp, hc] ; omega
      · have hc := (rule p).uncut hp
        simp [cutCount, hp, hc] ; omega

theorem totalDeficit_refineList_le (ps : List (Piece X)) :
    totalDeficit (refineList rule ps) ≤ totalDeficit ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
      simp only [totalDeficit, refineList, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      exact add_le_add (rule p).deficit_sum_le ih

theorem totalLength_refineList (ps : List (Piece X)) :
    totalLength (refineList rule ps) = totalLength ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [totalLength, refineList, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [(rule p).length_sum, ih]

theorem totalDeficit_iterate_le (n : ℕ) (ps : List (Piece X)) :
    totalDeficit (iterate rule n ps) ≤ totalDeficit ps := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (totalDeficit_refineList_le rule _).trans ih

theorem totalLength_iterate (n : ℕ) (ps : List (Piece X)) :
    totalLength (iterate rule n ps) = totalLength ps := by
  induction n with
  | zero => rfl
  | succ n ih => exact (totalLength_refineList rule _).trans ih

theorem mem_refineList_of_typical {p : Piece X} (hd : p.deficit ≤ FixedMesh.typicalDeficit)
    {ps : List (Piece X)} (hp : p ∈ ps) : p ∈ refineList rule ps := by
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, ?_⟩
  have hnc : ¬p.NeedsCut := fun h => (not_lt_of_ge hd h.1)
  rw [(rule p).uncut hnc]
  exact List.mem_singleton_self p

theorem mem_iterate_of_typical {p : Piece X} (hd : p.deficit ≤ FixedMesh.typicalDeficit)
    {ps : List (Piece X)} (hp : p ∈ ps) (n : ℕ) : p ∈ iterate rule n ps := by
  induction n with
  | zero => exact hp
  | succ n ih => exact mem_refineList_of_typical rule hd ih

private theorem typicalDeficit_mul_cutCount_le (ps : List (Piece X)) :
    (cutCount ps : ℝ) * FixedMesh.typicalDeficit ≤ totalDeficit ps := by
  classical
  induction ps with
  | nil => norm_num [cutCount, totalDeficit]
  | cons p ps ih =>
      by_cases hp : p.NeedsCut
      · simp [cutCount, totalDeficit, hp] at ih ⊢
        nlinarith [hp.1]
      · simp [cutCount, totalDeficit, hp] at ih ⊢
        nlinarith [p.nonneg]

/-- At every level the number of new pieces is bounded by the common
atypical-cut budget `cutRate * k`. -/
theorem cutCount_le (ps : List (Piece X)) (k : ℝ)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k) :
    (cutCount ps : ℝ) ≤ FixedMesh.cutRate * k := by
  have hδ : 0 < FixedMesh.typicalDeficit := by norm_num [FixedMesh.typicalDeficit]
  have hc := (typicalDeficit_mul_cutCount_le ps).trans hsum
  unfold FixedMesh.cutRate
  rw [show 14 * FixedMesh.mesh / FixedMesh.typicalDeficit * k =
    (14 * FixedMesh.mesh * k) / FixedMesh.typicalDeficit by ring]
  exact (le_div_iff₀ hδ).2 hc

theorem iterate_length_le (n : ℕ) (ps : List (Piece X)) (k : ℝ)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k) :
    ((iterate rule n ps).length : ℝ) ≤
      ps.length + n * FixedMesh.cutRate * k := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      have hd : totalDeficit (iterate rule n ps) ≤ 14 * FixedMesh.mesh * k :=
        (totalDeficit_iterate_le rule n ps).trans hsum
      have hc := cutCount_le (iterate rule n ps) k hd
      rw [iterate, refineList_length]
      push_cast
      nlinarith

/-- The one-step length invariant for atypical pieces: either they are already
short, or they inherit the geometric decay of an ancestor's length. -/
def ShortOrDecayed (B : ℝ) (n : ℕ) (ps : List (Piece X)) : Prop :=
  ∀ q ∈ ps, FixedMesh.typicalDeficit < q.deficit →
    q.length ≤ 24 ∨ q.length ≤ B * (2 / 3 : ℝ) ^ n

theorem shortOrDecayed_zero {B : ℝ} {ps : List (Piece X)}
    (hB : ∀ p ∈ ps, p.length ≤ B) : ShortOrDecayed B 0 ps := by
  intro p hp _
  exact Or.inr (by simpa using hB p hp)

theorem shortOrDecayed_refineList {B : ℝ} {n : ℕ} {ps : List (Piece X)}
    (h : ShortOrDecayed B n ps) : ShortOrDecayed B (n + 1) (refineList rule ps) := by
  intro q hq hqbad
  obtain ⟨p, hp, hqchildren⟩ := List.mem_flatMap.mp hq
  have hpbad : FixedMesh.typicalDeficit < p.deficit :=
    hqbad.trans_le ((rule p).child_deficit_le hqchildren)
  by_cases hcut : p.NeedsCut
  · have hqlen := (rule p).child_length hcut q hqchildren
    rcases h p hp hpbad with hp24 | hpdec
    · left
      calc
        q.length ≤ (2 / 3 : ℝ) * p.length := hqlen
        _ ≤ (2 / 3 : ℝ) * 24 := mul_le_mul_of_nonneg_left hp24 (by norm_num)
        _ ≤ 24 := by norm_num
    · right
      calc
        q.length ≤ (2 / 3 : ℝ) * p.length := hqlen
        _ ≤ (2 / 3 : ℝ) * (B * (2 / 3 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hpdec (by norm_num)
        _ = B * (2 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  · have hunch := (rule p).uncut hcut
    have hqp : q = p := by simpa [hunch] using hqchildren
    subst q
    exact Or.inl (le_of_not_gt fun hlong => hcut ⟨hpbad, hlong⟩)

theorem shortOrDecayed_iterate {B : ℝ} {ps : List (Piece X)}
    (hB : ∀ p ∈ ps, p.length ≤ B) (n : ℕ) :
    ShortOrDecayed B n (iterate rule n ps) := by
  induction n with
  | zero => exact shortOrDecayed_zero hB
  | succ n ih => exact shortOrDecayed_refineList rule ih

/-- After 87 levels every remaining atypical piece has length at most 24. -/
theorem final_atypical_length_le {ps : List (Piece X)}
    (hL : ∀ p ∈ ps, p.length ≤ 4 * FixedMesh.pieceLength) :
    ∀ q ∈ iterate rule 87 ps, FixedMesh.typicalDeficit < q.deficit → q.length ≤ 24 := by
  intro q hq hqbad
  rcases shortOrDecayed_iterate rule hL 87 q hq hqbad with h24 | hdec
  · exact h24
  · exact hdec.trans FixedMesh.refinement_depth.le

/-- Final count bound, including all 87 per-level cut budgets. -/
theorem final_count_lt {ps : List (Piece X)} {k : ℝ} (hk : 0 < k)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k)
    (hcount : (ps.length : ℝ) ≤ k / FixedMesh.pieceLength) :
    ((iterate rule 87 ps).length : ℝ) < 7 * FixedMesh.shortCoreScale * k := by
  apply FixedMesh.refined_count_lt hk
  exact (iterate_length_le rule 87 ps k hsum).trans
    (add_le_add hcount le_rfl)

private theorem sum_fin_get (ps : List (Piece X)) (f : Piece X → ℝ) :
    (∑ i : Fin ps.length, f (ps.get i)) = (ps.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The final atypical length sum in the finite-index form used directly by
`RefinementBudget`. -/
theorem final_atypical_length_sum_lt {ps : List (Piece X)} {k : ℝ} (hk : 0 < k)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k)
    (hL : ∀ p ∈ ps, p.length ≤ 4 * FixedMesh.pieceLength) :
    let qs := iterate rule 87 ps
    (∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
      FixedMesh.typicalDeficit < (qs.get i).deficit), (qs.get i).length) <
        2 * FixedMesh.shortCoreScale * k := by
  classical
  let qs := iterate rule 87 ps
  let l : Fin qs.length → ℝ := fun i => (qs.get i).length
  let d : Fin qs.length → ℝ := fun i => (qs.get i).deficit
  have hn : ∀ i, 0 ≤ d i := fun i => (qs.get i).nonneg
  have hs : (∑ i, d i) ≤ 14 * FixedMesh.mesh * k := by
    change (∑ i : Fin qs.length, Piece.deficit (qs.get i)) ≤ _
    rw [sum_fin_get]
    exact (totalDeficit_iterate_le rule 87 ps).trans hsum
  have hl : ∀ i, FixedMesh.typicalDeficit < d i → l i ≤ 24 := by
    intro i hi
    exact final_atypical_length_le rule hL (qs.get i) (List.get_mem _ _) hi
  exact FixedMesh.final_atypical_length_lt l d hk hn hs hl

/-- The 87-level refinement in one interface: the final list is again a
point assembly, preserves total length and every chosen initial typical
piece, and satisfies the deficit, count, and atypical-length bounds. -/
theorem eightySeven_refinement (rule : ∀ p : Piece X, Refinement p)
    {ps : List (Piece X)} {S : Set X} {r : X} {k : ℝ}
    (hk : 0 < k) (ha : RootedAssembly ps S r)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k)
    (hL : ∀ p ∈ ps, p.length ≤ 4 * FixedMesh.pieceLength)
    (hcount : (ps.length : ℝ) ≤ k / FixedMesh.pieceLength)
    {p₀ : Piece X} (hp₀ : p₀ ∈ ps) (htyp₀ : p₀.deficit ≤ FixedMesh.typicalDeficit) :
    let qs := iterate rule 87 ps
    PointAssembly (qs.map Piece.carrier) S ∧
    totalLength qs = totalLength ps ∧
    totalDeficit qs ≤ 14 * FixedMesh.mesh * k ∧
    p₀ ∈ qs ∧
    (qs.length : ℝ) < 7 * FixedMesh.shortCoreScale * k ∧
    (∀ q ∈ qs, FixedMesh.typicalDeficit < q.deficit → q.length ≤ 24) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
      FixedMesh.typicalDeficit < (qs.get i).deficit), (qs.get i).length) <
        2 * FixedMesh.shortCoreScale * k := by
  dsimp only
  exact ⟨(iterate_assembly rule ha 87).toPointAssembly,
    totalLength_iterate rule 87 ps,
    (totalDeficit_iterate_le rule 87 ps).trans hsum,
    mem_iterate_of_typical rule htyp₀ hp₀ 87,
    final_count_lt rule hk hsum hcount,
    final_atypical_length_le rule hL,
    final_atypical_length_sum_lt rule hk hsum hL⟩

end RefinementTreeProofs

namespace Refinement

/-- The balanced finite-span split, with child masses obtained by restriction.
The separate `hnonneg` premise is exactly the common-price mass estimate at
radius one for children longer than eight. -/
theorem nonempty_balancedCut (h : TreeMetric X) (p : Piece X) (hp : 24 < p.length)
    (hnonneg : ∀ {P Q : Set X} {x : X}, P ∪ Q = p.carrier → P ∩ Q = {x} →
      8 < (RealTree.lengthMeasure X P).toReal →
      8 < (RealTree.lengthMeasure X Q).toReal →
      0 ≤ BalancedRefinement.deficit (p.mass.restrict P) P ∧
      0 ≤ BalancedRefinement.deficit (p.mass.restrict Q) Q) :
    Nonempty (BalancedCut p) := by
  obtain ⟨n, sample, hspan⟩ := p.finiteSpan
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hr : p.root ∈ RealTree.span sample := hspan ▸ p.root_mem
  have hparent : RealTree.lengthMeasure X p.carrier ≠ ∞ := by
    rw [hspan]
    change RealTree.lengthMeasure X (span sample) ≠ ∞
    rw [length_span h]
    exact ENNReal.ofReal_ne_top
  obtain ⟨x, P, Q, pSample, qSample, hP, hQ, hrQ, hxP, hxQ, hunion, hinter,
      hPlo, hPhi, hQlo, hQhi⟩ :=
    BalancedRefinement.exists_rooted_balanced_refinement h sample hr
      (by linarith) (by
        change (RealTree.lengthMeasure X (span sample)).toReal =
          (RealTree.lengthMeasure X p.carrier).toReal
        rw [hspan]
        have heq : span sample = RealTree.span sample := rfl
        exact congrArg (fun T : Set X => (RealTree.lengthMeasure X T).toReal) heq)
  have hPcomp : IsCompact P := by
    rw [hP]
    exact RealTree.isCompact_span h.1 hseg pSample
  have hQcomp : IsCompact Q := by
    rw [hQ]
    exact RealTree.isCompact_span h.1 hseg qSample
  have hunion' : P ∪ Q = p.carrier := by
    apply hunion.trans
    exact hspan.symm
  have hPsub : P ⊆ p.carrier := by rw [← hunion']; exact subset_union_left
  have hQsub : Q ⊆ p.carrier := by rw [← hunion']; exact subset_union_right
  have hPfinite : RealTree.lengthMeasure X P ≠ ∞ :=
    ((measure_mono hPsub).trans_lt hparent.lt_top).ne
  have hQfinite : RealTree.lengthMeasure X Q ≠ ∞ :=
    ((measure_mono hQsub).trans_lt hparent.lt_top).ne
  have hmassP : (p.mass.restrict P) P ≠ ∞ := by
    rw [Measure.restrict_apply hPcomp.isClosed.measurableSet, inter_self]
    exact ((measure_mono hPsub).trans_lt p.mass_finite.lt_top).ne
  have hmassQ : (p.mass.restrict Q) Q ≠ ∞ := by
    rw [Measure.restrict_apply hQcomp.isClosed.measurableSet, inter_self]
    exact ((measure_mono hQsub).trans_lt p.mass_finite.lt_top).ne
  have hP8 : 8 < (RealTree.lengthMeasure X P).toReal := by linarith
  have hQ8 : 8 < (RealTree.lengthMeasure X Q).toReal := by linarith
  have hmn := hnonneg hunion' hinter hP8 hQ8
  let left : Piece X :=
    { carrier := P
      mass := p.mass.restrict P
      root := x
      root_mem := hxP
      compact := hPcomp
      mass_finite := hmassP
      finiteSpan := ⟨n, pSample, hP⟩
      deficit_nonneg := hmn.1 }
  let right : Piece X :=
    { carrier := Q
      mass := p.mass.restrict Q
      root := p.root
      root_mem := hrQ
      compact := hQcomp
      mass_finite := hmassQ
      finiteSpan := ⟨n, qSample, hQ⟩
      deficit_nonneg := hmn.2 }
  have hlength : left.length + right.length = p.length := by
    have hadd := measure_union_add_inter (μ := RealTree.lengthMeasure X) P
      hQcomp.isClosed.measurableSet
    rw [hunion', hinter, skeletal_length_singleton h x, add_zero] at hadd
    have haddR := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hPfinite hQfinite] at haddR
    change (RealTree.lengthMeasure X P).toReal +
      (RealTree.lengthMeasure X Q).toReal = p.length
    change (RealTree.lengthMeasure X p.carrier).toReal =
      (RealTree.lengthMeasure X P).toReal + (RealTree.lengthMeasure X Q).toReal at haddR
    exact haddR.symm
  have hdef := BalancedRefinement.deficit_restrict_add_deficit_sub_atom h p.mass
    hPcomp hQcomp hunion' hinter p.mass_finite hparent
  refine ⟨{
    left := left
    right := right
    cutPoint := x
    left_root := rfl
    right_root := rfl
    union := hunion'
    inter := hinter
    length_left := by change (RealTree.lengthMeasure X P).toReal ≤ _; linarith
    length_right := by change (RealTree.lengthMeasure X Q).toReal ≤ _; linarith
    length_sum := hlength
    deficit_sum_le := ?_ }⟩
  change BalancedRefinement.deficit (p.mass.restrict P) P +
    BalancedRefinement.deficit (p.mass.restrict Q) Q ≤
      BalancedRefinement.deficit p.mass p.carrier
  rw [hdef]
  linarith [ENNReal.toReal_nonneg (a := p.mass {x})]

end Refinement

/-- The mass estimate at radius one is precisely nonnegativity of the deficit.
This is the checked callback normally used for both children of a balanced
cut when their common price has integral at most one. -/
theorem deficit_nonneg_of_commonPrice (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ∀ x ∈ S, ∀ s ∈ Ioo 0 1, (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume)
    (hL : RealTree.lengthMeasure X S ≠ ∞) (hprimitive : PriceCalculus.primitive M 1 ≤ 1)
    (h8 : 8 < (RealTree.lengthMeasure X S).toReal) :
    0 ≤ BalancedRefinement.deficit σ S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hb := mass_bound_subtree_of_finiteAtomic h hS hne hconv σ hprice hInt
    (finiteAtomicEstimate (treeMetric_subtype h hconv)) hL zero_lt_one le_rfl
    (by linarith : 2 * (1 : ℝ) ≤ (RealTree.lengthMeasure X S).toReal)
  have hm : (σ S).toReal ≤ (RealTree.lengthMeasure X S).toReal := by
    calc
      (σ S).toReal = (σ S).toReal * (1 : ℝ) ^ 2 := by ring
      _ ≤ (RealTree.lengthMeasure X S).toReal * PriceCalculus.primitive M 1 := hb
      _ ≤ (RealTree.lengthMeasure X S).toReal * 1 :=
        mul_le_mul_of_nonneg_left hprimitive ENNReal.toReal_nonneg
      _ = (RealTree.lengthMeasure X S).toReal := mul_one _
  exact sub_nonneg.mpr hm

end Burning.RefinementTree

namespace Burning.RefinementTree

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped ENNReal BigOperators

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

namespace Piece

/-- A finite mass supported on the piece and satisfying the common price.
Finiteness makes the restriction comparison meaningful in `ENNReal.toReal`;
support is the invariant for pieces which remain unchanged. -/
def Priced (M : ℝ → ℝ) (p : Piece X) : Prop :=
  IsFiniteMeasure p.mass ∧ p.mass = p.mass.restrict p.carrier ∧
    ∀ x ∈ p.carrier, ∀ s ∈ Ioo 0 1, (p.mass (closedBall x s)).toReal ≤ M s

/-- Restriction to a subset of the carrier preserves the common price. -/
theorem Priced.restrict {M : ℝ → ℝ} {p : Piece X} (hp : p.Priced M)
    {S : Set X} (hS : S ⊆ p.carrier) :
    ∀ x ∈ S, ∀ s ∈ Ioo 0 1,
      ((p.mass.restrict S) (closedBall x s)).toReal ≤ M s := by
  let : IsFiniteMeasure p.mass := hp.1
  intro x hx s hs
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.restrict_le_self (μ := p.mass) (s := S) _)).trans (hp.2.2 x (hS hx) s hs)

end Piece

namespace EightySevenPrice

def Child (M : ℝ → ℝ) (p q : Piece X) : Prop :=
  q.Priced M ∧ q.carrier ⊆ p.carrier ∧ q.mass = p.mass.restrict q.carrier

theorem supported_of_mass_eq {p q : Piece X}
    (hmass : q.mass = p.mass.restrict q.carrier) :
    q.mass = q.mass.restrict q.carrier := by
  calc
    q.mass = p.mass.restrict q.carrier := hmass
    _ = (p.mass.restrict q.carrier).restrict q.carrier :=
      (Measure.restrict_restrict_of_subset Subset.rfl).symm
    _ = q.mass.restrict q.carrier := congrArg (fun μ : Measure X => μ.restrict q.carrier) hmass.symm

end EightySevenPrice

namespace Refinement

/-- A balanced split whose priced children have the declared restricted masses.
Unpriced pieces get zero-deficit children; this supplies a total rule without
making any price assertion about those children. -/
theorem exists_eightySeven_pricedCut (h : TreeMetric X) {M : ℝ → ℝ}
    (hmono : Monotone M) (hprimitive : PriceCalculus.primitive M 1 ≤ 1)
    (p : Piece X) (hp : 24 < p.length) :
    ∃ c : BalancedCut p, p.Priced M →
      EightySevenPrice.Child M p c.left ∧ EightySevenPrice.Child M p c.right := by
  classical
  obtain ⟨n, sample, hspan⟩ := p.finiteSpan
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hr : p.root ∈ RealTree.span sample := hspan ▸ p.root_mem
  have hparent : RealTree.lengthMeasure X p.carrier ≠ ∞ := by
    rw [hspan]
    change RealTree.lengthMeasure X (span sample) ≠ ∞
    rw [length_span h]
    exact ENNReal.ofReal_ne_top
  obtain ⟨x, P, Q, pSample, qSample, hP, hQ, hrQ, hxP, hxQ, hunion, hinter,
      hPlo, hPhi, hQlo, hQhi⟩ :=
    BalancedRefinement.exists_rooted_balanced_refinement h sample hr
      (by linarith) (by
        change (RealTree.lengthMeasure X (span sample)).toReal =
          (RealTree.lengthMeasure X p.carrier).toReal
        rw [hspan]
        exact congrArg (fun T : Set X => (RealTree.lengthMeasure X T).toReal) rfl)
  have hPcomp : IsCompact P := by
    rw [hP]
    exact RealTree.isCompact_span h.1 hseg pSample
  have hQcomp : IsCompact Q := by
    rw [hQ]
    exact RealTree.isCompact_span h.1 hseg qSample
  have hPconv : ∀ a ∈ P, ∀ b ∈ P, RealTree.segment a b ⊆ P := by
    intro a ha b hb
    rw [hP] at ha hb ⊢
    exact RealTree.segment_subset_span h.1 hseg pSample ha hb
  have hQconv : ∀ a ∈ Q, ∀ b ∈ Q, RealTree.segment a b ⊆ Q := by
    intro a ha b hb
    rw [hQ] at ha hb ⊢
    exact RealTree.segment_subset_span h.1 hseg qSample ha hb
  have hunion' : P ∪ Q = p.carrier := hunion.trans hspan.symm
  have hPsub : P ⊆ p.carrier := by rw [← hunion']; exact subset_union_left
  have hQsub : Q ⊆ p.carrier := by rw [← hunion']; exact subset_union_right
  have hPfinite : RealTree.lengthMeasure X P ≠ ∞ :=
    ((measure_mono hPsub).trans_lt hparent.lt_top).ne
  have hQfinite : RealTree.lengthMeasure X Q ≠ ∞ :=
    ((measure_mono hQsub).trans_lt hparent.lt_top).ne
  have hpP : p.mass P ≠ ∞ := ((measure_mono hPsub).trans_lt p.mass_finite.lt_top).ne
  have hpQ : p.mass Q ≠ ∞ := ((measure_mono hQsub).trans_lt p.mass_finite.lt_top).ne
  let μP : Measure X := if p.Priced M then p.mass.restrict P else (RealTree.lengthMeasure X).restrict P
  let μQ : Measure X := if p.Priced M then p.mass.restrict Q else (RealTree.lengthMeasure X).restrict Q
  have hmassP : μP P ≠ ∞ := by
    dsimp only [μP]
    split_ifs
    · rwa [Measure.restrict_apply hPcomp.isClosed.measurableSet, inter_self]
    · rwa [Measure.restrict_apply hPcomp.isClosed.measurableSet, inter_self]
  have hmassQ : μQ Q ≠ ∞ := by
    dsimp only [μQ]
    split_ifs
    · rwa [Measure.restrict_apply hQcomp.isClosed.measurableSet, inter_self]
    · rwa [Measure.restrict_apply hQcomp.isClosed.measurableSet, inter_self]
  have hP8 : 8 < (RealTree.lengthMeasure X P).toReal := by linarith
  have hQ8 : 8 < (RealTree.lengthMeasure X Q).toReal := by linarith
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hPnonneg : 0 ≤ BalancedRefinement.deficit μP P := by
    dsimp only [μP]
    split_ifs with hprice
    · let : IsFiniteMeasure (p.mass.restrict P) := isFiniteMeasure_restrict.mpr hpP
      exact deficit_nonneg_of_commonPrice h hPcomp ⟨x, hxP⟩ hPconv _
        (hprice.restrict hPsub) hInt hPfinite hprimitive hP8
    · simp [BalancedRefinement.deficit,
        Measure.restrict_apply hPcomp.isClosed.measurableSet]
  have hQnonneg : 0 ≤ BalancedRefinement.deficit μQ Q := by
    dsimp only [μQ]
    split_ifs with hprice
    · let : IsFiniteMeasure (p.mass.restrict Q) := isFiniteMeasure_restrict.mpr hpQ
      exact deficit_nonneg_of_commonPrice h hQcomp ⟨p.root, hrQ⟩ hQconv _
        (hprice.restrict hQsub) hInt hQfinite hprimitive hQ8
    · simp [BalancedRefinement.deficit,
        Measure.restrict_apply hQcomp.isClosed.measurableSet]
  let left : Piece X :=
    { carrier := P
      mass := μP
      root := x
      root_mem := hxP
      compact := hPcomp
      mass_finite := hmassP
      finiteSpan := ⟨n, pSample, hP⟩
      deficit_nonneg := hPnonneg }
  let right : Piece X :=
    { carrier := Q
      mass := μQ
      root := p.root
      root_mem := hrQ
      compact := hQcomp
      mass_finite := hmassQ
      finiteSpan := ⟨n, qSample, hQ⟩
      deficit_nonneg := hQnonneg }
  have hadd := measure_union_add_inter (μ := RealTree.lengthMeasure X) P
    hQcomp.isClosed.measurableSet
  rw [hunion', hinter, skeletal_length_singleton h x, add_zero] at hadd
  have haddR := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hPfinite hQfinite] at haddR
  change (RealTree.lengthMeasure X p.carrier).toReal =
    (RealTree.lengthMeasure X P).toReal + (RealTree.lengthMeasure X Q).toReal at haddR
  have hlength : left.length + right.length = p.length := by
    change (RealTree.lengthMeasure X P).toReal +
      (RealTree.lengthMeasure X Q).toReal =
        (RealTree.lengthMeasure X p.carrier).toReal
    exact haddR.symm
  have hdef := BalancedRefinement.deficit_restrict_add_deficit_sub_atom h p.mass
    hPcomp hQcomp hunion' hinter p.mass_finite hparent
  refine ⟨{
    left := left
    right := right
    cutPoint := x
    left_root := rfl
    right_root := rfl
    union := hunion'
    inter := hinter
    length_left := by change (RealTree.lengthMeasure X P).toReal ≤ _; linarith
    length_right := by change (RealTree.lengthMeasure X Q).toReal ≤ _; linarith
    length_sum := hlength
    deficit_sum_le := ?_ }, ?_⟩
  · change BalancedRefinement.deficit μP P + BalancedRefinement.deficit μQ Q ≤
      BalancedRefinement.deficit p.mass p.carrier
    by_cases hprice : p.Priced M
    · rw [show μP = p.mass.restrict P by simp [μP, hprice],
        show μQ = p.mass.restrict Q by simp [μQ, hprice], hdef]
      linarith [ENNReal.toReal_nonneg (a := p.mass {x})]
    · have hPdef : BalancedRefinement.deficit μP P = 0 := by
        simp [μP, hprice, BalancedRefinement.deficit,
          Measure.restrict_apply hPcomp.isClosed.measurableSet]
      have hQdef : BalancedRefinement.deficit μQ Q = 0 := by
        simp [μQ, hprice, BalancedRefinement.deficit,
          Measure.restrict_apply hQcomp.isClosed.measurableSet]
      rw [hPdef, hQdef, add_zero]
      exact p.nonneg
  · intro hprice
    constructor
    · have hmass : μP = p.mass.restrict P := by simp [μP, hprice]
      have hpnonneg : IsFiniteMeasure μP := by rw [hmass]; exact isFiniteMeasure_restrict.mpr hpP
      refine ⟨⟨hpnonneg, ?_, ?_⟩, hPsub, hmass⟩
      · change μP = μP.restrict P
        rw [hmass, Measure.restrict_restrict_of_subset Subset.rfl]
      · change ∀ a ∈ P, ∀ s ∈ Ioo 0 1, (μP (closedBall a s)).toReal ≤ M s
        simpa only [hmass] using hprice.restrict hPsub
    · have hmass : μQ = p.mass.restrict Q := by simp [μQ, hprice]
      have hqnonneg : IsFiniteMeasure μQ := by rw [hmass]; exact isFiniteMeasure_restrict.mpr hpQ
      refine ⟨⟨hqnonneg, ?_, ?_⟩, hQsub, hmass⟩
      · change μQ = μQ.restrict Q
        rw [hmass, Measure.restrict_restrict_of_subset Subset.rfl]
      · change ∀ a ∈ Q, ∀ s ∈ Ioo 0 1, (μQ (closedBall a s)).toReal ≤ M s
        simpa only [hmass] using hprice.restrict hQsub

end Refinement

namespace EightySevenPrice

noncomputable def rule (h : TreeMetric X) {M : ℝ → ℝ}
    (hmono : Monotone M) (hprimitive : PriceCalculus.primitive M 1 ≤ 1) :
    ∀ p : Piece X, Refinement p :=
  Refinement.ofBalancedCut fun p hp =>
    (Refinement.exists_eightySeven_pricedCut h hmono hprimitive p hp.2).choose

theorem rule_children (h : TreeMetric X) {M : ℝ → ℝ}
    (hmono : Monotone M) (hprimitive : PriceCalculus.primitive M 1 ≤ 1)
    {p : Piece X} (hp : p.Priced M)
    {q : Piece X} (hq : q ∈ (EightySevenPrice.rule h hmono hprimitive p).children) :
    q.Priced M ∧ q.mass = q.mass.restrict q.carrier ∧
      q.carrier ⊆ p.carrier ∧ q.mass = p.mass.restrict q.carrier := by
  classical
  by_cases hcut : p.NeedsCut
  · simp only [EightySevenPrice.rule, Refinement.ofBalancedCut, hcut] at hq
    let c := (Refinement.exists_eightySeven_pricedCut h hmono hprimitive p hcut.2).choose
    have hc := (Refinement.exists_eightySeven_pricedCut h hmono hprimitive p
      hcut.2).choose_spec hp
    change q ∈ [c.left, c.right] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hc.1.1, EightySevenPrice.supported_of_mass_eq hc.1.2.2, hc.1.2.1, hc.1.2.2⟩
    · have hq' : q = c.right := by simpa using hq
      subst q
      exact ⟨hc.2.1, EightySevenPrice.supported_of_mass_eq hc.2.2.2, hc.2.2.1, hc.2.2.2⟩
  · simp only [EightySevenPrice.rule, Refinement.ofBalancedCut, hcut] at hq
    change q ∈ [p] at hq
    have hqp : q = p := by simpa using hq
    subst q
    exact ⟨hp, hp.2.1, Subset.rfl, hp.2.1⟩

theorem mem_iterate_priced (h : TreeMetric X) {M : ℝ → ℝ}
    (hmono : Monotone M) (hprimitive : PriceCalculus.primitive M 1 ≤ 1)
    (n : ℕ) {ps : List (Piece X)}
    (hprice : ∀ p ∈ ps, p.Priced M)
    {q : Piece X} (hq : q ∈ iterate (EightySevenPrice.rule h hmono hprimitive) n ps) :
    q.Priced M ∧ q.mass = q.mass.restrict q.carrier ∧
      ∃ p ∈ ps, q.carrier ⊆ p.carrier ∧ q.mass = p.mass.restrict q.carrier := by
  induction n generalizing ps q with
  | zero =>
      exact ⟨hprice q hq, (hprice q hq).2.1, q, hq, Subset.rfl, (hprice q hq).2.1⟩
  | succ n ih =>
      obtain ⟨p, hp, hqchildren⟩ := List.mem_flatMap.mp hq
      have hparent := ih hprice (q := p) hp
      have hchild := EightySevenPrice.rule_children h hmono hprimitive hparent.1 hqchildren
      refine ⟨hchild.1, hchild.2.1, ?_⟩
      obtain ⟨a, ha, hsub, hmass⟩ := hparent.2.2
      refine ⟨a, ha, hchild.2.2.1.trans hsub, ?_⟩
      calc
        q.mass = p.mass.restrict q.carrier := hchild.2.2.2
        _ = (a.mass.restrict p.carrier).restrict q.carrier :=
          congrArg (fun μ : Measure X => μ.restrict q.carrier) hmass
        _ = a.mass.restrict q.carrier :=
          Measure.restrict_restrict_of_subset hchild.2.2.1

end EightySevenPrice

namespace RefinementTreeProofs

/-- The common-price 87-level refinement, with restricted-mass origins. -/
theorem eightySeven_refinement_of_price (h : TreeMetric X) {M : ℝ → ℝ}
    (hmono : Monotone M) (hprimitive : PriceCalculus.primitive M 1 ≤ 1)
    {ps : List (Piece X)} {S : Set X} {r : X} {k : ℝ}
    (hk : 0 < k) (ha : RootedAssembly ps S r)
    (hsum : totalDeficit ps ≤ 14 * FixedMesh.mesh * k)
    (hL : ∀ p ∈ ps, p.length ≤ 4 * FixedMesh.pieceLength)
    (hcount : (ps.length : ℝ) ≤ k / FixedMesh.pieceLength)
    {p₀ : Piece X} (hp₀ : p₀ ∈ ps) (htyp₀ : p₀.deficit ≤ FixedMesh.typicalDeficit)
    (hprice : ∀ p ∈ ps, p.Priced M) :
    let qs := iterate (EightySevenPrice.rule h hmono hprimitive) 87 ps
    PointAssembly (qs.map Piece.carrier) S ∧
    totalLength qs = totalLength ps ∧
    totalDeficit qs ≤ 14 * FixedMesh.mesh * k ∧
    p₀ ∈ qs ∧
    (qs.length : ℝ) < 7 * FixedMesh.shortCoreScale * k ∧
    (∀ q ∈ qs, FixedMesh.typicalDeficit < q.deficit → q.length ≤ 24) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin qs.length =>
      FixedMesh.typicalDeficit < (qs.get i).deficit), (qs.get i).length) <
        2 * FixedMesh.shortCoreScale * k ∧
    (∀ q ∈ qs, q.Priced M) ∧
    (∀ q ∈ qs, ∃ p ∈ ps, q.carrier ⊆ p.carrier ∧
      q.mass = p.mass.restrict q.carrier) := by
  have hmain := eightySeven_refinement (EightySevenPrice.rule h hmono hprimitive)
    hk ha hsum hL hcount hp₀ htyp₀
  dsimp only at hmain ⊢
  rcases hmain with ⟨hassembly, hlength, hdeficit, hmem, hcard, hbad, hbadSum⟩
  refine ⟨hassembly, hlength, hdeficit, hmem, hcard, hbad, hbadSum, ?_, ?_⟩
  · intro q hq
    exact (EightySevenPrice.mem_iterate_priced h hmono hprimitive 87 hprice hq).1
  · intro q hq
    exact (EightySevenPrice.mem_iterate_priced h hmono hprimitive 87 hprice hq).2.2

end RefinementTreeProofs
end Burning.RefinementTree
