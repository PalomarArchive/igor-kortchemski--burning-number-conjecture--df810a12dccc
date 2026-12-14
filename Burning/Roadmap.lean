/-
Executable interfaces for the graph and compact-tree covering statements.
The two targets are propositions. The implications below are conditional.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Burning

open Set
universe u

/-- Ignition at time i, starting at zero. Reachability matters for graph distance.
The graph convention follows FormalConjectures/Paper/BurningNumberConjecture.lean. -/
def Ignitions {V : Type*} (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + i.val < k

noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, Ignitions G x}

/-- Target 1.1, with the size threshold outside the graph quantifiers. -/
def GraphTarget : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.Connected → n₀ ≤ Fintype.card V →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

/-- On compact metric spaces this characterizes the real trees. See TreeBridge. -/
def TreeMetric (X : Type*) [MetricSpace X] : Prop :=
  (∀ a b c d : X, dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)) ∧
  ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2

section Geometry

variable {X : Type*} [MetricSpace X]

def span {n : ℕ} (x : Fin n → X) : Set X :=
  ⋃ i, ⋃ j, {z | dist (x i) z + dist z (x j) = dist (x i) (x j)}

/-- Start at x 0 and add the length needed to attach each subsequent point. -/
noncomputable def spanLength {n : ℕ} (x : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, Metric.infDist (x i.succ)
    (span (Fin.take (i.val + 1) (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) x))

/-- The upper-bound formulation avoids taking the real supremum of an unbounded set. -/
def LengthLE (S : Set X) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n+1) → X), (∀ i, x i ∈ S) → spanLength x ≤ L

def Covers (S : Set X) (k : ℕ) : Prop :=
  ∃ c : Fin k → X, (∀ j, c j ∈ S) ∧ ∀ x ∈ S, ∃ j, dist (c j) x ≤ (j.val : ℝ) + 1/2

/-- For a closed subtree, the two witnesses lie in distinct directions at z. -/
def core (S : Set X) (a : ℝ) : Set X :=
  {z ∈ S | ∃ x ∈ S, ∃ y ∈ S,
    dist x z + dist z y = dist x y ∧ a ≤ dist x z ∧ a ≤ dist z y}

def leaves (S : Set X) : Set X :=
  {z ∈ S | ∀ x ∈ S, ∀ y ∈ S, dist x z + dist z y = dist x y → z = x ∨ z = y}

/-- An upper bound by a finite witness handles infinite leaf sets safely. -/
def Few (S : Set X) (k : ℕ) : Prop :=
  ∃ t : Finset X, leaves (core S ((k : ℝ)/1024)) ⊆ (t : Set X) ∧
    10^8 * max 1 t.card ≤ k

/-- The marks may be interior points. Both subtractions are in ℝ. -/
def Many (S : Set X) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (t : Finset X), 1 ≤ d ∧ 10^30 * d ≤ k ∧ k ≤ t.card + d ∧
    (t : Set X) ⊆ S ∧
    (t : Set X).Pairwise fun x y => 2 * ((k : ℝ) - 1/2 - d) < dist x y

/-- The packing conclusion of 1.4 with ε = 10⁻³² implies the strict hypothesis
of 1.6. This threshold only pays for rounding d, not for compactness in §4. -/
theorem many_of_separated {S : Set X} {k : ℕ} (hk : 10^32 ≤ k)
    (t : Finset X) (ht : (t : Set X) ⊆ S)
    (hcard : (1 - 1 / 10^32 : ℝ) * k ≤ t.card)
    (hsep : (t : Set X).Pairwise fun x y => (2 - 1 / 10^32 : ℝ) * k ≤ dist x y) :
    Many S k := by
  let d := ⌈(1 / 10^32 : ℝ) * k⌉₊
  have hk' : (10 : ℝ)^32 ≤ k := by exact_mod_cast hk
  have hd : (1 / 10^32 : ℝ) * k ≤ d := Nat.le_ceil _
  have hu : (d : ℝ) < (1 / 10^32 : ℝ) * k + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨d, t, ?_, ?_, ?_, ht, ?_⟩
  · have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  · have : (10 : ℝ)^30 * d ≤ k := by linarith
    exact_mod_cast this
  · have : (k : ℝ) ≤ (t.card : ℝ) + d := by linarith
    exact_mod_cast this
  · intro x hx y hy hxy
    linarith [hsep hx hy hxy]

/-- A nonempty finite metric subtree in its ambient compact tree. -/
def Piece (S : Set X) (k : ℕ) : Prop :=
  S.Nonempty ∧ (∃ (n : ℕ) (x : Fin n → X), S = span x) ∧ LengthLE S ((k : ℝ)^2)

end Geometry

/-- Target 1.2. The same k₀ must work for all the trees. -/
def CompactTarget : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
    TreeMetric X → LengthLE (univ : Set X) ((k : ℝ)^2) → Covers (univ : Set X) k

/-- The consequence of 1.4 needed here, after fixing ε and B and choosing d. -/
def Alternative : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ {X : Type u} [MetricSpace X] [CompactSpace X],
    TreeMetric X → ∀ S : Set X, Piece S k → ¬ Covers S k → Few S k ∨ Many S k

/-- The two remaining hypotheses correspond to 1.5 and 1.6. -/
def FewCase : Prop :=
  ∀ k : ℕ, 10^9 ≤ k → ∀ {X : Type u} [MetricSpace X] [CompactSpace X],
    TreeMetric X → ∀ S : Set X, Piece S k → Few S k → Covers S k

def ManyCase : Prop :=
  ∀ k : ℕ, ∀ {X : Type u} [MetricSpace X] [CompactSpace X],
    TreeMetric X → ∀ S : Set X, Piece S k → Many S k → Covers S k

/-- A finite family of prescribed radii covers a compact space if it covers each finite demand set. -/
theorem compact_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : ℕ} (r : Fin k → ℝ)
    (h : ∀ t : Finset X, ∃ c : Fin k → X, ∀ x ∈ t, ∃ j, dist (c j) x ≤ r j) :
    ∃ c : Fin k → X, ∀ x : X, ∃ j, dist (c j) x ≤ r j := by
  let A (x : X) : Set (Fin k → X) := ⋃ j, {c | dist (c j) x ≤ r j}
  have closed (x : X) : IsClosed (A x) :=
    isClosed_iUnion_of_finite fun j =>
      isClosed_le ((continuous_apply j).dist continuous_const) continuous_const
  have finite (t : Finset X) : (univ ∩ ⋂ x ∈ t, A x).Nonempty := by
    obtain ⟨c, hc⟩ := h t
    exact ⟨c, mem_univ _, mem_iInter₂.mpr fun x hx => mem_iUnion.mpr (hc x hx)⟩
  obtain ⟨c, _, hc⟩ := isCompact_univ.inter_iInter_nonempty A closed finite
  exact ⟨c, fun x => mem_iUnion.mp (mem_iInter.mp hc x)⟩

theorem compact_of_cases (ha : Alternative.{u}) (hf : FewCase.{u}) (hm : ManyCase.{u}) :
    CompactTarget.{u} := by
  classical
  obtain ⟨K, hK⟩ := ha
  refine ⟨max K (10^9), ?_⟩
  intro k hk X _ _ ne hX hL
  obtain ⟨hk₁, hk₂⟩ := max_le_iff.mp hk
  suffices ∀ t : Finset X, ∃ c : Fin k → X, ∀ x ∈ t, ∃ j, dist (c j) x ≤ (j.val : ℝ) + 1/2 by
    obtain ⟨c, hc⟩ := compact_cover (fun j : Fin k => (j.val : ℝ) + 1/2) this
    exact ⟨c, fun _ => mem_univ _, fun x _ => hc x⟩
  intro t
  let a := Classical.choice ne
  let s := insert a t
  let x : Fin s.card → X := fun i => (s.equivFin.symm i).val
  have sub : ∀ y ∈ s, y ∈ span x := by
    intro y hy
    let i := s.equivFin ⟨y, hy⟩
    have xi : x i = y := by simp [x, i]
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i, by simp [xi]⟩⟩
  have hp : Piece (span x) k :=
    ⟨⟨a, sub a (Finset.mem_insert_self _ _)⟩, ⟨_, x, rfl⟩,
      fun n y _ => hL n y fun _ => mem_univ _⟩
  have cover : Covers (span x) k := by
    by_contra hn
    rcases hK k hk₁ hX _ hp hn with few | many
    · exact hn (hf k hk₂ hX _ hp few)
    · exact hn (hm k hX _ hp many)
  obtain ⟨c, _, hc⟩ := cover
  exact ⟨c, fun y hy => hc y (sub y (Finset.mem_insert_of_mem hy))⟩


/-- The outstanding geometric construction for §1.1. The metric realizes all
vertex distances, and every point is within half an edge of a vertex. -/
def Realization : Prop :=
  ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree → ∀ a : ℝ, 1 < a →
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nonempty X ∧
      TreeMetric X ∧ LengthLE (univ : Set X) (a * (Nat.card T.edgeSet : ℝ)) ∧
      ∃ f : V → X, (∀ u v, dist (f u) (f v) = a * (T.dist u v : ℝ)) ∧
        ∀ x : X, ∃ v, dist (f v) x ≤ a/2

/-- Rounding uses strict slack even for the ball of index zero. -/
theorem round_center (a : ℝ) (ha : 1 < a) (j D : ℕ)
    (h : a * (D : ℝ) ≤ a/2 + ((j : ℝ) + 1/2)) : D ≤ j := by
  by_contra! hD
  have h' : (j : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hD
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ a by linarith),
    mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α := ℝ) j)]

theorem graph_of_compact (ht : CompactTarget.{0}) (hr : Realization) : GraphTarget := by
  obtain ⟨K, hK⟩ := ht
  refine ⟨(max K 2)^2, ?_⟩
  intro V inst G hG hn
  let k := ⌈Real.sqrt (Fintype.card V)⌉₊
  have hkR : Real.sqrt (Fintype.card V) ≤ (k : ℝ) := Nat.le_ceil _
  have hs : Fintype.card V ≤ k^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hkR).2
  have hmax : max K 2 ≤ k := by nlinarith [hn.trans hs]
  obtain ⟨hk, h₂⟩ := max_le_iff.mp hmax
  obtain ⟨T, htg, htree⟩ := hG.exists_isTree_le
  obtain ⟨hc, he⟩ := SimpleGraph.isTree_iff_connected_and_card.mp htree
  rw [Nat.card_eq_fintype_card (α := V)] at he
  have hedges : (Nat.card T.edgeSet : ℝ) ≤ (k : ℝ)^2 - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast he.le.trans hs
  have hp : 0 < (k : ℝ)^2 - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h₂
    nlinarith
  let a := (k : ℝ)^2 / ((k : ℝ)^2 - 1)
  have ha : 1 < a := (one_lt_div hp).mpr (by linarith)
  have hprod : a * (Nat.card T.edgeSet : ℝ) ≤ (k : ℝ)^2 := calc
    _ ≤ a * ((k : ℝ)^2 - 1) := mul_le_mul_of_nonneg_left hedges (by linarith)
    _ = _ := div_mul_cancel₀ _ (ne_of_gt hp)
  obtain ⟨X, metric, hcompact, ne, hX, hL, f, hdist, hnear₀⟩ := hr T htree a ha
  obtain ⟨x, _, hx⟩ := hK k hk X hX (fun n y hy => (hL n y hy).trans hprod)
  choose near hnear using hnear₀
  have hw : ∃ seq : Fin k → V, Ignitions G seq := by
    refine ⟨fun i => near (x i.rev), ?_⟩
    intro v
    obtain ⟨j, hj⟩ := hx (f v) (mem_univ _)
    refine ⟨j.rev, hG _ _, ?_⟩
    simp only [Fin.rev_rev, Fin.val_rev]
    have hD : T.dist (near (x j)) v ≤ j.val := by
      apply round_center a ha
      rw [← hdist]
      exact (dist_triangle ..).trans (add_le_add (hnear _) hj)
    have hm := (hc (near (x j)) v).dist_anti htg
    omega
  exact Nat.sInf_le (s := {n | ∃ seq : Fin n → V, Ignitions G seq}) hw

theorem graph_of_cases (ha : Alternative.{0}) (hf : FewCase.{0}) (hm : ManyCase.{0})
    (hr : Realization) : GraphTarget :=
  graph_of_compact (compact_of_cases ha hf hm) hr

end Burning
