/-
The extremal exchange argument for the two mark families in §7.2.

The old family is length-maximal and the new family is length-maximal and,
subject to that, has maximal intersection with the old family.  A singleton
occupant of an old private tree can therefore be exchanged for the old mark.
-/
module

public import Burning.Geometry.TerminalBranches
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Burning.ThresholdMarkExchange

open Set Metric BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

universe u v w

variable {X : Type u} {ι : Type v} {κ : Type w} [MetricSpace X]

/-- Skeletal length of the finite marked hull. -/
noncomputable def hullLength [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (mark : ι → X) : ℝ :=
  (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal

/-- Pairwise distances strictly larger than `sep`. -/
def Separated (sep : ℝ) [Fintype ι] (mark : ι → X) : Prop :=
  ∀ j k, j ≠ k → sep < dist (mark j) (mark k)

/-- Cardinality of the intersection of two families, regarded as sets of
points.  Using ranges rather than labels also handles duplicated indices. -/
noncomputable def intersectionCard [Fintype ι] [Fintype κ]
    (mark : ι → X) (oldMark : κ → X) : ℕ :=
  (Set.range mark ∩ Set.range oldMark).ncard

/-- The lexicographic optimization used for `W0`: first cardinality, then
hull length. -/
def CardinalityHullMaximal {σ : Type*} (cardinality : σ → ℕ) (hull : σ → ℝ) (s : σ) : Prop :=
  (∀ t, cardinality t ≤ cardinality s) ∧
    ∀ t, cardinality t = cardinality s → hull t ≤ hull s

/-- The lexicographic optimization used for `W`: cardinality and hull length,
then intersection with `W0`. -/
def CardinalityHullIntersectionMaximal {σ : Type*} (cardinality : σ → ℕ)
    (hull : σ → ℝ) (intersection : σ → ℕ) (s : σ) : Prop :=
  CardinalityHullMaximal cardinality hull s ∧
    ∀ t, cardinality t = cardinality s → hull t = hull s → intersection t ≤ intersection s

private theorem exists_max_value {σ α : Type*} [Finite σ] [Nonempty σ] [LinearOrder α]
    (f : σ → α) : ∃ s, ∀ t, f t ≤ f s := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image f
    ⟨Classical.choice (inferInstance : Nonempty σ), Finset.mem_univ _⟩
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- A finite nonempty family has a cardinality-then-hull maximizer. -/
theorem exists_cardinalityHullMaximal {σ : Type*} [Finite σ] [Nonempty σ]
    (cardinality : σ → ℕ) (hull : σ → ℝ) :
    ∃ s, CardinalityHullMaximal cardinality hull s := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_max_value cardinality
  let E := {s : σ // cardinality s = cardinality s₀}
  let _ : Nonempty E := ⟨⟨s₀, rfl⟩⟩
  obtain ⟨⟨s, hs⟩, hmax⟩ := exists_max_value (fun t : E => hull t.val)
  refine ⟨s, ?_, ?_⟩
  · intro t
    exact (hs₀ t).trans_eq hs.symm
  · intro t ht
    exact hmax ⟨t, ht.trans hs⟩

/-- A finite nonempty family has a cardinality, hull, and tertiary-score
maximizer.  Taking the tertiary score to be intersection with `W0` gives the
choice of `W` in §7.2. -/
theorem exists_cardinalityHullIntersectionMaximal {σ : Type*} [Finite σ] [Nonempty σ]
    (cardinality : σ → ℕ) (hull : σ → ℝ) (intersection : σ → ℕ) :
    ∃ s, CardinalityHullIntersectionMaximal cardinality hull intersection s := by
  classical
  obtain ⟨s₀, hs₀card, hs₀hull⟩ := exists_cardinalityHullMaximal cardinality hull
  let E := {s : σ // cardinality s = cardinality s₀ ∧ hull s = hull s₀}
  let _ : Nonempty E := ⟨⟨s₀, rfl, rfl⟩⟩
  obtain ⟨⟨s, hsc, hsh⟩, hmax⟩ := exists_max_value (fun t : E => intersection t.val)
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro t
    exact (hs₀card t).trans_eq hsc.symm
  · intro t ht
    exact (hs₀hull t (ht.trans hsc)).trans_eq hsh.symm
  · intro t ht hh
    exact hmax ⟨t, ht.trans hsc, hh.trans hsh⟩

/-- The per-tree length cost in §7.2.  The input `hcost` combines the
traversal bound with removal of the part lying in the old hull; the remaining
arithmetic gives `t R_* / 3`. -/
theorem multi_occupancy_cost_le_off_hull {inner cap off : ℝ} (t : ℕ)
    (ht : 2 ≤ t) (hcap : 0 ≤ cap) (hscale : 5 * cap ≤ 6 * inner)
    (hcost : (t : ℝ) * inner - cap ≤ off) : (t : ℝ) * cap / 3 ≤ off := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have h₁ : 0 ≤ (t : ℝ) * (6 * inner - 5 * cap) :=
    mul_nonneg ht0 (by linarith)
  have h₂ : 0 ≤ ((t : ℝ) - 2) * cap := mul_nonneg (by linarith) hcap
  nlinarith

/- Replacing a point cannot decrease the intersection by more than its own
old membership; if that point was new and the replacement is old, the gain is
strict. -/
theorem intersectionCard_lt_update [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CompactSpace X] (mark : ι → X) (oldMark : κ → X) (j : ι) (i : κ)
    (hnew : mark j ∉ Set.range oldMark)
    (hunique : ∀ k, k ≠ j → mark k ≠ oldMark i) :
    intersectionCard mark oldMark < intersectionCard (Function.update mark j (oldMark i)) oldMark := by
  classical
  simp only [intersectionCard]
  let I := Set.range mark ∩ Set.range oldMark
  let old := oldMark i
  have hfin : I.Finite := (Set.finite_range mark).inter_of_left (Set.range oldMark)
  have hnot : old ∉ I := by
    intro h
    obtain ⟨j', hj'⟩ := h.1
    have hright : mark j' ∈ Set.range oldMark := by
      rw [hj']
      exact h.2
    by_cases hjj : j' = j
    · subst j'
      exact hnew hright
    · exact hunique j' hjj hj'
  have hsub : insert old I ⊆
      Set.range (Function.update mark j old) ∩ Set.range oldMark := by
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨⟨j, Function.update_self _ _ _⟩, ⟨i, rfl⟩⟩
    · obtain ⟨j', rfl⟩ := hx.1
      have hjj : j' ≠ j := by
        intro he
        subst j'
        exact hnew hx.2
      exact ⟨⟨j', by simp only [Function.update_of_ne hjj]⟩, hx.2⟩
  have hfin' : (Set.range (Function.update mark j old) ∩ Set.range oldMark).Finite :=
    (Set.finite_range (Function.update mark j old)).inter_of_left (Set.range oldMark)
  change I.ncard < (Set.range (Function.update mark j old) ∩ Set.range oldMark).ncard
  have hcard := Set.ncard_le_ncard hsub hfin'
  rw [Set.ncard_insert_of_notMem hnot hfin] at hcard
  omega

namespace CappedTerminalSites

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype κ] [DecidableEq κ]
variable {oldMark : ι → X} {oldCap : ℝ}
variable (d : Burning.CappedTerminalSites oldMark oldCap)

omit [MeasurableSpace X] [BorelSpace X] [Fintype κ] [DecidableEq κ] in
/-- Distances from a new mark in an old private tree to any ambient point
outside that tree do not decrease when it is replaced by the old mark. -/
theorem dist_oldMark_le_of_height_of_not_mem
    (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hsep : Separated (2 * oldCap) oldMark) {j : ι} {x : X}
    (hx : x ∈ d.privateTree tree ambient j)
    (hheight : dist x (d.site j) ≤ d.stemLength j) {q : X}
    (hq : q ∈ ambient) (hnot : q ∉ d.privateTree tree ambient j) :
    dist x q ≤ dist (oldMark j) q := by
  have hold : oldMark j ∈ d.privateTree tree ambient j :=
    d.stem_subset_privateTree tree hF j (RealTree.left_mem_segment _ _)
  change dist x (d.site j) ≤ dist (oldMark j) (d.site j) at hheight
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees (ambient := ambient) tree hsep] at hq
  rcases hq with hq | hq
  · have hx' := d.dist_privateTree_to_connectorWithGrafts tree hsep hx hq
    have hold' := d.dist_privateTree_to_connectorWithGrafts tree hsep hold hq
    rw [hx', hold']
    linarith
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hq
    have hlj : l ≠ j := by
      intro he
      subst l
      exact hnot hl
    have hx' := d.dist_between_privateTrees tree hsep (i := j) (j := l) hlj.symm hx hl
    have hold' := d.dist_between_privateTrees tree hsep (i := j) (j := l) hlj.symm hold hl
    rw [hx', hold']
    linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- Replacing the singleton occupant preserves the new separation hypothesis. -/
theorem separated_update_oldMark
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X} {sep : ℝ}
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hsepOld : Separated (2 * oldCap) oldMark)
    (hsep : Separated sep mark) (hmark : ∀ k, mark k ∈ ambient)
    {j : κ} {i : ι} (hj : mark j ∈ d.privateTree tree ambient i)
    (hheight : dist (mark j) (d.site i) ≤ d.stemLength i)
    (hsingle : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i) :
    Separated sep (Function.update mark j (oldMark i)) := by
  intro a b hab
  by_cases ha : a = j
  · subst a
    simp only [Function.update_self, Function.update_of_ne hab.symm]
    exact (hsep j b hab).trans_le
      (dist_oldMark_le_of_height_of_not_mem d tree hF hsepOld hj hheight (hmark b) (hsingle b hab.symm))
  by_cases hb : b = j
  · subst b
    simp only [Function.update_self, Function.update_of_ne ha]
    rw [dist_comm (mark a) (oldMark i)]
    calc
      sep < dist (mark a) (mark j) := hsep a j ha
      _ = dist (mark j) (mark a) := dist_comm _ _
      _ ≤ dist (oldMark i) (mark a) :=
        dist_oldMark_le_of_height_of_not_mem d tree hF hsepOld hj hheight (hmark a) (hsingle a ha)
  simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hsep a b hab

/-- §7.2's singleton-private-tree assertion.  `hHull` is the concrete §6.1
single-mark hull-replacement estimate; `hmax` and `htie` are the finite
extremal comparisons for `W`. -/
theorem eq_oldMark_of_singleton
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X} {sep : ℝ}
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hsepOld : Separated (2 * oldCap) oldMark)
    (hsep : Separated sep mark) (hsepPos : 0 < sep) (hmark : ∀ k, mark k ∈ ambient)
    {j : κ} {i : ι} (hj : mark j ∈ d.privateTree tree ambient i)
    (hheight : dist (mark j) (d.site i) ≤ d.stemLength i)
    (hsingle : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i)
    (hHull : hullLength mark ≤ hullLength (Function.update mark j (oldMark i)))
    (hmax : Separated sep (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) ≤ hullLength mark)
    (htie : Separated sep (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) = hullLength mark →
      intersectionCard (Function.update mark j (oldMark i)) oldMark ≤ intersectionCard mark oldMark) :
    mark j = oldMark i := by
  have hsep' := separated_update_oldMark d tree hF hsepOld hsep hmark hj hheight hsingle
  have hlen := le_antisymm (hmax hsep') hHull
  have hcard := htie hsep' hlen
  by_contra hne
  have hunique : ∀ k, k ≠ j → mark k ≠ oldMark i := by
    intro k hkj heq
    have hdist := hsep' k j hkj
    simp only [Function.update_of_ne hkj, Function.update_self, heq, dist_self] at hdist
    linarith
  have hnew : mark j ∉ Set.range oldMark := by
    rintro ⟨i', hi'⟩
    by_cases he : i' = i
    · subst i'
      exact hne hi'.symm
    · have hold : oldMark i' ∈ d.privateTree tree ambient i' :=
        d.stem_subset_privateTree tree hF i' (RealTree.left_mem_segment _ _)
      have hmem : mark j ∈ d.privateTree tree ambient i' := hi' ▸ hold
      exact Set.disjoint_left.mp (d.privateTree_pairwise_disjoint tree hsepOld (Ne.symm he)) hj hmem
  exact (Nat.not_lt_of_ge hcard) (intersectionCard_lt_update mark oldMark j i hnew hunique)

/-- The actual length-maximality hypothesis for `W0` supplies the height
bound used in the singleton exchange. -/
theorem dist_site_le_stemLength_of_maximal
    (tree : TreeMetric X) {ambient candidates : Set X}
    (hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hCandidates : leaves ambient ⊆ candidates) (hcap : 0 ≤ oldCap)
    (hsep : Separated (2 * oldCap) oldMark)
    (hmax : ∀ i y, y ∈ candidates →
      Separated (2 * oldCap) (Function.update oldMark i y) →
      hullLength (Function.update oldMark i y) ≤ hullLength oldMark)
    (i : ι) {x : X} (hx : x ∈ d.privateTree tree ambient i) :
    dist x (d.site i) ≤ d.stemLength i := by
  simpa only [dist_comm x (d.site i)] using
    (d.privateTree_height_and_leaf_subset_of_maximal tree hT hF hCandidates hcap hsep hmax).1 i x hx

end CappedTerminalSites

end Burning.ThresholdMarkExchange
