module

public import Burning.CoreLeaves
public import Mathlib.MeasureTheory.Measure.Basic

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable {I : Type*} [Fintype I]

/-- Every core leaf beyond the two endpoint charges per chosen segment
contributes a disjoint segment of the trimming length outside their union.
The chosen segments need not themselves be diameters. -/
theorem core_leaf_excess_length (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a : ℝ} (ha : 0 ≤ a)
    (leaves' : Finset X) (hl : (↑leaves' : Set X) ⊆ leaves (core S a))
    (p q : I → X) :
    (↑(leaves'.card - 2 * Fintype.card I) : ℝ≥0∞) * ENNReal.ofReal a ≤
      RealTree.lengthMeasure X (S \ ⋃ i, segment (p i) (q i)) := by
  classical
  by_cases hne : leaves'.Nonempty
  swap
  · have hl0 := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hl0]
  have hc := isCompact_core hS a
  obtain ⟨z, hz⟩ := hne
  let hcne : (core S a).Nonempty := ⟨z, (hl hz).1⟩
  let hcc := core_segment_closed h.1 a hconv
  let gate := treeProjection h hc hcne hcc
  let charged : Finset X :=
    (Finset.univ.image fun i => gate (p i)) ∪ (Finset.univ.image fun i => gate (q i))
  let rest := leaves' \ charged
  have hcharged : charged.card ≤ 2 * Fintype.card I := by
    refine (Finset.card_union_le _ _).trans ?_
    ·
      have hp := Finset.card_image_le (s := Finset.univ) (f := fun i => gate (p i))
      have hq := Finset.card_image_le (s := Finset.univ) (f := fun i => gate (q i))
      rw [Finset.card_univ] at hp hq
      omega
  have hrest : leaves'.card - 2 * Fintype.card I ≤ rest.card := by
    have hcard := Finset.card_sdiff_add_card leaves' charged
    have hunion := Finset.card_le_card (Finset.subset_union_left (s₁ := leaves') (s₂ := charged))
    change rest.card + charged.card = (leaves' ∪ charged).card at hcard
    omega
  have hex (x : X) (hx : x ∈ rest) := exists_core_leaf_outward_segment h hconv ha
    (hl (Finset.mem_sdiff.mp hx).1)
  choose! tip htipS htip hclear using hex
  let part (x : X) := segment x (tip x) \ {x}
  have hm (x : X) : MeasurableSet (part x) :=
    (RealTree.measurableSet_segment ..).diff (measurableSet_singleton _)
  have hdisj : (↑rest : Set X).PairwiseDisjoint part := by
    intro x hx y hy hxy
    refine (disjoint_core_leaf_outward h hS hconv hxy
      (hl (Finset.mem_sdiff.mp hx).1).1 (hl (Finset.mem_sdiff.mp hy).1).1
      (hclear x hx) (hclear y hy)).mono sdiff_subset sdiff_subset
  have hsub : (⋃ x ∈ rest, part x) ⊆ S \ ⋃ i, segment (p i) (q i) := by
    simp only [iUnion_subset_iff]
    intro x hx w hw
    have hleaf := hl (Finset.mem_sdiff.mp hx).1
    refine ⟨hconv x hleaf.1.1 (tip x) (htipS x hx) hw.1, ?_⟩
    intro hwD
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwD
    have hwcore : w ∉ core S a := fun hwc => hw.2 (hclear x hx w hw.1 hwc)
    have hgate : gate w = x :=
      treeProjection_eq_source_of_outward h hc hcne hcc hleaf.1 hw.1 (hclear x hx)
    apply (Finset.mem_sdiff.mp hx).2
    rcases projection_eq_one_endpoint_of_mem_segment h hc hcne hcc hi hwcore with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hp.trans hgate⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hq.trans hgate⟩)
  let μ := RealTree.lengthMeasure X
  have mass (x : X) (hx : x ∈ rest) : μ (part x) = ENNReal.ofReal a := by
    have hzero : μ ({x} : Set X) = 0 := by
      have hsingle : segment x x = {x} := by
        ext y
        rw [RealTree.mem_segment_iff, mem_singleton_iff, dist_self]
        constructor
        · intro hsum
          exact dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := x)])
        · rintro rfl
          simp
      rw [← hsingle, RealTree.lengthMeasure_segment h.1
        (((treeMetric_iff X).mp h) x x).1, dist_self, ENNReal.ofReal_zero]
    rw [show part x = segment x (tip x) \ {x} from rfl, measure_sdiff_null hzero,
      RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) x (tip x)).1, htip x hx]
  calc
    _ ≤ (↑rest.card : ℝ≥0∞) * ENNReal.ofReal a := by gcongr
    _ = ∑ x ∈ rest, μ (part x) := by
      rw [Finset.sum_congr rfl mass, Finset.sum_const, nsmul_eq_mul]
    _ = μ (⋃ x ∈ rest, part x) := (measure_biUnion_finset hdisj (fun x _ => hm x)).symm
    _ ≤ _ := measure_mono hsub

/-- The measured length outside the specified segments bounds the total leaf
count. Finite length also rules out infinitely many leaves in a trimmed core
of positive trimming depth. -/
theorem finite_core_leaves_of_excess_length (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (p q : I → X)
    (hbound : RealTree.lengthMeasure X (S \ ⋃ i, segment (p i) (q i)) ≤ ENNReal.ofReal E) :
    ∃ t : Finset X, (↑t : Set X) = leaves (core S a) ∧
      (t.card : ℝ) ≤ 2 * Fintype.card I + E / a := by
  classical
  have bound (t : Finset X) (ht : (↑t : Set X) ⊆ leaves (core S a)) :
      (t.card : ℝ) ≤ 2 * Fintype.card I + E / a := by
    have h := (core_leaf_excess_length h hS hconv ha.le t ht p q).trans hbound
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff hE).mp h
    have h'' : (↑(t.card - 2 * Fintype.card I) : ℝ) ≤ E / a := (le_div_iff₀ ha).mpr h'
    by_cases hcard : 2 * Fintype.card I ≤ t.card
    · rw [Nat.cast_sub hcard, Nat.cast_mul, Nat.cast_ofNat] at h''
      linarith
    · have hreal : (t.card : ℝ) ≤ 2 * Fintype.card I := by
        exact_mod_cast (show t.card ≤ 2 * Fintype.card I by omega)
      exact hreal.trans (le_add_of_nonneg_right (div_nonneg hE ha.le))
  have hfin : (leaves (core S a)).Finite := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (2 * Fintype.card I + E / a)
    obtain ⟨t, ht, htcard⟩ := Set.Infinite.exists_subset_card_eq hn n
    have h := bound t ht
    rw [htcard] at h
    exact (not_le_of_gt hn') h
  refine ⟨hfin.toFinset, hfin.coe_toFinset, bound _ ?_⟩
  exact hfin.coe_toFinset.subset

omit [CompactSpace X] in
/-- In a cover by finitely many pieces, the length missed by a union of
chosen segments is bounded by the sum of the missed lengths in each piece. -/
theorem measure_sdiff_segments_le (S : Set X) (P : I → Set X) (p q : I → X)
    (hcover : S ⊆ ⋃ i, P i) :
    RealTree.lengthMeasure X (S \ ⋃ i, segment (p i) (q i)) ≤
      ∑ i, RealTree.lengthMeasure X (P i \ segment (p i) (q i)) := by
  have hs : S \ (⋃ i, segment (p i) (q i)) ⊆ ⋃ i, P i \ segment (p i) (q i) := by
    rintro x ⟨hxS, hxmiss⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hxS)
    exact mem_iUnion.mpr ⟨i, hi, fun hxseg => hxmiss (mem_iUnion.mpr ⟨i, hxseg⟩)⟩
  exact (measure_mono hs).trans (measure_iUnion_fintype_le _ _)

end Burning
