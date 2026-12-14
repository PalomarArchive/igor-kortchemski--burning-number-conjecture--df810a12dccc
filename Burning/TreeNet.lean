module

public import Burning.Geometry.SubtreeLength
public import Burning.PackingBound
import Mathlib.Topology.MetricSpace.CoveringNumbers

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- A nonempty compact subtree of length at most `L` admits a radius-`u` net in the
subtree with at most `max 1 (2 * L / u)` centres. -/
theorem exists_finset_subtree_net_card_le {S : Set X} (h : TreeMetric X)
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    {u L : ℝ} (hu : 0 < u) (hmeasure : RealTree.lengthMeasure X S ≤ ENNReal.ofReal L) :
    ∃ t : Finset X, (t : Set X) ⊆ S ∧
      (∀ x ∈ S, ∃ c ∈ t, dist c x ≤ u) ∧ (t.card : ℝ) ≤ max 1 (2 * L / u) := by
  classical
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  have ht := treeMetric_subtype h hconv
  have hm : RealTree.lengthMeasure ↥S univ ≤ ENNReal.ofReal L :=
    (lengthMeasure_subtype_univ_eq h hS hne hconv).trans_le hmeasure
  let r : ℝ≥0 := ⟨u, hu.le⟩
  have hr : r ≠ 0 := by
    intro he
    exact hu.ne' (congrArg NNReal.toReal he)
  have hr2 : r / 2 ≠ 0 := div_ne_zero hr (by norm_num)
  obtain ⟨N, _, hNfinite, hNcover⟩ := Metric.exists_finite_isCover_of_isCompact hr2
    (isCompact_univ : IsCompact (univ : Set ↥S))
  have hpack : Metric.packingNumber r (univ : Set ↥S) ≠ ⊤ := by
    have hpr := Metric.packingNumber_two_mul_le_externalCoveringNumber (r / 2) (univ : Set ↥S)
    have hr' : 2 * (r / 2) = r := by ring
    rw [hr'] at hpr
    exact (hpr.trans_lt (hNcover.externalCoveringNumber_le_encard.trans_lt
      (Set.encard_lt_top_iff.mpr hNfinite))).ne
  let C := Metric.maximalSeparatedSet r (univ : Set ↥S)
  have hCcard : C.encard = Metric.packingNumber r (univ : Set ↥S) :=
    Metric.encard_maximalSeparatedSet hpack
  have hCfin : C.Finite := Set.encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr (hCcard.trans_ne hpack))
  let t := hCfin.toFinset
  have htC : (t : Set ↥S) = C := hCfin.coe_toFinset
  have hsep : (t : Set ↥S).Pairwise fun x y => u < dist x y := by
    rw [htC]
    intro x hx y hy hxy
    have hs : (r : ℝ≥0∞) < edist x y := Metric.isSeparated_maximalSeparatedSet hx hy hxy
    rw [edist_nndist] at hs
    change (r : ℝ) < (nndist x y : ℝ)
    exact_mod_cast hs
  let e : ↥S ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨t.map e, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hc
    exact p.property
  · intro x hx
    let x' : ↥S := ⟨x, hx⟩
    have hcover := (Metric.isCover_maximalSeparatedSet hpack).subset_iUnion_closedBall
      (mem_univ x')
    obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp hcover
    have hc' : c ∈ C := hc
    have hct : c ∈ t := by change c ∈ (t : Set ↥S); rwa [htC]
    refine ⟨c.val, Finset.mem_map.mpr ⟨c, hct, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_comm x' c] at hcx
    exact hcx
  · simpa only [Finset.card_map] using packing_card_le_max (X := ↥S) ht hu hm t hsep

end Burning
