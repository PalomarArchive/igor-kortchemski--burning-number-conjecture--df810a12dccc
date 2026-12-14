module

public import Burning.Length

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X]

/-- Passing to the subtype of a segment-closed ambient set preserves finite span bounds
on every subset of that carrier. -/
theorem lengthLE_preimage_subtype_iff {S T : Set X}
    (hST : T ⊆ S) (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S) {L : ℝ} :
    LengthLE (Subtype.val ⁻¹' T : Set ↥S) L ↔ LengthLE T L := by
  constructor
  · intro h n x hx
    let y : Fin (n + 1) → ↥S := fun i ↦ ⟨x i, hST (hx i)⟩
    exact (spanLength_subtype hconv y).symm.trans_le (h n y hx)
  · intro h n x hx
    exact (spanLength_subtype hconv x).trans_le (h n (fun i ↦ (x i).val) hx)

private theorem ennreal_eq_of_upper_bounds {a b : ENNReal}
    (h : ∀ L : ℝ, 0 ≤ L → (a ≤ ENNReal.ofReal L ↔ b ≤ ENNReal.ofReal L)) : a = b := by
  apply le_antisymm
  · by_cases hb : b = ⊤
    · exact hb ▸ le_top
    · rw [← ENNReal.ofReal_toReal hb]
      exact (h _ ENNReal.toReal_nonneg).mpr (by rw [ENNReal.ofReal_toReal hb])
  · by_cases ha : a = ⊤
    · exact ha ▸ le_top
    · rw [← ENNReal.ofReal_toReal ha]
      exact (h _ ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal ha])

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The ambient skeletal measure of a compact subtree inside a larger compact subtree
equals its measure in the induced metric on the larger subtree. -/
theorem lengthMeasure_subtype_preimage_eq (h : TreeMetric X) {S T : Set X}
    (hS : IsCompact S) (hT : IsCompact T) (hne : T.Nonempty) (hST : T ⊆ S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (hTconv : ∀ a ∈ T, ∀ b ∈ T, RealTree.segment a b ⊆ T) :
    RealTree.lengthMeasure ↥S (Subtype.val ⁻¹' T) = RealTree.lengthMeasure X T := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  have hTree := treeMetric_subtype h hSconv
  have hc : IsCompact (Subtype.val ⁻¹' T : Set ↥S) :=
    hS.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hT
  have hne' : (Subtype.val ⁻¹' T : Set ↥S).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hST hx⟩, hx⟩
  have hconv : ∀ a ∈ (Subtype.val ⁻¹' T : Set ↥S), ∀ b ∈ (Subtype.val ⁻¹' T : Set ↥S),
      RealTree.segment a b ⊆ Subtype.val ⁻¹' T := fun a ha b hb x hx ↦ hTconv a.val ha b.val hb hx
  refine ennreal_eq_of_upper_bounds fun L hL ↦ ?_
  exact (lengthLE_iff_lengthMeasure hTree hc hne' hconv hL).symm.trans
    ((lengthLE_preimage_subtype_iff hST hSconv).trans
      (lengthLE_iff_lengthMeasure h hT hne hTconv hL))

/-- The total length of a compact subtree does not depend on the ambient real tree. -/
theorem lengthMeasure_subtype_univ_eq (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S) :
    RealTree.lengthMeasure ↥S univ = RealTree.lengthMeasure X S := by
  have hpre : (Subtype.val ⁻¹' S : Set ↥S) = univ := eq_univ_iff_forall.mpr Subtype.property
  simpa only [hpre] using lengthMeasure_subtype_preimage_eq h
    hS hS hne Subset.rfl hconv hconv

end Burning
