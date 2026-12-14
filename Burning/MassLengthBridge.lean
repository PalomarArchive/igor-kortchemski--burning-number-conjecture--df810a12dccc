module

public import Burning.CompactMassBound
public import Burning.Geometry.SubtreeLength

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open PriceCalculus CompactMassBound

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Every length below a finite skeletal length is exceeded by some finite
span. This is the lower-bound counterpart of the finite-span characterization. -/
theorem exists_spanLength_gt_of_lt_length [Nonempty X] (h : TreeMetric X)
    {a : ℝ}
    (ha : a < (RealTree.lengthMeasure X univ).toReal) :
    ∃ (n : ℕ) (x : Fin (n + 1) → X), a < spanLength x := by
  by_cases ha0 : 0 ≤ a
  · by_contra! hno
    have hlen : LengthLE (univ : Set X) a := fun n x _ => hno n x
    have hb := (lengthLE_univ_iff_lengthMeasure h ha0).mp hlen
    exact (not_le_of_gt ha) (by
      simpa only [ENNReal.toReal_ofReal ha0] using
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hb)
  · refine ⟨0, fun _ => Classical.choice ‹Nonempty X›, ?_⟩
    simpa [spanLength] using (lt_of_not_ge ha0)

/-- The compact mass estimate stated with actual skeletal length. -/
theorem mass_bound_of_finiteAtomic [Nonempty X] (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ∀ x s, s ∈ Ioo 0 1 → (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume)
    (hfinite : FiniteAtomicEstimate (X := X)) (hL : RealTree.lengthMeasure X univ ≠ ⊤)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrL : 2 * r ≤ (RealTree.lengthMeasure X univ).toReal) :
    (σ univ).toReal * r^2 ≤ (RealTree.lengthMeasure X univ).toReal * primitive M r := by
  have hlen := (lengthLE_univ_iff_lengthMeasure h ENNReal.toReal_nonneg).mpr
    (by rw [ENNReal.ofReal_toReal hL])
  exact mass_bound_of_finite h σ hprice hInt hfinite hlen
    (fun _ ha => exists_spanLength_gt_of_lt_length h ha) hr hr1 hrL

/-- Pull a finite measure back to a compact subtree. Its skeletal length is
intrinsic and the ambient price remains a price on the subtree. -/
theorem mass_bound_subtree_of_finiteAtomic (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ∀ x ∈ S, ∀ s ∈ Ioo 0 1, (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume)
    (hfinite : FiniteAtomicEstimate (X := S)) (hL : RealTree.lengthMeasure X S ≠ ⊤)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrL : 2 * r ≤ (RealTree.lengthMeasure X S).toReal) :
    (σ S).toReal * r^2 ≤ (RealTree.lengthMeasure X S).toReal * primitive M r := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := hne.to_subtype
  let ν := Measure.comap (Subtype.val : S → X) σ
  have he : MeasurableEmbedding (Subtype.val : S → X) :=
    MeasurableEmbedding.subtype_coe hS.isClosed.measurableSet
  have hνS : ν univ = σ S := by
    change Measure.comap (Subtype.val : S → X) σ univ = _
    rw [he.comap_apply, image_univ, Subtype.range_coe_subtype]
    rfl
  let : IsFiniteMeasure ν := ⟨by rw [hνS]; exact measure_lt_top _ _⟩
  have hp (x : S) (s : ℝ) (hs : s ∈ Ioo 0 1) :
      (ν (Metric.closedBall x s)).toReal ≤ M s := by
    change (Measure.comap (Subtype.val : S → X) σ (Metric.closedBall x s)).toReal ≤ M s
    rw [he.comap_apply]
    have hsub : Subtype.val '' Metric.closedBall x s ⊆ Metric.closedBall (x : X) s :=
      by
        rintro z ⟨y, hy, hyz⟩
        rw [← hyz]
        exact hy
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (hprice _ x.property s hs)
  have heq := lengthMeasure_subtype_univ_eq h hS hne hconv
  have h := mass_bound_of_finiteAtomic (treeMetric_subtype h hconv) ν hp hInt hfinite
    (by rwa [heq]) hr hr1 (by rwa [heq])
  simpa only [hνS, heq] using h

end Burning
