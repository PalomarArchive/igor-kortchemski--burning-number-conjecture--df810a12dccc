/-
Proof-side checks of the metric and length conventions in Roadmap.
Only this file imports the random-trees library.
-/
module

public import Burning.Roadmap
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.ContinuumTrees.RootedSampledReconstructionAuxTripod

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees

theorem treeMetric_iff (X : Type*) [MetricSpace X] [CompactSpace X] :
    TreeMetric X ↔ RealTree.IsRealTree X := by
  constructor
  · exact fun h => RealTree.isRealTree_of_fourPoint h.1 h.2
  · intro h
    refine ⟨BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree h, ?_⟩
    intro x y
    obtain ⟨γ, hγ⟩ := (h x y).1
    have ht : dist x y / 2 ∈ Icc 0 (dist x y) := by
      constructor <;> linarith [dist_nonneg (x := x) (y := y)]
    exact ⟨γ _, hγ.dist_left ht, (hγ.dist_right ht).trans (by ring)⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem length_span [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {n : ℕ} (x : Fin (n+1) → X) :
    RealTree.lengthMeasure X (span x) = ENNReal.ofReal (spanLength x) := by
  have h4 : RealTree.FourPoint X := h.1
  have hseg := fun a b => ((treeMetric_iff X).mp h a b).1
  change RealTree.lengthMeasure X (RealTree.span x) = _
  rw [RealTree.lengthMeasure_span h4 hseg x]
  unfold spanLength
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Metric.infDist_nonneg)]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ENNReal.ofReal (RealTree.stickLength_distanceMatrix h4 hseg x i)

/-- The sample order does not matter. One generating sample suffices for a finite hull. -/
theorem lengthLE_span_iff (h : TreeMetric X) {n : ℕ} (x : Fin (n+1) → X) (L : ℝ) :
    LengthLE (span x) L ↔ spanLength x ≤ L := by
  constructor
  · exact fun H => H n x (RealTree.sample_mem_span x)
  · intro hL m y hy
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have hseg := fun a b => ((treeMetric_iff X).mp h a b).1
    have hsub : span y ⊆ span x := by
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact RealTree.segment_subset_span h.1 hseg x (hy i) (hy j) hj
    have he := measure_mono (μ := RealTree.lengthMeasure X) hsub
    rw [length_span h y, length_span h x] at he
    have hn : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
    exact ((ENNReal.ofReal_le_ofReal_iff hn).mp he).trans hL

open Filter BGW.MetricMeasure
open scoped Topology

theorem spanLength_matrix (h : TreeMetric X) {n : ℕ} (x : Fin (n+1) → X) :
    spanLength x = ∑ i : Fin n, RealTree.stickLength (distanceMatrix (n+1) x) i := by
  have hseg := fun a b => ((treeMetric_iff X).mp h a b).1
  exact Finset.sum_congr rfl fun i _ =>
    (RealTree.stickLength_distanceMatrix h.1 hseg x i).symm

/-- §4.4. Approximate each finite sample using points at the same contour times.
Only convergence of their distance matrices is needed for the upper length bound. -/
theorem lengthLE_of_matrix_limits (h : TreeMetric X)
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (hY : ∀ i, TreeMetric (Y i)) {L : ℕ → ℝ} {limit : ℝ} (hL : Tendsto L atTop (𝓝 limit))
    (bounds : ∀ i, LengthLE (univ : Set (Y i)) (L i))
    (approx : ∀ (n : ℕ) (x : Fin (n+1) → X), ∃ y : ∀ i, Fin (n+1) → Y i,
      Tendsto (fun i => distanceMatrix (n+1) (y i)) atTop (𝓝 (distanceMatrix (n+1) x))) :
    LengthLE (univ : Set X) limit := by
  intro n x _
  obtain ⟨y, hy⟩ := approx n x
  have hc : Continuous (fun D : Fin (n+1) → Fin (n+1) → ℝ =>
      ∑ j : Fin n, RealTree.stickLength D j) :=
    continuous_finsetSum _ fun j _ => RealTree.continuous_stickLength j
  rw [spanLength_matrix h]
  refine le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hy) hL (.of_forall ?_)
  intro i
  have hb := bounds i n (y i) (fun _ => mem_univ _)
  rw [spanLength_matrix (hY i)] at hb
  exact hb

end Burning
