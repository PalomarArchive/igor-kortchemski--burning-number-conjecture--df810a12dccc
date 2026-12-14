module

public import Burning.Geometry.PendantExtension
public import Burning.Geometry.TerminalBranches
public import Mathlib.Topology.MetricSpace.HausdorffDistance

public section

namespace Burning

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]

/-- Isometric embeddings of geodesic trees transport complete segments. -/
theorem image_segment_of_tree_isometry [CompactSpace X] (hX : TreeMetric X) (hY : TreeMetric Y)
    {f : X → Y} (hf : Isometry f) (a b : X) : f '' segment a b = segment (f a) (f b) := by
  obtain ⟨γ, hg⟩ := (((treeMetric_iff X).mp hX) a b).1
  have hfg : RealTree.IsSegment (f a) (f b) (f ∘ γ) := by
    rw [RealTree.IsSegment, hf.dist_eq]
    exact ⟨congrArg f hg.1, congrArg f hg.2.1, fun s hs t ht => by
      simpa only [Function.comp_apply, hf.dist_eq] using hg.2.2 s hs t ht⟩
  rw [RealTree.segment_eq_image hX.1 hg, RealTree.segment_eq_image hY.1 hfg,
    hf.dist_eq, image_image]
  rfl

/-- Finite spans are the same in an isometrically embedded geodesic subtree. -/
theorem image_span_of_tree_isometry [CompactSpace X] (hX : TreeMetric X) (hY : TreeMetric Y)
    {f : X → Y} (hf : Isometry f) {n : ℕ} (x : Fin n → X) : f '' span x = span (f ∘ x) := by
  change f '' (⋃ i : Fin n, ⋃ j : Fin n, segment (x i) (x j)) =
    ⋃ i : Fin n, ⋃ j : Fin n, segment (f (x i)) (f (x j))
  simp only [image_iUnion, image_segment_of_tree_isometry hX hY hf]

/-- The length assigned to a finite span is invariant under the same embedding. -/
theorem spanLength_of_tree_isometry [CompactSpace X] (hX : TreeMetric X) (hY : TreeMetric Y)
    {f : X → Y} (hf : Isometry f) {n : ℕ} (x : Fin (n + 1) → X) :
    spanLength (f ∘ x) = spanLength x := by
  unfold spanLength
  apply Finset.sum_congr rfl
  intro i hi
  let y := Fin.take (i.val + 1) (by omega) x
  change infDist (f (x i.succ)) (span (f ∘ y)) = infDist (x i.succ) (span y)
  rw [← image_span_of_tree_isometry hX hY hf]
  exact Metric.infDist_image hf

namespace PendantExtension

attribute [local instance] metricSpace

variable [CompactSpace X] [Fintype ι] (base : ι → X) (ell : ι → ℝ)

/-- Zero-length pendants are represented by their attachment points. -/
@[expose] noncomputable def endpoint (i : ι) : Carrier base ell :=
  if h : 0 < ell i then tip base ell i h else old base ell (base i)

omit [CompactSpace X] [Fintype ι] in
/-- The endpoint is the requested distance from its attachment. -/
theorem dist_attachment_endpoint (i : ι) (hli : 0 ≤ ell i) :
    dist (old base ell (base i)) (endpoint base ell i) = ell i := by
  unfold endpoint
  split
  · simp
  · rename_i hnot
    have heq : ell i = 0 := le_antisymm (le_of_not_gt hnot) hli
    simp [heq]

omit [CompactSpace X] [Fintype ι] in
/-- Each inclusive pendant interval is exactly the segment joining its
attachment to the new endpoint. -/
theorem arm_eq_segment (i : ι) (hli : 0 ≤ ell i) :
    arm base ell i = segment (old base ell (base i)) (endpoint base ell i) := by
  classical
  by_cases hp : 0 < ell i
  · have he : endpoint base ell i = tip base ell i hp := by simp [endpoint, hp]
    rw [he]
    ext z
    constructor
    · rintro (hz | hz)
      · rw [mem_singleton_iff.mp hz]
        exact RealTree.left_mem_segment _ _
      · obtain ⟨s, hs, hsi, rfl⟩ := hz
        have hh := dist_newPoint_same' base ell i s (ell i) hs hp hsi le_rfl
        change dist (newPoint base ell i s hs hsi) (tip base ell i hp) = _ at hh
        rw [mem_segment_iff, dist_old_tip, dist_old_newPoint', hh, abs_of_nonpos (sub_nonpos.mpr hsi)]
        ring
    · intro hz
      cases z with
      | inl x =>
        have hdist := mem_segment_iff.mp hz
        change dist (old base ell (base i)) (old base ell x) +
          dist (old base ell x) (tip base ell i hp) = dist (old base ell (base i)) (tip base ell i hp) at hdist
        rw [(isometry_old base ell).dist_eq, dist_old_tip, dist_old_tip, dist_self] at hdist
        have hx : x = base i := dist_le_zero.mp (by linarith [dist_nonneg (x := base i) (y := x)])
        subst x
        exact old_mem_arm base ell i
      | inr z =>
        obtain ⟨j, ⟨s, hs, hsj⟩⟩ := z
        have hform : (Sum.inr ⟨j, s, hs, hsj⟩ : Carrier base ell) = newPoint base ell j s hs hsj := rfl
        by_cases hij : j = i
        · subst j
          exact newPoint_mem_arm base ell _ _ hs hsj
        · exfalso
          have hdist := mem_segment_iff.mp hz
          rw [hform, dist_old_newPoint', dist_old_tip] at hdist
          have hh := dist_newPoint_ne' base ell hij s (ell i) hs hp hsj le_rfl
          change dist (newPoint base ell j s hs hsj) (tip base ell i hp) = _ at hh
          rw [hh, dist_self] at hdist
          linarith [dist_nonneg (x := base i) (y := base j), dist_nonneg (x := base j) (y := base i)]
  · have heq : ell i = 0 := le_antisymm (le_of_not_gt hp) hli
    have he : endpoint base ell i = old base ell (base i) := by simp [endpoint, hp]
    rw [he, segment_self_eq_singleton]
    refine Subset.antisymm ?_ (fun _ hx => Or.inl hx)
    intro z hz
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨s, hs, hsi, _⟩ := hz
      linarith

/-- An embedded finite span and all the adjoined arms consume at most the
old skeletal length plus their total added height. -/
theorem embedded_span_arm_length_le (hX : TreeMetric X) (hY : TreeMetric (Carrier base ell))
    [CompactSpace (Carrier base ell)] [MeasurableSpace (Carrier base ell)] [BorelSpace (Carrier base ell)]
    {n : ℕ} (sample : Fin (n + 1) → X) (hell : ∀ i, 0 ≤ ell i) :
    RealTree.lengthMeasure (Carrier base ell) ((old base ell '' span sample) ∪ ⋃ i, arm base ell i) ≤
      ENNReal.ofReal (spanLength sample + ∑ i, ell i) := by
  let μ := RealTree.lengthMeasure (Carrier base ell)
  have hspan : μ (old base ell '' span sample) = ENNReal.ofReal (spanLength sample) := by
    rw [image_span_of_tree_isometry hX hY (isometry_old base ell), length_span hY,
      spanLength_of_tree_isometry hX hY (isometry_old base ell)]
  have harm (i : ι) : μ (arm base ell i) = ENNReal.ofReal (ell i) := by
    rw [arm_eq_segment base ell i (hell i), RealTree.lengthMeasure_segment hY.1
      (((treeMetric_iff _).mp hY) _ _).1, dist_attachment_endpoint base ell i (hell i)]
  calc
    _ ≤ μ (old base ell '' span sample) + μ (⋃ i, arm base ell i) := measure_union_le _ _
    _ ≤ μ (old base ell '' span sample) + ∑ i, μ (arm base ell i) := by
      apply add_le_add_right
      simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) fun i => arm base ell i)
    _ = _ := by
      have hlen0 : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
      simp only [hspan, harm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hell i),
        ENNReal.ofReal_add hlen0 (Finset.sum_nonneg fun i _ => hell i)]

/-- The enlarged finite tree is exactly the original embedded span with
its added arms. In particular this set is a compact finite subtree. -/
theorem enlarged_eq_indexedTreeSpan (hX : TreeMetric X) (hY : TreeMetric (Carrier base ell))
    [CompactSpace (Carrier base ell)] {n : ℕ} (sample : Fin (n + 1) → X)
    (hbase : ∀ i, base i ∈ span sample) (hell : ∀ i, 0 ≤ ell i) :
    (old base ell '' span sample) ∪ ⋃ i, arm base ell i =
      indexedTreeSpan (Sum.elim (old base ell ∘ sample) (endpoint base ell)) := by
  let S := old base ell '' span sample
  let U := S ∪ ⋃ i, arm base ell i
  let f := Sum.elim (old base ell ∘ sample) (endpoint base ell)
  have hbaseS (i : ι) : old base ell (base i) ∈ S := mem_image_of_mem _ (hbase i)
  have hsv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← image_segment_of_tree_isometry hX hY (isometry_old base ell)]
    exact image_mono (RealTree.segment_subset_span hX.1
      (fun p q => (((treeMetric_iff X).mp hX) p q).1) sample ha hb)
  have harmv (i : ι) {x y : Carrier base ell} (hx : x ∈ arm base ell i)
      (hy : y ∈ arm base ell i) : segment x y ⊆ U := by
    rw [arm_eq_segment base ell i (hell i)] at hx hy
    exact (segment_closed_under_segments hY.1 hx hy).trans (fun z hz =>
      Or.inr (mem_iUnion.mpr ⟨i, (arm_eq_segment base ell i (hell i)).symm ▸ hz⟩))
  have hOld (x : X) (hx : old base ell x ∈ U) : old base ell x ∈ S := by
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have he := eq_base_of_old_mem_arm base ell hi
      rw [he]
      exact hbaseS i
  have hbridge (x : X) (hx : old base ell x ∈ S)
      (i : ι) (s : ℝ) (hs : 0 < s) (hsi : s ≤ ell i) :
      segment (old base ell x) (newPoint base ell i s hs hsi) ⊆ U := by
    have hb : old base ell (base i) ∈ segment (old base ell x) (newPoint base ell i s hs hsi) := by
      rw [mem_segment_iff, dist_old_newPoint', dist_old_newPoint',
        (isometry_old base ell).dist_eq, dist_self, zero_add]
    rw [segment_eq_union_of_mem hY.1 hb]
    exact union_subset ((hsv _ hx _ (hbaseS i)).trans subset_union_left)
      (harmv i (old_mem_arm base ell i) (newPoint_mem_arm base ell i s hs hsi))
  have huv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U := by
    intro a ha b hb
    rcases a with x | ⟨i, ⟨s, hs, hsi⟩⟩ <;> rcases b with y | ⟨j, ⟨t, ht, htj⟩⟩
    · exact (hsv _ (hOld x ha) _ (hOld y hb)).trans subset_union_left
    · exact hbridge x (hOld x ha) j t ht htj
    · change segment (newPoint base ell i s hs hsi) (old base ell y) ⊆ U
      rw [segment_comm]
      exact hbridge y (hOld y hb) i s hs hsi
    · change segment (newPoint base ell i s hs hsi) (newPoint base ell j t ht htj) ⊆ U
      by_cases hij : i = j
      · subst j
        exact harmv i (newPoint_mem_arm base ell _ _ hs hsi) (newPoint_mem_arm base ell _ _ ht htj)
      · have hb' : old base ell (base i) ∈
            segment (newPoint base ell i s hs hsi) (newPoint base ell j t ht htj) := by
          rw [mem_segment_iff, dist_newPoint_old', dist_old_newPoint', dist_newPoint_ne' base ell hij,
            dist_self, zero_add]
          ring
        rw [segment_eq_union_of_mem hY.1 hb']
        exact union_subset (harmv i (newPoint_mem_arm base ell i s hs hsi) (old_mem_arm base ell i))
          (hbridge (base i) (hbaseS i) j t ht htj)
  have hend (i : ι) : endpoint base ell i ∈ arm base ell i := by
    rw [arm_eq_segment base ell i (hell i)]
    exact RealTree.right_mem_segment _ _
  have hS (i : Fin (n + 1)) : old base ell (sample i) ∈ S :=
    mem_image_of_mem _ (RealTree.sample_mem_span sample i)
  have nf (i : Fin (n + 1) ⊕ ι) : f i ∈ U := by
    rcases i with i | i
    · exact Or.inl (hS i)
    · exact Or.inr (mem_iUnion.mpr ⟨i, hend i⟩)
  refine Subset.antisymm ?_ ?_
  · have hSubset : S ⊆ indexedTreeSpan f := by
      intro z hz
      have hzs : z ∈ span (old base ell ∘ sample) := by
        rwa [← image_span_of_tree_isometry hX hY (isometry_old base ell)]
      obtain ⟨i, j, hz⟩ := mem_iUnion₂.mp hzs
      exact (mem_indexedTreeSpan_iff _ _).mpr ⟨.inl i, .inl j, hz⟩
    refine union_subset hSubset (iUnion_subset fun i => ?_)
    rw [arm_eq_segment base ell i (hell i)]
    exact indexedTreeSpan_convex hY f _ (hSubset (hbaseS i)) _ (indexedTreeSpan_mark_mem f (.inr i))
  · intro z hz
    obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff _ _).mp hz
    exact huv _ (nf i) _ (nf j) hz

end PendantExtension
end Burning
