module

public import Burning.Geometry.CutCounts

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment openSegment segment_comm mem_segment_iff mem_openSegment_iff)

variable {X : Type*} [MetricSpace X]

/-- If a segment meets an open direction, one of its endpoints is in that direction. -/
theorem mem_openTreeDirection_endpoint_of_segment (h4 : RealTree.FourPoint X)
    {p a x y w : X} (hw : w ∈ openTreeDirection p a) (hseg : w ∈ segment x y) :
    x ∈ openTreeDirection p a ∨ y ∈ openTreeDirection p a := by
  have hwp : w ≠ p := fun he ↦ root_notMem_treeDirection p a (he ▸ hw)
  have extend {z : X} (hz : w ∈ segment p z) : z ∈ openTreeDirection p a := by
    have hdir : z ∈ openTreeDirection p w := by
      change 0 < gromovProduct p w z
      rw [gromovProduct_eq]
      linarith [mem_segment_iff.mp hz, dist_pos.mpr hwp, dist_comm w p]
    exact mem_treeDirection_trans h4 hw hdir
  rcases segment_subset_union_segments h4 x y p hseg with h | h
  · exact Or.inl (extend (segment_comm x p ▸ h))
  · exact Or.inr (extend h)

private theorem exists_disjoint_arm_direction (h4 : RealTree.FourPoint X)
    {p a b c x y : X} (hab : openTreeDirection p a ≠ openTreeDirection p b)
    (hbc : openTreeDirection p b ≠ openTreeDirection p c)
    (hac : openTreeDirection p a ≠ openTreeDirection p c) :
    Disjoint (openTreeDirection p a) (segment x y) ∨
      Disjoint (openTreeDirection p b) (segment x y) ∨
      Disjoint (openTreeDirection p c) (segment x y) := by
  classical
  by_contra! h
  obtain ⟨u, hdu, hus⟩ := not_disjoint_iff_nonempty_inter.mp h.1
  obtain ⟨v, hdv, hvs⟩ := not_disjoint_iff_nonempty_inter.mp h.2.1
  obtain ⟨w, hdw, hws⟩ := not_disjoint_iff_nonempty_inter.mp h.2.2
  have hab' := Set.disjoint_left.mp (treeDirection_disjoint_of_ne h4 hab)
  have hbc' := Set.disjoint_left.mp (treeDirection_disjoint_of_ne h4 hbc)
  have hac' := Set.disjoint_left.mp (treeDirection_disjoint_of_ne h4 hac)
  rcases mem_openTreeDirection_endpoint_of_segment h4 hdu hus with hx | hy <;>
    rcases mem_openTreeDirection_endpoint_of_segment h4 hdv hvs with hx' | hy' <;>
    rcases mem_openTreeDirection_endpoint_of_segment h4 hdw hws with hx'' | hy'' <;> aesop

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A ball containing all three arms of a heavy vertex has an entire length-`b`
open arm left over after removing any single diameter segment. -/
theorem exists_uncovered_arm_of_heavy (h : TreeMetric X) {C S : Set X}
    (hconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C) {p : X} {b : ℝ} (hb : 0 < b)
    (hheavy : HeavyAt C b p) (hball : C ∩ closedBall p b ⊆ S) (x y : X) :
    ∃ A ⊆ S \ segment x y, MeasurableSet A ∧
      RealTree.lengthMeasure X A = ENNReal.ofReal b := by
  obtain ⟨hp, u, hu, v, hv, w, hw, hpu, hpv, hpw, huv, hvw, huw⟩ := hheavy
  have hn {a : X} (ha : b ≤ dist p a) : a ≠ p := by
    rintro rfl
    simp only [dist_self] at ha
    exact (not_le_of_gt hb) ha
  have hArm {z : X} (hz : z ∈ C) (hpz : b ≤ dist p z)
      (hd : Disjoint (openTreeDirection p z) (segment x y)) :
    ∃ A ⊆ S \ segment x y, MeasurableSet A ∧
      RealTree.lengthMeasure X A = ENNReal.ofReal b := by
    obtain ⟨q, hq, hpq, _⟩ := exists_point_on_segment_at_dist h hb.le hpz
    refine ⟨openSegment p q, ?_, RealTree.measurableSet_openSegment _ _, ?_⟩
    · intro a ha
      obtain ⟨ha', hap, _⟩ := mem_openSegment_iff.mp ha
      have haC : a ∈ C := hconv p hp q (hconv p hp z hz hq) ha'
      have haball : a ∈ closedBall p b := by
        rw [mem_closedBall]
        linarith [mem_segment_iff.mp ha', dist_nonneg (x := a) (y := q), dist_comm a p]
      have haseg := mem_segment_trans_left ha' hq
      have hadir : a ∈ openTreeDirection p z := by
        change 0 < gromovProduct p z a
        rw [gromovProduct_eq]
        linarith [mem_segment_iff.mp haseg, dist_comm z a, dist_comm p a, dist_pos.mpr hap]
      exact ⟨hball ⟨haC, haball⟩, Set.disjoint_left.mp hd hadir⟩
    · rw [RealTree.lengthMeasure_openSegment h.1 (((treeMetric_iff X).mp h) p q).1, hpq]
  rcases exists_disjoint_arm_direction h.1
    (openTreeDirection_ne_of_opposite huv (hn hpv))
    (openTreeDirection_ne_of_opposite hvw (hn hpw))
    (openTreeDirection_ne_of_opposite huw (hn hpw)) (x := x) (y := y) with hd | hd | hd
  · exact hArm hu hpu hd
  · exact hArm hv hpv hd
  · exact hArm hw hpw hd

/-- Each cut piece contributes at least one full arm of the tripod at its centre,
in addition to the length of any segment chosen as its diameter. -/
theorem lengthMeasure_ge_segment_add_heavy_arm (h : TreeMetric X) {C S : Set X}
    (hconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C) {p : X} {b : ℝ} (hb : 0 < b)
    (hheavy : HeavyAt C b p) (hball : C ∩ closedBall p b ⊆ S)
    {x y : X} (hD : segment x y ⊆ S) :
    ENNReal.ofReal (dist x y + b) ≤ RealTree.lengthMeasure X S := by
  obtain ⟨A, hA, hAm, hAb⟩ := exists_uncovered_arm_of_heavy h hconv hb hheavy hball x y
  let μ := RealTree.lengthMeasure X
  have hdis : Disjoint (segment x y) A :=
    Set.disjoint_left.mpr fun _ hseg ha ↦ (hA ha).2 hseg
  have hsub : segment x y ∪ A ⊆ S := union_subset hD (fun _ ha ↦ (hA ha).1)
  have hμ : μ (segment x y) + μ A ≤ μ S := by
    rw [← measure_union hdis hAm]
    exact measure_mono hsub
  change RealTree.lengthMeasure X (segment x y) + RealTree.lengthMeasure X A ≤ _ at hμ
  rw [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) x y).1, hAb,
    ← ENNReal.ofReal_add dist_nonneg hb.le] at hμ
  exact hμ

end Burning
