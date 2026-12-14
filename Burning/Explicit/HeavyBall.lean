module

public import Burning.Geometry.CutGain

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Three arms of height at least `r` supply at least `3r` of length in
the radius-`r` ball within the subtree. -/
theorem lengthMeasure_ball_inter_ge_of_three_arms (h : TreeMetric X)
    {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {p : X} {r : ℝ} (hr : 0 < r) (hheavy : HeavyAt S r p) :
    ENNReal.ofReal (3 * r) ≤ RealTree.lengthMeasure X (S ∩ closedBall p r) := by
  obtain ⟨hp, x, hx, y, hy, z, hz, hpx, hpy, hpz, hxy, hyz, hxz⟩ := hheavy
  obtain ⟨a, ha, hpa, hax⟩ := exists_point_on_segment_at_dist h hr.le hpx
  obtain ⟨b, hb, hpb, hby⟩ := exists_point_on_segment_at_dist h hr.le hpy
  have haS := hconv p hp x hx ha
  have hbS := hconv p hp y hy hb
  have haBall : a ∈ closedBall p r := by simpa [mem_closedBall, dist_comm a p] using hpa.le
  have hbBall : b ∈ closedBall p r := by simpa [mem_closedBall, dist_comm b p] using hpb.le
  have hD : segment a b ⊆ S ∩ closedBall p r :=
    subset_inter (hconv a haS b hbS) (segment_subset_closedBall h.1 haBall hbBall)
  have hab : dist a b = 2 * r := by
    have hxy' := RealTree.mem_segment_iff.mp hxy
    have htri := dist_triangle x a y
    have htri' := dist_triangle a b y
    have habp := dist_triangle a p b
    linarith only [hxy', hpa, hpb, hax, hby, htri, htri', habp, dist_comm x a, dist_comm x p,
      dist_comm a p]
  simpa only [hab, show 2 * r + r = 3 * r by ring] using
    lengthMeasure_ge_segment_add_heavy_arm h hconv hr
      (show HeavyAt S r p from ⟨hp, x, hx, y, hy, z, hz, hpx, hpy, hpz, hxy, hyz, hxz⟩)
      Subset.rfl hD

end Burning
