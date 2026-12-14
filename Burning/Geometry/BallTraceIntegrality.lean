module

public import Burning.Geometry.BallTraces
public import Burning.TraceIntegrality

public section

namespace Burning

open Set Metric

variable {X B : Type*} [MetricSpace X] [CompactSpace X]

/-- Processing demands in decreasing depth order gives a nested elimination order
for every family of closed balls on a real tree. -/
theorem nestedEliminationOrder_of_decreasing_depth (h : TreeMetric X) (D : Finset X)
    [DecidableEq X] (o : X) (c : B → X) (r : B → ℝ) (l : List X)
    (hl : l.Pairwise (fun x y ↦ dist o y ≤ dist o x)) :
    TraceIntegrality.NestedEliminationOrder (fun b ↦ closedBallTrace D (c b) (r b)) l := by
  induction l with
  | nil => simp only [TraceIntegrality.NestedEliminationOrder]
  | cons x xs ih =>
    obtain ⟨hdeep, hpair⟩ := List.pairwise_cons.mp hl
    have hc (b : B) (h : x ∈ closedBallTrace D (c b) (r b)) : x ∈ closedBall (c b) (r b) :=
      (mem_closedBallTrace.mp h).2
    rw [TraceIntegrality.NestedEliminationOrder]
    refine ⟨fun b d hb hd ↦ ?_, ih hpair⟩
    rcases deepest_closedBall_traces_nested h (D := {y | y ∈ xs}) (hdeep := hdeep)
      (hc b hb) (hc d hd) with hsub | hsub
    · left
      intro y hy hyb
      obtain ⟨hyD, hyb⟩ := mem_closedBallTrace.mp hyb
      exact mem_closedBallTrace.mpr ⟨hyD, (hsub ⟨hy, hyb⟩).2⟩
    · right
      intro y hy hyd
      obtain ⟨hyD, hyd⟩ := mem_closedBallTrace.mp hyd
      exact mem_closedBallTrace.mpr ⟨hyD, (hsub ⟨hy, hyd⟩).2⟩

/-- The nonnegative cost of some integral closed-ball cover of finite real-tree demands
is bounded by the cost of the supplied fractional cover. -/
theorem exists_integral_closedBall_cover_cost_le (h : TreeMetric X) (o : X)
    (D : Finset X) [Fintype B] (c : B → X) (r u cost : B → ℝ) (hu : ∀ b, 0 ≤ u b)
    (hcost : ∀ b, 0 ≤ cost b)
    (hcover : ∀ x ∈ D, 1 ≤ ∑ b, if dist x (c b) ≤ r b then u b else 0) :
    ∃ C : Finset B, (∀ x ∈ D, ∃ b ∈ C, x ∈ closedBall (c b) (r b)) ∧
      (∑ b ∈ C, cost b) ≤ ∑ b, u b * cost b := by
  classical
  obtain ⟨l, _, hmem, hpair⟩ := exists_decreasing_depth_list o D
  let trace := fun b ↦ closedBallTrace D (c b) (r b)
  have hnested : TraceIntegrality.NestedEliminationOrder trace l :=
    nestedEliminationOrder_of_decreasing_depth h D o c r l hpair
  have hfrac : TraceIntegrality.IsFractionalCover trace u l := by
    rw [TraceIntegrality.IsFractionalCover]
    intro x hx
    have hxD := (hmem x).mp hx
    simpa only [trace, mem_closedBallTrace, hxD, true_and, mem_closedBall] using hcover x hxD
  obtain ⟨C, hC, hle⟩ := TraceIntegrality.exists_integralCover_cost_le
    trace l hnested u hu hfrac cost hcost
  refine ⟨C, fun x hx ↦ ?_, ?_⟩
  · rw [TraceIntegrality.IsIntegralCover] at hC
    obtain ⟨b, hb, hxb⟩ := hC x ((hmem x).mpr hx)
    exact ⟨b, hb, (mem_closedBallTrace.mp hxb).2⟩
  · simpa only [TraceIntegrality.integralCost, TraceIntegrality.fractionalCost] using hle

/-- Every fractional closed-ball cover of finite real-tree demands dominates the
marginals of a distribution supported on integral covers using those same columns. -/
theorem exists_closedBall_cover_mixture (h : TreeMetric X) (o : X) (D : Finset X)
    [Fintype B] [DecidableEq B] (c : B → X) (r u : B → ℝ) (hu : ∀ b, 0 ≤ u b)
    (hcover : ∀ x ∈ D, 1 ≤ ∑ b, if dist x (c b) ≤ r b then u b else 0) :
    ∃ (support : Finset (B → ℝ)) (weights : (B → ℝ) → ℝ),
      (∀ v ∈ support, ∃ C : Finset B, v = TraceIntegrality.coverIncidence C ∧
        ∀ x ∈ D, ∃ b ∈ C, x ∈ closedBall (c b) (r b)) ∧
      (∀ v ∈ support, 0 ≤ weights v) ∧
      (∑ v ∈ support, weights v) = 1 ∧
      (∀ b, (∑ v ∈ support, weights v * v b) ≤ u b) := by
  classical
  obtain ⟨l, _, hmem, hpair⟩ := exists_decreasing_depth_list o D
  let trace := fun b ↦ closedBallTrace D (c b) (r b)
  have hnested : TraceIntegrality.NestedEliminationOrder trace l :=
    nestedEliminationOrder_of_decreasing_depth h D o c r l hpair
  have hfrac : TraceIntegrality.IsFractionalCover trace u l := by
    rw [TraceIntegrality.IsFractionalCover]
    intro x hx
    have hxD := (hmem x).mp hx
    simpa only [trace, mem_closedBallTrace, hxD, true_and, mem_closedBall] using hcover x hxD
  obtain ⟨support, weights, hs, hn, hsum, hdom⟩ :=
    TraceIntegrality.exists_convexCombination_dominates trace l hnested u hu hfrac
  refine ⟨support, weights, fun v hv ↦ ?_, hn, hsum, hdom⟩
  obtain ⟨C, hC, hCv⟩ := hs v hv
  refine ⟨C, hCv.symm, fun x hx ↦ ?_⟩
  obtain ⟨b, hb, hxb⟩ := hC x ((hmem x).mpr hx)
  exact ⟨b, hb, (mem_closedBallTrace.mp hxb).2⟩

end Burning
