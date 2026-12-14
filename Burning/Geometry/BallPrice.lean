module

public import Burning.Geometry.BallTraces
public import Burning.FinitePrice

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- The maximum weight of a subset of the demands whose diameter is at most twice the radius. -/
noncomputable def demandPrice (D : Finset X) (w : X → ℝ≥0) (r : ℝ) : ℝ≥0 :=
  finiteThresholdPrice (fun A : ↥D.powerset ↦ diam (↑(A : Finset X) : Set X) / 2)
    (fun A ↦ ∑ x ∈ (A : Finset X), w x) r

theorem demandPrice_rightContinuous (D : Finset X) (w : X → ℝ≥0) (r : ℝ) :
    ContinuousWithinAt (demandPrice D w) (Ici r) r :=
  finiteThresholdPrice_rightContinuous _ _ _

theorem demandPrice_mono (D : Finset X) (w : X → ℝ≥0) : Monotone (demandPrice D w) :=
  finiteThresholdPrice_mono _ _

/-- The diameter threshold price dominates the weight covered by any actual ball. -/
theorem sum_closedBallTrace_le_demandPrice (D : Finset X) (w : X → ℝ≥0) (c : X)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ x ∈ closedBallTrace D c r, w x) ≤ demandPrice D w r := by
  classical
  let A := closedBallTrace D c r
  have hsub : A ⊆ D := fun _ hx ↦ (mem_closedBallTrace.mp hx).1
  let a : ↥D.powerset := ⟨A, Finset.mem_powerset.mpr hsub⟩
  have hdiam : diam (↑A : Set X) / 2 ≤ r := by
    have hball : (↑A : Set X) ⊆ closedBall c r := fun _ hx ↦ (mem_closedBallTrace.mp hx).2
    linarith [diam_le_of_subset_closedBall hr hball]
  unfold demandPrice finiteThresholdPrice
  let value := fun a : ↥D.powerset ↦
    if diam (↑(a : Finset X) : Set X) / 2 ≤ r then ∑ x ∈ (a : Finset X), w x else 0
  change _ ≤ (Finset.univ : Finset ↥D.powerset).sup value
  have ha := Finset.le_sup (f := value) (Finset.mem_univ a)
  simpa only [value, a, ite_eq_left hdiam] using ha

variable [CompactSpace X]

/-- On a nonempty compact subtree, the finite threshold price is achieved by a ball
centred in the subtree. -/
theorem exists_closedBallTrace_sum_eq_demandPrice (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (D : Finset X) (hDS : (↑D : Set X) ⊆ S) (w : X → ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    ∃ c ∈ S, (∑ x ∈ closedBallTrace D c r, w x) = demandPrice D w r := by
  classical
  let value := fun a : ↥D.powerset ↦
    if diam (↑(a : Finset X) : Set X) / 2 ≤ r then ∑ x ∈ (a : Finset X), w x else 0
  have nonemptyPowerset : Nonempty ↥D.powerset :=
    ⟨⟨∅, Finset.empty_mem_powerset _⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ↥D.powerset)
    value Finset.univ_nonempty
  have hprice : demandPrice D w r = value a := by
    unfold demandPrice finiteThresholdPrice
    change (Finset.univ : Finset ↥D.powerset).sup value = value a
    exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup ha)
  by_cases hfit : diam (↑(a : Finset X) : Set X) / 2 ≤ r
  · have haS : (↑(a : Finset X) : Set X) ⊆ S := fun _ hx ↦ hDS ((Finset.mem_powerset.mp a.property) hx)
    have hdiam : diam (↑(a : Finset X) : Set X) ≤ 2 * r := by linarith
    obtain ⟨c, hc, hcov⟩ := (exists_subtree_closedBall_iff_diam h hS hne hconv haS hr).mpr hdiam
    refine ⟨c, hc, le_antisymm (sum_closedBallTrace_le_demandPrice D w c hr) ?_⟩
    rw [hprice, show value a = ∑ x ∈ (a : Finset X), w x from ite_eq_left hfit]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ mem_closedBallTrace.mpr ⟨Finset.mem_powerset.mp a.property hx, hcov hx⟩)
      (fun _ _ _ ↦ zero_le)
  · obtain ⟨c, hc⟩ := hne
    refine ⟨c, hc, le_antisymm (sum_closedBallTrace_le_demandPrice D w c hr) ?_⟩
    rw [hprice, show value a = 0 from ite_eq_right hfit]
    exact zero_le

end Burning
