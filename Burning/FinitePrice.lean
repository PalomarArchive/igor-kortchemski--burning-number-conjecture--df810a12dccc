module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Basic

public section

namespace Burning

open Filter Set
open scoped NNReal Topology

variable {A : Type*} [Fintype A]

/-- Largest mass among the available candidates whose threshold is at most
the radius. The value is zero if there is no such candidate. -/
@[expose] noncomputable def finiteThresholdPrice
    (threshold : A → ℝ) (mass : A → ℝ≥0) (r : ℝ) : ℝ≥0 := by
  classical
  exact Finset.univ.sup fun a => if threshold a ≤ r then mass a else 0

theorem finiteThresholdPrice_mono (threshold : A → ℝ) (mass : A → ℝ≥0) :
    Monotone (finiteThresholdPrice threshold mass) := by
  intro r s hrs
  classical
  unfold finiteThresholdPrice
  apply Finset.sup_le
  intro a ha
  by_cases h : threshold a ≤ r
  · rw [ite_eq_left h]
    simpa only [ite_eq_left (h.trans hrs)] using
      (Finset.le_sup (f := fun b => if threshold b ≤ s then mass b else 0) ha)
  · simp [ite_eq_right h]


/-- The finite maximum is constant on a sufficiently small right
neighborhood, even at a radius where new candidates enter. -/
theorem finiteThresholdPrice_eventuallyEq (threshold : A → ℝ) (mass : A → ℝ≥0) (r : ℝ) :
    (fun s => finiteThresholdPrice threshold mass s) =ᶠ[𝓝[≥] r]
      fun _ => finiteThresholdPrice threshold mass r := by
  classical
  have hall : ∀ a, ∀ᶠ s in 𝓝[≥] r, (threshold a ≤ s) = (threshold a ≤ r) := by
    intro a
    by_cases h : threshold a ≤ r
    · have hnear : ∀ᶠ s in 𝓝[≥] r, s ∈ Ici r := self_mem_nhdsWithin
      filter_upwards [hnear] with s hs
      simp only [h, h.trans hs]
    · have hnear : ∀ᶠ s in 𝓝[≥] r, s ∈ Iio (threshold a) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp h))
      filter_upwards [hnear] with s hs
      simp only [h, not_le.mpr hs]
  filter_upwards [Filter.eventually_all.mpr hall] with s hs
  unfold finiteThresholdPrice
  congr 1
  funext a
  simp only [hs a]

theorem finiteThresholdPrice_rightContinuous
    (threshold : A → ℝ) (mass : A → ℝ≥0) (r : ℝ) :
    ContinuousWithinAt (finiteThresholdPrice threshold mass) (Ici r) r := by
  exact tendsto_const_nhds.congr' (finiteThresholdPrice_eventuallyEq threshold mass r).symm

end Burning
