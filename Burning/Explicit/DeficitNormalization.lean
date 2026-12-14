module

public import Burning.Explicit.FixedMesh
public import Burning.RigidityScaling
public import Burning.MassDeficit

public section

namespace Burning

open Set Metric MeasureTheory
open PriceCalculus
open scoped ENNReal Interval

/-- Dividing distances by `a` and multiplying mass by `a` gives the
rescaled price `s ↦ a * M (a * s)`. -/
theorem closedBallPrice_divideDist_mulMass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (σ : Measure X) {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    @ClosedBallPrice X (scaledMetric (1 / a) (one_div_pos.mpr ha)) _
      (ENNReal.ofReal a • σ) (fun s => a * M (a * s)) := by
  intro x s hs
  have has : a * s ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos ha hs.1, (mul_le_of_le_one_left hs.1.le ha1).trans_lt hs.2⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    closedBall_dividedMetric _ ha]
  exact mul_le_mul_of_nonneg_left (hprice x _ has) ha.le

/-- The change of variable preserves the integral budget at the rescaled radius. -/
theorem primitive_divideDist_mulMass (M : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    primitive (fun t => a * M (a * t)) r = primitive M (a * r) := by
  unfold primitive
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := M) ha.ne', mul_zero, smul_eq_mul]
  field_simp

namespace FixedMesh

variable {I : Type*} [Fintype I] (s : MassDeficit.Input I)

/-- Deficit after dividing lengths by the reserve radius and multiplying mass
by the same radius. -/
noncomputable def rescaledDeficit (i : I) : ℝ :=
  s.ell i / s.radius - s.radius * s.sigma i

theorem rescaledDeficit_eq_mul (i : I) :
    rescaledDeficit s i = s.radius * s.deficit i := by
  unfold rescaledDeficit MassDeficit.Input.deficit MassDeficit.Input.capacity
  field_simp [s.radius_pos.ne']

theorem rescaledDeficit_nonneg (i : I) : 0 ≤ rescaledDeficit s i := by
  rw [rescaledDeficit_eq_mul]
  exact mul_nonneg s.radius_pos.le (s.deficit_nonneg i)

theorem sum_rescaledDeficit_lt (hz : s.zeta = mesh) :
    (∑ i, rescaledDeficit s i) < 14 * mesh * s.k := by
  have hr : s.radius = outerRadius := by simp [MassDeficit.Input.radius, outerRadius, hz]
  have hone : 13 ≤ 14 * s.radius := by rw [hr]; norm_num [outerRadius, mesh]
  have h := mul_lt_mul_of_pos_left s.totalDeficit_lt_thirteen s.radius_pos
  have hcoeff : s.radius * (13 * s.zeta / s.radius ^ 2) ≤ 14 * mesh := by
    rw [hz]
    calc
      _ = 13 * mesh / s.radius := by field_simp [s.radius_pos.ne']
      _ ≤ 14 * mesh := (div_le_iff₀ s.radius_pos).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right hone mesh_pos.le])
  calc
    (∑ i, rescaledDeficit s i) = s.radius * s.totalDeficit := by
      simp only [rescaledDeficit_eq_mul, Finset.mul_sum, MassDeficit.Input.totalDeficit]
    _ < s.radius * ((13 * s.zeta / s.radius ^ 2) * s.k) := h
    _ ≤ 14 * mesh * s.k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff s.k_nonneg

end FixedMesh
end Burning
