module

public import Burning.Scaling
public import Burning.Length
public import Burning.PriceCalculus

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus
open scoped ENNReal Interval

variable {X : Type*} [MetricSpace X]

/-- Metric dilations preserve the closed interval between any two points. -/
theorem segment_scaled (a : ℝ) (ha : 0 < a) (x y : X) :
    @RealTree.segment X (scaledMetric a ha) x y = RealTree.segment x y := by
  ext z
  simp only [RealTree.mem_segment_iff, dist_scaled, ← mul_add, mul_right_inj' ha.ne']

/-- In a metric divided by `a`, a ball of radius `r` is the original ball
of radius `a*r`. -/
theorem closedBall_dividedMetric (a : ℝ) (ha : 0 < a) (x : X) (r : ℝ) :
    @Metric.closedBall X (scaledMetric (1 / a) (one_div_pos.mpr ha)).toPseudoMetricSpace x r =
      Metric.closedBall x (a * r) := by
  ext z
  simp only [mem_closedBall, dist_scaled, one_div_mul_eq_div, div_le_iff₀ ha, mul_comm r a]

variable [MeasurableSpace X] [BorelSpace X]

/-- The skeletal length measure for the positively rescaled metric. -/
noncomputable def scaledSkeletalMeasure (a : ℝ) (ha : 0 < a) : Measure X :=
  @RealTree.lengthMeasure X (scaledMetric a ha) _ ‹BorelSpace X›

variable [CompactSpace X] [Nonempty X]

/-- Scaling all distances by a positive constant scales the total finite skeletal
length by the same constant. -/
theorem scaledSkeletalMeasure_univ (h : TreeMetric X) (hfinite : RealTree.lengthMeasure X univ ≠ ∞)
    (a : ℝ) (ha : 0 < a) :
    scaledSkeletalMeasure (X := X) a ha univ = ENNReal.ofReal a * RealTree.lengthMeasure X univ := by
  let μ := RealTree.lengthMeasure X univ
  let ν := scaledSkeletalMeasure (X := X) a ha univ
  have hb (L : ℝ) (hL : 0 ≤ L) :
      ν ≤ ENNReal.ofReal (a * L) ↔ μ ≤ ENNReal.ofReal L := by
    have hc := @lengthLE_univ_iff_lengthMeasure X (scaledMetric a ha) (compactSpace_scaled a ha)
      _ ‹BorelSpace X› _ ((treeMetric_scaled_iff a ha).mpr h) (L := a*L) (mul_nonneg ha.le hL)
    change @LengthLE X (scaledMetric a ha) univ (a*L) ↔ ν ≤ ENNReal.ofReal (a*L) at hc
    exact hc.symm.trans ((lengthLE_scaled_iff a ha univ L).trans
      (lengthLE_univ_iff_lengthMeasure h hL))
  have hν : ν ≤ ENNReal.ofReal (a * μ.toReal) :=
    (hb μ.toReal ENNReal.toReal_nonneg).mpr (by rw [ENNReal.ofReal_toReal hfinite])
  have hνfin : ν ≠ ∞ := hν.trans_lt ENNReal.ofReal_lt_top |>.ne
  have hdiv : a * (ν.toReal / a) = ν.toReal := by field_simp [ha.ne']
  have hnonneg : 0 ≤ ν.toReal / a := div_nonneg ENNReal.toReal_nonneg ha.le
  have hμ : μ ≤ ENNReal.ofReal (ν.toReal / a) :=
    (hb _ hnonneg).mp (by rw [hdiv, ENNReal.ofReal_toReal hνfin])
  have hreal : a * μ.toReal ≤ ν.toReal :=
    (mul_le_mul_of_nonneg_left ((ENNReal.le_ofReal_iff_toReal_le hfinite hnonneg).mp hμ) ha.le).trans_eq hdiv
  have hνeq : ν = ENNReal.ofReal (a * μ.toReal) :=
    le_antisymm hν ((ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hνfin))
  change ν = ENNReal.ofReal a * μ
  rw [hνeq, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hfinite]

omit [CompactSpace X] [Nonempty X] [BorelSpace X] in
theorem closedBallPrice_dividedMetric (σ : Measure X) {M : ℝ → ℝ}
    (hprice : ClosedBallPrice σ M) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    @ClosedBallPrice X (scaledMetric (1 / a) (one_div_pos.mpr ha)) _
      (ENNReal.ofReal (1 / a) • σ) (fun r => M (a * r) / a) := by
  intro x r hr
  have har : a * r ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos ha hr.1, (mul_le_of_le_one_left hr.1.le ha1).trans_lt hr.2⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr ha.le), closedBall_dividedMetric a ha,
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hprice x (a*r) har) ha.le

end Burning

namespace Burning.PriceCalculus

open MeasureTheory Set
open scoped Interval

/-- The primitive after dividing distances and mass by `a` is divided by `a²`. -/
theorem primitive_dividedMetric (M : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    primitive (fun t => M (a*t) / a) r = primitive M (a*r) / a^2 := by
  unfold primitive
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left (f := M) ha.ne',
    mul_zero, smul_eq_mul]
  ring

theorem intervalIntegrable_dividedMetric {M : ℝ → ℝ} (hint : IntervalIntegrable M volume 0 1)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun r => M (a*r) / a) volume 0 1 := by
  have hM : IntervalIntegrable M volume 0 a := by
    apply hint.mono_set
    rw [uIcc_of_le ha.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ha1
  have h := (hM.comp_mul_left (c := a)).div_const a
  simpa only [zero_div, div_self ha.ne'] using h

theorem monotoneOn_dividedMetric {M : ℝ → ℝ} (hM : MonotoneOn M (Icc 0 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : MonotoneOn (fun r => M (a*r) / a) (Icc 0 1) := by
  have hd {r : ℝ} (hr : r ∈ Icc 0 1) : a*r ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.le hr.1, (mul_le_of_le_one_right ha.le hr.2).trans ha1⟩
  exact fun _ h _ h' hl => div_le_div_of_nonneg_right
    (hM (hd h) (hd h') (mul_le_mul_of_nonneg_left hl ha.le)) ha.le

end Burning.PriceCalculus
