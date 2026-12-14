module

public import Burning.ContourRigidity
public import Burning.PriceDiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus PriceDiagonal
open scoped ENNReal Interval Topology

/-- Extend an interior price by zero for purposes of integration. -/
noncomputable def extendOpenPrice (M : Radius → ℝ) (r : ℝ) : ℝ :=
  if hr : r ∈ Ioo (0 : ℝ) 1 then M ⟨r, hr⟩ else 0

theorem extendOpenPrice_apply (M : Radius → ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    extendOpenPrice M r = M ⟨r, hr⟩ := dite_eq_left hr

theorem monotoneOn_extendOpenPrice {M : Radius → ℝ} (hM : Monotone M) :
    MonotoneOn (extendOpenPrice M) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [extendOpenPrice_apply M hx, extendOpenPrice_apply M hy]
  exact hM hxy

/-- The pointwise limit at continuity radii has integral at most the limiting
budget, even when the budgets of the approximating prices vary. -/
theorem integral_le_one_of_price_limit (A : ℕ → ℝ → ℝ) (M : Radius → ℝ)
    (hM : Monotone M) (hM0 : ∀ r, 0 ≤ M r)
    (hAint : ∀ i, IntervalIntegrable (A i) volume 0 1)
    (hA0 : ∀ i r, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ A i r)
    (budget : ℕ → ℝ) (hBudget : Tendsto budget atTop (𝓝 1))
    (hA : ∀ i, primitive (A i) 1 ≤ budget i)
    (hLim : ∀ r : Radius, ContinuousAt M r → Tendsto (fun i => A i r) atTop (𝓝 (M r))) :
    IntervalIntegrable (extendOpenPrice M) volume 0 1 ∧ primitive (extendOpenPrice M) 1 ≤ 1 := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hD : ((Subtype.val : Radius → ℝ) '' {r | ¬ ContinuousAt M r}).Countable :=
    hM.countable_not_continuousAt.image _
  have hlim : ∀ᵐ r ∂ν, Tendsto (fun i => A i r) atTop (𝓝 (extendOpenPrice M r)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hD.ae_notMem ν] with r hr hnot
    rw [extendOpenPrice_apply M hr]
    exact hLim ⟨r, hr⟩ (by by_contra hn; exact hnot ⟨⟨r, hr⟩, hn, rfl⟩)
  have hmeas : Measurable (extendOpenPrice M) :=
    hM.measurable.dite (g := fun _ => 0) measurable_const measurableSet_Ioo
  have hM0' : 0 ≤ᵐ[ν] extendOpenPrice M := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [Pi.zero_apply, extendOpenPrice_apply M hr]
    exact hM0 ⟨r, hr⟩
  have hAint' (i : ℕ) : Integrable (A i) ν :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hAint i)
  have hA0' (i : ℕ) : 0 ≤ᵐ[ν] A i := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact hA0 i r hr
  have hBound (i : ℕ) : ∫⁻ r, ENNReal.ofReal (A i r) ∂ν ≤ ENNReal.ofReal (budget i) := by
    have hPrim : primitive (A i) 1 = ∫ r, A i r ∂ν := by
      rw [primitive, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have he := integral_eq_lintegral_of_nonneg_ae (hA0' i) (hAint' i).aestronglyMeasurable
    have hfin : (∫⁻ r, ENNReal.ofReal (A i r) ∂ν) ≠ ∞ :=
      ((hasFiniteIntegral_iff_ofReal (hA0' i)).mp (hAint' i).2).ne
    rw [← ENNReal.ofReal_toReal hfin, ← he, ← hPrim]
    exact ENNReal.ofReal_le_ofReal (hA i)
  have hFatou : ∫⁻ r, ENNReal.ofReal (extendOpenPrice M r) ∂ν ≤ 1 := by
    calc
      _ = ∫⁻ r, liminf (fun i => ENNReal.ofReal (A i r)) atTop ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with r hr
          exact (ENNReal.tendsto_ofReal hr).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ r, ENNReal.ofReal (A i r) ∂ν) atTop :=
        lintegral_liminf_le' (fun i => (hAint' i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun i => ENNReal.ofReal (budget i)) atTop :=
        liminf_le_liminf (Eventually.of_forall hBound)
      _ = 1 := by rw [(ENNReal.tendsto_ofReal hBudget).liminf_eq, ENNReal.ofReal_one]
  have hfin : HasFiniteIntegral (extendOpenPrice M) ν :=
    (hasFiniteIntegral_iff_ofReal hM0').mpr (hFatou.trans_lt ENNReal.one_lt_top)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ⟨hmeas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [primitive, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  change (∫ r, extendOpenPrice M r ∂ν) ≤ 1
  rw [integral_eq_lintegral_of_nonneg_ae hM0' hmeas.aestronglyMeasurable]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hFatou

/-- Budgets up to radii tending to one suffice for the same Fatou conclusion. -/
theorem integral_le_one_of_local_price_limit (A : ℕ → ℝ → ℝ) (M : Radius → ℝ)
    (hM : Monotone M) (hM0 : ∀ r, 0 ≤ M r)
    (hAint : ∀ i, IntervalIntegrable (A i) volume 0 1)
    (hA0 : ∀ i r, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ A i r)
    (R : ℕ → ℝ) (hR : ∀ i, R i ∈ Ioc (0 : ℝ) 1) (hRlim : Tendsto R atTop (𝓝 1))
    (hA : ∀ i, primitive (A i) (R i) ≤ 1)
    (hLim : ∀ r : Radius, ContinuousAt M r → Tendsto (fun i => A i r) atTop (𝓝 (M r))) :
    IntervalIntegrable (extendOpenPrice M) volume 0 1 ∧ primitive (extendOpenPrice M) 1 ≤ 1 := by
  let cut (i : ℕ) := (Iio (R i)).indicator (A i)
  have hcut (i : ℕ) : IntervalIntegrable (cut i) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hAint i)).indicator
        measurableSet_Iio)
  have hcut0 (i : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ cut i r := by
    change 0 ≤ (Iio (R i)).indicator (A i) r
    by_cases hs : r ∈ Iio (R i)
    · rw [indicator_of_mem hs]
      exact hA0 i r hr
    · rw [indicator_of_notMem hs]
  have hbudget (i : ℕ) : primitive (cut i) 1 ≤ 1 := by
    have hset : Ioo (0 : ℝ) 1 ∩ Iio (R i) = Ioo 0 (R i) := by
      ext r
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (hR i).2⟩, h.2⟩⟩
    calc
      primitive (cut i) 1 = ∫ r in Ioo (0 : ℝ) 1, (Iio (R i)).indicator (A i) r := by
        rw [primitive, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = ∫ r in Ioo (0 : ℝ) (R i), A i r := by rw [setIntegral_indicator measurableSet_Iio, hset]
      _ = primitive (A i) (R i) := by
        rw [primitive, intervalIntegral.integral_of_le (hR i).1.le, integral_Ioc_eq_integral_Ioo]
      _ ≤ 1 := hA i
  have hlim (r : Radius) (hr : ContinuousAt M r) :
      Tendsto (fun i => cut i r) atTop (𝓝 (M r)) := by
    refine (hLim r hr).congr' ?_
    filter_upwards [hRlim.eventually (Ioi_mem_nhds r.property.2)] with i hi
    exact (indicator_of_mem (show (r : ℝ) ∈ Iio (R i) from hi) _).symm
  exact integral_le_one_of_price_limit cut M hM hM0 hcut hcut0 (fun _ => 1)
    tendsto_const_nhds hbudget hlim

/-- Monotone prices have continuity radii tending to each interior radius from above. -/
theorem exists_right_continuity_radii {M : Radius → ℝ} (hM : Monotone M) (r : Radius) :
    ∃ q : ℕ → Radius, (∀ j, r < q j) ∧ (∀ j, ContinuousAt M (q j)) ∧
      Tendsto q atTop (𝓝[Ici r] r) := by
  let D := (Subtype.val : Radius → ℝ) '' {s | ¬ ContinuousAt M s}
  have hd : Dense Dᶜ := (hM.countable_not_continuousAt.image (Subtype.val : Radius → ℝ)).dense_compl ℝ
  have hex (j : ℕ) : ∃ q : Radius, r < q ∧ ContinuousAt M q ∧
      (q : ℝ) - (r : ℝ) ≤ 1 / ((j : ℝ) + 1) := by
    let b := min 1 ((r : ℝ) + 1 / ((j : ℝ) + 1))
    have hb : (r : ℝ) < b := lt_min r.property.2 (lt_add_of_pos_right _ (by positivity))
    obtain ⟨s, hsD, hs⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨r.property.1.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
    let q : Radius := ⟨s, hs'⟩
    refine ⟨q, hs.1, ?_, ?_⟩
    · by_contra hn
      exact hsD ⟨q, hn, rfl⟩
    · have hsb := hs.2.le.trans (min_le_right (1 : ℝ) ((r : ℝ) + 1 / ((j : ℝ) + 1)))
      change s - (r : ℝ) ≤ 1 / ((j : ℝ) + 1)
      linarith
  choose q hq hcont hnear using hex
  have hlim : Tendsto (fun j => (q j : ℝ) - (r : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun j => sub_nonneg.mpr (hq j).le) hnear tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 (r : ℝ)) := by
    simpa only [sub_add_cancel, zero_add] using hlim.add_const (r : ℝ)
  exact ⟨q, hq, hcont, tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_subtype_rng.mpr hlim', Filter.Eventually.of_forall fun j => (hq j).le⟩⟩

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- A common right-continuous price dominates the closed balls of the weak
contour limit when it is the limit of prices at its continuity radii. -/
theorem closedBallPrice_of_contour_limit
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {ν : ℕ → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (hμ : Tendsto ν atTop (𝓝 μ)) (A : ℕ → ℝ → ℝ) (M : Radius → ℝ)
    (hM : Monotone M) (hM0 : ∀ r, 0 ≤ M r)
    (hRight : ∀ r, ContinuousWithinAt M (Ici r) r)
    (hPriceLim : ∀ r : Radius, ContinuousAt M r →
      Tendsto (fun i => A i r) atTop (𝓝 (M r)))
    (hbound : ∀ r : Radius, ∀ᶠ i in atTop, ∀ t : unitInterval,
      ((ν i).map (points i)).toMeasure (closedBall (points i t) r) ≤ ENNReal.ofReal (A i r)) :
    ClosedBallPrice (Measure.map (Coding.projection g) (μ : Measure unitInterval))
      (extendOpenPrice M) := by
  intro x r hr
  let r' : Radius := ⟨r, hr⟩
  obtain ⟨q, hq, hcont, hlim⟩ := exists_right_continuity_radii hM r'
  obtain ⟨t, rfl⟩ := Coding.projection_surjective g x
  have htarget := ENNReal.tendsto_ofReal ((hRight r').tendsto.comp hlim)
  have hb : Measure.map (Coding.projection g) (μ : Measure unitInterval)
      (closedBall (Coding.projection g t) r) ≤ ENNReal.ofReal (M r') := by
    apply ge_of_tendsto' htarget
    intro j
    have hj : r < (q j : ℝ) := hq j
    have hp : ∀ᶠ i in atTop,
        (ν i : Measure unitInterval) (points i ⁻¹' closedBall (points i t) (q j : ℝ)) ≤
          ENNReal.ofReal (A i (q j)) := by
      filter_upwards [hbound (q j)] with i hi
      have hb := hi t
      rwa [FiniteMeasure.toMeasure_map,
        Measure.map_apply (points i).continuous.measurable isClosed_closedBall.measurableSet] at hb
    exact map_closedBall_le_of_tendsto_price hμ (Coding.continuous_projection g)
      (r := r) (u := (r + (q j : ℝ))/2) (v := (q j : ℝ)) (by linarith) (by linarith)
      (eventually_span_contour_distance_le height points hmetric hh (by linarith)) hp
      (ENNReal.tendsto_ofReal (hPriceLim (q j) (hcont j)))
  rw [extendOpenPrice_apply M hr]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (hM0 r'))

end Burning
