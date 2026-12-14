/-
Exceptional parameters and the lower average excess estimate from V3 B.2.
The integration argument uses only pointwise bounds on the complement of the
exceptional set; in particular, it chooses no centres as functions of the
parameter.
-/
module

public import Burning.Explicit.TwoBallMargin
public import Burning.Explicit.TwoRadiusPrice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.MarginAverage

open MeasureTheory Set
open scoped Interval

/-- The three exceptional half-diameter intervals inside the parameter range
`(0,1)`, for the two affine radii `A + y * (q - A)` and `A - y * (q - B)`. -/
def exceptionalParameters (A B q H₁ H₂ ξ : ℝ) : Set ℝ :=
  Ioo 0 1 ∩
    ((fun y ↦ A + y * (q - A)) ⁻¹' Ico (H₁ - 2 * ξ) H₁ ∪
      (fun y ↦ A - y * (q - B)) ⁻¹' Ico (H₂ - 2 * ξ) H₂ ∪
      (fun y ↦ A + y * (q - A)) ⁻¹' Ico H₁ (H₁ + ξ))

private theorem volume_affine_preimage_Ico_le
    {a s lo hi g : ℝ} (hg : 0 < g) (hs : g ≤ |s|) (hw : 0 ≤ hi - lo) :
    volume ((fun y ↦ a + y * s) ⁻¹' Ico lo hi) ≤ ENNReal.ofReal ((hi - lo) / g) := by
  have hs0 : s ≠ 0 := by
    intro hs0
    rw [hs0, abs_zero] at hs
    linarith
  have hset : (fun y ↦ a + y * s) ⁻¹' Ico lo hi =
      (fun y ↦ y * s) ⁻¹' Ico (lo - a) (hi - a) := by
    ext y
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hinv : |s⁻¹| ≤ g⁻¹ := by
    rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hg hs
  calc
    volume ((fun y ↦ a + y * s) ⁻¹' Ico lo hi)
        ≤ volume ((fun y ↦ y * s) ⁻¹' Ico (lo - a) (hi - a)) := by rw [hset]
    _ = ENNReal.ofReal |s⁻¹| * volume (Ico (lo - a) (hi - a)) :=
      Real.volume_preimage_mul_right hs0 _
    _ = ENNReal.ofReal |s⁻¹| * ENNReal.ofReal (hi - lo) := by
      rw [Real.volume_Ico]
      congr 2
      ring
    _ ≤ ENNReal.ofReal ((hi - lo) / g) := by
      apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness)
        (div_nonneg hw hg.le)).2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_ofReal hw]
      calc
        |s⁻¹| * (hi - lo) ≤ g⁻¹ * (hi - lo) := mul_le_mul_of_nonneg_right hinv hw
        _ = (hi - lo) / g := by ring

/-- An affine radius of absolute slope at least `g` meets an interval of width
`ω` in a parameter set of Lebesgue measure at most `ω / g`. -/
theorem volume_affine_exceptional_interval_le
    {a s lo hi g ξ : ℝ} (hg : 0 < g) (hs : g ≤ |s|) (hξ : 0 < ξ)
    (hwidth : hi - lo = ξ) :
    volume ((fun y ↦ a + y * s) ⁻¹' Ico lo hi) ≤ ENNReal.ofReal (ξ / g) := by
  rw [← hwidth]
  exact volume_affine_preimage_Ico_le hg hs (by rw [hwidth]; exact hξ.le)

/-- The forbidden set occupies at most `5 * ξ / g` of the unit parameter
interval: two intervals of width `2 * ξ` and one of width `ξ`. -/
theorem volume_exceptionalParameters_le
    {A B q H₁ H₂ ξ g : ℝ} (hg : 0 < g)
    (hs₁ : g ≤ |q - A|) (hs₂ : g ≤ |q - B|) (hξ : 0 < ξ) :
    volume (exceptionalParameters A B q H₁ H₂ ξ) ≤ ENNReal.ofReal (5 * ξ / g) := by
  have hfirst := volume_affine_preimage_Ico_le (a := A) (s := q - A)
    (lo := H₁ - 2 * ξ) (hi := H₁) hg hs₁ (by linarith : 0 ≤ H₁ - (H₁ - 2 * ξ))
  have hsecond := volume_affine_preimage_Ico_le (a := A) (s := -(q - B))
    (lo := H₂ - 2 * ξ) (hi := H₂) hg (by simpa only [abs_neg] using hs₂)
    (by linarith : 0 ≤ H₂ - (H₂ - 2 * ξ))
  have hthird := volume_affine_preimage_Ico_le (a := A) (s := q - A)
    (lo := H₁) (hi := H₁ + ξ) hg hs₁ (by linarith : 0 ≤ (H₁ + ξ) - H₁)
  have hwidth₁ : H₁ - (H₁ - 2 * ξ) = 2 * ξ := by ring
  rw [hwidth₁] at hfirst
  have hfirst' :
      volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico (H₁ - 2 * ξ) H₁) ≤
        ENNReal.ofReal (2 * ξ / g) := hfirst
  have hsecond' :
      volume ((fun y ↦ A - y * (q - B)) ⁻¹' Ico (H₂ - 2 * ξ) H₂) ≤
        ENNReal.ofReal (2 * ξ / g) := by
    have heq : (fun y ↦ A - y * (q - B)) = (fun y ↦ A + y * (-(q - B))) := by
      funext y
      ring
    rw [heq]
    have hwidth₂ : H₂ - (H₂ - 2 * ξ) = 2 * ξ := by ring
    rw [hwidth₂] at hsecond
    exact hsecond
  have hwidth₃ : H₁ + ξ - H₁ = ξ := by ring
  rw [hwidth₃] at hthird
  have hthird' :
      volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico H₁ (H₁ + ξ)) ≤
        ENNReal.ofReal (ξ / g) := hthird
  calc
    volume (exceptionalParameters A B q H₁ H₂ ξ)
        ≤ volume
          ((fun y ↦ A + y * (q - A)) ⁻¹' Ico (H₁ - 2 * ξ) H₁ ∪
            (fun y ↦ A - y * (q - B)) ⁻¹' Ico (H₂ - 2 * ξ) H₂ ∪
            (fun y ↦ A + y * (q - A)) ⁻¹' Ico H₁ (H₁ + ξ)) :=
      measure_mono inter_subset_right
    _ ≤ volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico (H₁ - 2 * ξ) H₁ ∪
            (fun y ↦ A - y * (q - B)) ⁻¹' Ico (H₂ - 2 * ξ) H₂) +
          volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico H₁ (H₁ + ξ)) :=
      measure_union_le _ _
    _ ≤ (volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico (H₁ - 2 * ξ) H₁) +
            volume ((fun y ↦ A - y * (q - B)) ⁻¹' Ico (H₂ - 2 * ξ) H₂)) +
          volume ((fun y ↦ A + y * (q - A)) ⁻¹' Ico H₁ (H₁ + ξ)) :=
      add_le_add (measure_union_le _ _) (le_refl _)
    _ ≤ (ENNReal.ofReal (2 * ξ / g) + ENNReal.ofReal (2 * ξ / g)) +
          ENNReal.ofReal (ξ / g) := add_le_add (add_le_add hfirst' hsecond') hthird'
    _ = ENNReal.ofReal (5 * ξ / g) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring


/-- The real-valued form of the exceptional parameter probability bound. -/
theorem measureReal_exceptionalParameters_le
    {A B q H₁ H₂ ξ g : ℝ} (hg : 0 < g)
    (hs₁ : g ≤ |q - A|) (hs₂ : g ≤ |q - B|) (hξ : 0 < ξ) :
    volume.real (exceptionalParameters A B q H₁ H₂ ξ) ≤ 5 * ξ / g := by
  apply (ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ioo])) (by positivity)).1
  exact volume_exceptionalParameters_le hg hs₁ hs₂ hξ

/-- Integrate a nonnegative excess with a pointwise lower bound off a bad set.
This uses only the measure of the bad set and does not choose any objects that
witness the pointwise bound. -/
theorem average_excess_lower_of_pointwise
    {Z : ℝ → ℝ} {E : Set ℝ} {p K : ℝ}
    (hE : MeasurableSet E) (hEsub : E ⊆ Ioo 0 1)
    (hmeasure : volume.real E ≤ p) (hK : 0 ≤ K)
    (hZ : IntervalIntegrable Z volume 0 1)
    (hnonneg : ∀ y ∈ Ioo 0 1, 0 ≤ Z y)
    (hgood : ∀ y ∈ Ioo 0 1 \ E, K ≤ Z y) :
    (1 - p) * K ≤ ∫ y in (0 : ℝ)..1, Z y := by
  have hZI : IntegrableOn Z (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hZ
  have hIoo : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    simp [MeasureTheory.measureReal_def]
  have hmeasureGood : 1 - p ≤ volume.real (Ioo 0 1 \ E) := by
    have hdiff := le_measureReal_sdiff (μ := volume) (s₁ := Ioo (0 : ℝ) 1) (s₂ := E)
      (measure_ne_top_of_subset hEsub (by simp [Real.volume_Ioo]))
    rw [hIoo] at hdiff
    linarith
  have hbad : 0 ≤ ∫ y in Ioo 0 1 ∩ E, Z y :=
    setIntegral_nonneg (measurableSet_Ioo.inter hE) fun y hy ↦ hnonneg y hy.1
  have hgoodIntegral : K * volume.real (Ioo 0 1 \ E) ≤ ∫ y in Ioo 0 1 \ E, Z y :=
    setIntegral_ge_of_const_le_real (measurableSet_Ioo.diff hE)
      (measure_ne_top_of_subset sdiff_subset (by simp [Real.volume_Ioo]))
      hgood (hZI.mono sdiff_subset le_rfl)
  calc
    (1 - p) * K ≤ volume.real (Ioo 0 1 \ E) * K :=
      mul_le_mul_of_nonneg_right hmeasureGood hK
    _ = K * volume.real (Ioo 0 1 \ E) := by ring
    _ ≤ ∫ y in Ioo 0 1 \ E, Z y := hgoodIntegral
    _ ≤ (∫ y in Ioo 0 1 ∩ E, Z y) + ∫ y in Ioo 0 1 \ E, Z y :=
      le_add_of_nonneg_left hbad
    _ = ∫ y in Ioo 0 1, Z y := integral_inter_add_sdiff hE hZI
    _ = ∫ y in (0 : ℝ)..1, Z y := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]

/-- The manuscript lower bound. On the complement of the three exceptional
intervals, `ξ - 2 * z` is a pointwise lower bound for the excess. With margin
`ξ = 6 * η`, slope bound `g ≥ 35 * η`, and extra mass at least `η`, the average
excess is at least `η / 7`. -/
theorem manuscript_average_excess_lower
    {Z : ℝ → ℝ} {A B q H₁ H₂ ξ g η z : ℝ}
    (hη : 0 < η) (hξ : ξ = 6 * η) (hg : 35 * η ≤ g)
    (hs₁ : g ≤ |q - A|) (hs₂ : g ≤ |q - B|)
    (hmass : η ≤ ξ - 2 * z) (hZ : IntervalIntegrable Z volume 0 1)
    (hnonneg : ∀ y ∈ Ioo 0 1, 0 ≤ Z y)
    (hgood : ∀ y ∈ Ioo 0 1 \ exceptionalParameters A B q H₁ H₂ ξ,
      ξ - 2 * z ≤ Z y) :
    η / 7 ≤ ∫ y in (0 : ℝ)..1, Z y := by
  have hgpos : 0 < g := by linarith
  have hξpos : 0 < ξ := by rw [hξ]; linarith
  let E := exceptionalParameters A B q H₁ H₂ ξ
  have hf₁ : Measurable (fun y ↦ A + y * (q - A)) :=
    measurable_const.add (measurable_id.mul measurable_const)
  have hf₂ : Measurable (fun y ↦ A - y * (q - B)) :=
    measurable_const.sub (measurable_id.mul measurable_const)
  have hE : MeasurableSet E := by
    exact measurableSet_Ioo.inter
      (((hf₁ measurableSet_Ico).union (hf₂ measurableSet_Ico)).union (hf₁ measurableSet_Ico))
  have hEsub : E ⊆ Ioo 0 1 := inter_subset_left
  have hmeasure : volume.real E ≤ 5 * ξ / g :=
    measureReal_exceptionalParameters_le hgpos hs₁ hs₂ hξpos
  have hK : 0 ≤ ξ - 2 * z := by linarith
  have haverage := average_excess_lower_of_pointwise hE hEsub hmeasure hK hZ hnonneg hgood
  have hdiv : 5 * (6 * η) / g ≤ 6 / 7 := by
    apply (div_le_iff₀ hgpos).2
    nlinarith
  have hfraction : (1 : ℝ) / 7 ≤ 1 - 5 * ξ / g := by
    rw [hξ]
    linarith
  calc
    η / 7 = (1 / 7) * η := by ring
    _ ≤ (1 - 5 * ξ / g) * (ξ - 2 * z) :=
      mul_le_mul hfraction hmass hη.le (by linarith)
    _ ≤ ∫ y in (0 : ℝ)..1, Z y := haverage

end Burning.MarginAverage
