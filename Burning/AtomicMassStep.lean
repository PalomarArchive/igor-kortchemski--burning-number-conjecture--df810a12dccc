/-
The local replacement step in the finite atomic mass argument.

The covering parameters are integrated on the open unit interval.  Thus the
cover and price bounds are not needed at either endpoint.  The replacement
algebra is stated for an arbitrary finite family, allowing zero coefficients
and repeated lower breakpoints.
-/
module

public import Burning.RigidityPrice

@[expose] public section

namespace Burning.AtomicMassStep

open MeasureTheory Set
open scoped Interval BigOperators

/-- Replacement by lower scales.  The average cover bound is written using the
nonnegative coefficients `k i`; the charge inequality is its first-moment
bound.  No distinctness hypothesis on the lower breakpoints is needed. -/
theorem replacement_of_cover_average {ι : Type*} (s : Finset ι) (a k : ι → ℝ)
    (F : ℝ → ℝ) {m l r : ℝ} (hm : 0 ≤ m) (hl : 0 < l)
    (hk : ∀ i ∈ s, 0 ≤ k i) (hK : 0 < ∑ i ∈ s, k i)
    (hcharge : (∑ i ∈ s, k i * (r ^ 2 - a i ^ 2)) ≤ l)
    (hlower : ∀ i ∈ s, m * a i ^ 2 ≤ l * F (a i))
    (haverage : m ≤ ∑ i ∈ s, k i * (F r - F (a i))) :
    m * r ^ 2 ≤ l * F r := by
  have hsum_lower : m * (∑ i ∈ s, k i * a i ^ 2) ≤
      l * (∑ i ∈ s, k i * F (a i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      m * (k i * a i ^ 2) = k i * (m * a i ^ 2) := by ring
      _ ≤ k i * (l * F (a i)) := mul_le_mul_of_nonneg_left (hlower i hi) (hk i hi)
      _ = l * (k i * F (a i)) := by ring
  have havg_mul := mul_le_mul_of_nonneg_left haverage hl.le
  have hcharge_mul := mul_le_mul_of_nonneg_left hcharge hm
  have havg_expand : (∑ i ∈ s, k i * (F r - F (a i))) =
      (∑ i ∈ s, k i) * F r - ∑ i ∈ s, k i * F (a i) := by
    calc
      (∑ i ∈ s, k i * (F r - F (a i))) =
          ∑ i ∈ s, (k i * F r - k i * F (a i)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (∑ i ∈ s, k i) * F r - ∑ i ∈ s, k i * F (a i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have hcharge_expand : (∑ i ∈ s, k i * (r ^ 2 - a i ^ 2)) =
      (∑ i ∈ s, k i) * r ^ 2 - ∑ i ∈ s, k i * a i ^ 2 := by
    calc
      (∑ i ∈ s, k i * (r ^ 2 - a i ^ 2)) =
          ∑ i ∈ s, (k i * r ^ 2 - k i * a i ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (∑ i ∈ s, k i) * r ^ 2 - ∑ i ∈ s, k i * a i ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [havg_expand] at havg_mul
  rw [hcharge_expand] at hcharge_mul
  apply le_of_mul_le_mul_left _ hK
  nlinarith

/-- The two-lower-scale form of replacement.  This is useful when a step
density has been decomposed into two uniform measures. -/
theorem replacement_two (F : ℝ → ℝ) {m l r a₀ a₁ k₀ k₁ : ℝ}
    (hm : 0 ≤ m) (hl : 0 < l) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hK : 0 < k₀ + k₁)
    (hcharge : k₀ * (r ^ 2 - a₀ ^ 2) + k₁ * (r ^ 2 - a₁ ^ 2) ≤ l)
    (hlower₀ : m * a₀ ^ 2 ≤ l * F a₀) (hlower₁ : m * a₁ ^ 2 ≤ l * F a₁)
    (haverage : m ≤ k₀ * (F r - F a₀) + k₁ * (F r - F a₁)) :
    m * r ^ 2 ≤ l * F r := by
  have hlo₀ := mul_le_mul_of_nonneg_left hlower₀ hk₀
  have hlo₁ := mul_le_mul_of_nonneg_left hlower₁ hk₁
  have havg_mul := mul_le_mul_of_nonneg_left haverage hl.le
  have hcharge_mul := mul_le_mul_of_nonneg_left hcharge hm
  apply le_of_mul_le_mul_left _ hK
  nlinarith

/-- Integral of the two local radii over the unit parameter interval. -/
theorem integral_two_radii (M : ℝ → ℝ) {A B C r : ℝ}
    (hAr : A < r) (hBr : B < r) (hC : C = A + B - r)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAr_int : IntervalIntegrable M volume A r)
    (h0C : IntervalIntegrable M volume 0 C)
    (hCA : IntervalIntegrable M volume C A) :
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (r - A)) + M (A - t * (r - B)))) =
      (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M C) / (A - C) := by
  have hA0 : r - A ≠ 0 := sub_ne_zero.mpr hAr.ne'
  have hAC : A - C = r - B := by rw [hC]; ring
  have hB0 : r - B ≠ 0 := sub_ne_zero.mpr hBr.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (r - A))) volume 0 1 := by
    have h := (hAr_int.comp_add_left A).comp_mul_left (c := r - A)
    simp only [sub_self, zero_div, div_self hA0] at h
    simpa only [mul_comm] using h
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (r - B))) volume 0 1 := by
    have h := ((hCA.comp_sub_left A).comp_mul_left (c := r - B)).symm
    simp only [sub_self, zero_div, hAC, div_self hB0] at h
    simpa only [mul_comm] using h
  rw [intervalIntegral.integral_add hleft hright]
  have hsplitA := intervalIntegral.integral_add_adjacent_intervals h0A hAr_int
  have hsplitC := intervalIntegral.integral_add_adjacent_intervals h0C hCA
  have hleft_eval : (∫ t in (0 : ℝ)..1, M (A + t * (r - A))) =
      (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) := by
    rw [show (fun t ↦ M (A + t * (r - A))) =
        (fun t ↦ M (A + (r - A) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_add_mul _ hA0]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in A..(A + (r - A)), M s) =
        PriceCalculus.primitive M r - PriceCalculus.primitive M A := by
      rw [show A + (r - A) = r by ring]
      dsimp only [PriceCalculus.primitive] at hsplitA ⊢
      linarith
    rw [hvalue]
    ring
  have hright_eval : (∫ t in (0 : ℝ)..1, M (A - t * (r - B))) =
      (PriceCalculus.primitive M A - PriceCalculus.primitive M C) / (A - C) := by
    rw [show (fun t ↦ M (A - t * (r - B))) =
        (fun t ↦ M (A - (r - B) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_sub_mul _ (sub_ne_zero.mpr hBr.ne')]
    simp only [mul_zero, sub_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in (A - (r - B))..A, M s) =
        PriceCalculus.primitive M A - PriceCalculus.primitive M C := by
      rw [show A - (r - B) = C by rw [hC]; ring]
      dsimp only [PriceCalculus.primitive] at hsplitC ⊢
      linarith
    rw [hvalue, hAC]
    ring
  rw [hleft_eval, hright_eval]

/-- Average the two-cover cost bound on the open parameter interval.  The
closed endpoint cases therefore require no pointwise cover hypothesis. -/
theorem mass_le_two_radii_average (M : ℝ → ℝ) {m A B C r : ℝ}
    (hAr : A < r) (hBr : B < r) (hC : C = A + B - r)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAr_int : IntervalIntegrable M volume A r)
    (h0C : IntervalIntegrable M volume 0 C)
    (hCA : IntervalIntegrable M volume C A)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      m ≤ M (A + t * (r - A)) + M (A - t * (r - B))) :
    m ≤ (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) +
      (PriceCalculus.primitive M A - PriceCalculus.primitive M C) / (A - C) := by
  have hA0 : r - A ≠ 0 := sub_ne_zero.mpr hAr.ne'
  have hAC : A - C = r - B := by rw [hC]; ring
  have hB0 : r - B ≠ 0 := sub_ne_zero.mpr hBr.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (r - A))) volume 0 1 := by
    have h := (hAr_int.comp_add_left A).comp_mul_left (c := r - A)
    simp only [sub_self, zero_div, div_self hA0] at h
    simpa only [mul_comm] using h
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (r - B))) volume 0 1 := by
    have h := ((hCA.comp_sub_left A).comp_mul_left (c := r - B)).symm
    simp only [sub_self, zero_div, hAC, div_self hB0] at h
    simpa only [mul_comm] using h
  calc
    m = ∫ _t in (0 : ℝ)..1, m := by simp
    _ ≤ ∫ t in (0 : ℝ)..1,
        (M (A + t * (r - A)) + M (A - t * (r - B))) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
        (hleft.add hright) hm
    _ = (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M C) / (A - C) :=
      integral_two_radii M hAr hBr hC h0A hAr_int h0C hCA

/-- Integral of one radius moving affinely from `s` to `r`. -/
theorem integral_single_radius (M : ℝ → ℝ) {s r : ℝ} (hsr : s < r)
    (h0s : IntervalIntegrable M volume 0 s)
    (hsr_int : IntervalIntegrable M volume s r) :
    (∫ t in (0 : ℝ)..1, M (s + t * (r - s))) =
      (PriceCalculus.primitive M r - PriceCalculus.primitive M s) / (r - s) := by
  have hne : r - s ≠ 0 := sub_ne_zero.mpr hsr.ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsr_int
  rw [show (fun t ↦ M (s + t * (r - s))) =
      (fun t ↦ M (s + (r - s) * t)) by funext t; ring_nf]
  rw [intervalIntegral.integral_comp_add_mul _ hne]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
  have hvalue : (∫ u in s..(s + (r - s)), M u) =
      PriceCalculus.primitive M r - PriceCalculus.primitive M s := by
    rw [show s + (r - s) = r by ring]
    dsimp only [PriceCalculus.primitive] at hsplit ⊢
    linarith
  rw [hvalue]
  ring

/-- Open-parameter integration for the one-radius family. -/
theorem mass_le_single_radius_average (M : ℝ → ℝ) {m s r : ℝ} (hsr : s < r)
    (h0s : IntervalIntegrable M volume 0 s)
    (hsr_int : IntervalIntegrable M volume s r)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1, m ≤ M (s + t * (r - s))) :
    m ≤ (PriceCalculus.primitive M r - PriceCalculus.primitive M s) / (r - s) := by
  have hne : r - s ≠ 0 := sub_ne_zero.mpr hsr.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (s + t * (r - s))) volume 0 1 := by
    have h := (hsr_int.comp_add_left s).comp_mul_left (c := r - s)
    simp only [sub_self, zero_div, div_self hne] at h
    simpa only [mul_comm] using h
  calc
    m = ∫ _t in (0 : ℝ)..1, m := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, M (s + t * (r - s)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const hleft hm
    _ = (PriceCalculus.primitive M r - PriceCalculus.primitive M s) / (r - s) :=
      integral_single_radius M hsr h0s hsr_int

/-- The two-interval local step.  Writing `C = A+B-r`, the decomposed uniform
measures have coefficients `(r-C)/(A-C)` and `(A-B)/(A-C)`.  The resulting
replacement coefficients below are nonnegative, including when `A = B`.  At
`r = A+B`, `C = 0` and the primitive at zero discharges the lower bound. -/
theorem two_interval_replacement (M : ℝ → ℝ) {m l r A B : ℝ}
    (hm : 0 ≤ m) (hl : 0 < l) (hBA : B ≤ A)
    (hAr : A < r) (hr : r ≤ A + B) (hlen : l = 3 * A + B)
    (hlower : ∀ s, 0 < s → s ≤ A → m * s ^ 2 ≤ l * PriceCalculus.primitive M s)
    (haverage : m ≤
      (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M (A + B - r)) /
          (A - (A + B - r))) :
    m * r ^ 2 ≤ l * PriceCalculus.primitive M r := by
  let C := A + B - r
  have hBr : B < r := hBA.trans_lt hAr
  have hC0 : 0 ≤ C := by dsimp [C]; linarith
  have hCA : C < A := by dsimp [C]; linarith
  have hApos : 0 < A := by nlinarith
  have hB0 : r - B ≠ 0 := sub_ne_zero.mpr hBr.ne'
  have hrA : 0 < r - A := sub_pos.mpr hAr
  have hAC : 0 < A - C := sub_pos.mpr hCA
  have hlowerA : m * A ^ 2 ≤ l * PriceCalculus.primitive M A :=
    hlower A hApos le_rfl
  have hlowerC : m * C ^ 2 ≤ l * PriceCalculus.primitive M C := by
    rcases hC0.eq_or_lt with hCzero | hCpos
    · rw [← hCzero]
      simp [PriceCalculus.primitive]
    · exact hlower C hCpos hCA.le
  let k₀ := 1 / (A - C)
  let k₁ := (A - B) / ((A - C) * (r - A))
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀]; positivity
  have hk₁ : 0 ≤ k₁ := by
    dsimp [k₁]
    exact div_nonneg (sub_nonneg.mpr hBA) (mul_nonneg hAC.le hrA.le)
  have hK : 0 < k₀ + k₁ := by
    have : 0 < k₀ := by dsimp [k₀]; positivity
    linarith
  have hcharge : k₀ * (r ^ 2 - C ^ 2) + k₁ * (r ^ 2 - A ^ 2) ≤ l := by
    have heq : k₀ * (r ^ 2 - C ^ 2) + k₁ * (r ^ 2 - A ^ 2) = 3 * A + B := by
      dsimp [k₀, k₁, C]
      rw [show A - (A + B - r) = r - B by ring]
      field_simp [ne_of_gt hrA, hB0]
      ring
    rw [heq, hlen]
  have hdecomp : m ≤ k₀ * (PriceCalculus.primitive M r - PriceCalculus.primitive M C) +
      k₁ * (PriceCalculus.primitive M r - PriceCalculus.primitive M A) := by
    calc
      m ≤ (PriceCalculus.primitive M r - PriceCalculus.primitive M A) / (r - A) +
          (PriceCalculus.primitive M A - PriceCalculus.primitive M C) / (A - C) := haverage
      _ = k₀ * (PriceCalculus.primitive M r - PriceCalculus.primitive M C) +
          k₁ * (PriceCalculus.primitive M r - PriceCalculus.primitive M A) := by
        dsimp [k₀, k₁]
        rw [show A - (A + B - r) = r - B by ring]
        field_simp [ne_of_gt hrA, hB0]
        ring
  exact replacement_two (PriceCalculus.primitive M) hm hl hk₀ hk₁ hK hcharge hlowerC hlowerA hdecomp

/-- Replacement for the single interval `[s,r]`, with its charge bound. -/
theorem single_interval_replacement (M : ℝ → ℝ) {m l r s : ℝ}
    (hm : 0 ≤ m) (hl : 0 < l) (hsr : s < r) (hcharge : s + r ≤ l)
    (hlower : m * s ^ 2 ≤ l * PriceCalculus.primitive M s)
    (haverage : m ≤
      (PriceCalculus.primitive M r - PriceCalculus.primitive M s) / (r - s)) :
    m * r ^ 2 ≤ l * PriceCalculus.primitive M r := by
  have hpos : 0 < r - s := sub_pos.mpr hsr
  let k := 1 / (r - s)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hK : 0 < k + 0 := by dsimp [k]; positivity
  have hzero : m * (0 : ℝ) ^ 2 ≤ l * PriceCalculus.primitive M 0 := by
    simp [PriceCalculus.primitive]
  have hcharge' : k * (r ^ 2 - s ^ 2) + 0 * (r ^ 2 - (0 : ℝ) ^ 2) ≤ l := by
    have heq : k * (r ^ 2 - s ^ 2) = s + r := by
      dsimp [k]
      field_simp [ne_of_gt hpos]
      ring
    nlinarith
  apply replacement_two (PriceCalculus.primitive M) hm hl hk le_rfl hK hcharge' hlower hzero
  simpa [k, div_eq_mul_inv, mul_comm] using haverage

/-- The complete local analytic replacement step.  For `r ≤ A+B` it uses the
two-radius family.  For larger `r`, it first obtains the inequality at `A+B`
when that breakpoint is not already an allowed lower scale, and then uses the
single-radius family. -/
theorem local_replacement_of_averages (M : ℝ → ℝ) {m l r A B lam : ℝ}
    (hm : 0 ≤ m) (hl : 0 < l) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hAlambda : A ≤ lam / 2) (hlambda : lam < 2 * r) (hlen : l = 3 * A + B)
    (hlower : ∀ s, 0 < s → s ≤ lam / 2 → m * s ^ 2 ≤ l * PriceCalculus.primitive M s)
    (hpair : ∀ q, A < q → q ≤ A + B → q ≤ r → m ≤
      (PriceCalculus.primitive M q - PriceCalculus.primitive M A) / (q - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M (A + B - q)) /
          (A - (A + B - q)))
    (hsingleCharge : A + B < r → A + B + r ≤ l)
    (hsingle : A + B < r → m ≤
      (PriceCalculus.primitive M r - PriceCalculus.primitive M (A + B)) /
        (r - (A + B))) :
    m * r ^ 2 ≤ l * PriceCalculus.primitive M r := by
  have hAr : A < r := by nlinarith
  have hlower' : ∀ s, 0 < s → s ≤ A → m * s ^ 2 ≤ l * PriceCalculus.primitive M s := by
    intro s hs hsA
    exact hlower s hs (hsA.trans hAlambda)
  by_cases hr : r ≤ A + B
  · exact two_interval_replacement M hm hl hBA hAr hr hlen hlower' (hpair r hAr hr le_rfl)
  · have hSr : A + B < r := lt_of_not_ge hr
    have hbase : m * (A + B) ^ 2 ≤ l * PriceCalculus.primitive M (A + B) := by
      by_cases hSpos : 0 < A + B
      · by_cases hAS : A < A + B
        · exact two_interval_replacement M hm hl hBA hAS le_rfl hlen hlower'
            (hpair (A + B) hAS le_rfl hSr.le)
        · have hSeq : A + B = A := by nlinarith
          rw [hSeq]
          exact hlower A (hSeq ▸ hSpos) hAlambda
      · have hSnonneg : 0 ≤ A + B := add_nonneg (hB.trans hBA) hB
        have hSzero : A + B = 0 := le_antisymm (le_of_not_gt hSpos) hSnonneg
        rw [hSzero]
        simp [PriceCalculus.primitive]
    exact single_interval_replacement M hm hl hSr (hsingleCharge hSr) hbase (hsingle hSr)

end Burning.AtomicMassStep
