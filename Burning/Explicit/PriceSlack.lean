module

public import Burning.PriceCalculus

public section

namespace Burning.PriceSlack

open Set MeasureTheory PriceCalculus

/-- A mass lower bound and a unit integral budget control the excess
above the quadratic lower bound at a covering radius. -/
theorem excess_le {ℓ m q δ F : ℝ} (hℓ : 0 < ℓ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqℓ : q ≤ ℓ)
    (hδ : 0 ≤ δ) (hm : ℓ - δ ≤ m) (hF : F + m * (1 - q) ≤ 1) :
    F - q^2 * m / ℓ ≤ max (2 - ℓ) 0 * (1 - q) - (1 - q)^2 + δ := by
  have hqmul : q^2 ≤ ℓ * q := by nlinarith only [mul_le_mul_of_nonneg_right hqℓ hq]
  have hqdiv : q^2 / ℓ ≤ q := (div_le_iff₀ hℓ).2 (by simpa [mul_comm] using hqmul)
  have hd : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hqdiv0 : 0 ≤ q^2 / ℓ := by positivity
  let c := 1 - q + q^2 / ℓ
  have hc : 0 ≤ c := add_nonneg hd hqdiv0
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hmul := mul_le_mul_of_nonneg_right hm hc
  have hδmul := mul_le_mul_of_nonneg_left hc1 hδ
  have hfactor : m * c = m * (1 - q) + q^2 * m / ℓ := by
    dsimp [c]
    ring
  have hlength : ℓ * c = ℓ * (1 - q) + q^2 := by
    dsimp [c]
    field_simp [hℓ.ne']
  have hprod := mul_le_mul_of_nonneg_right (le_max_left (2 - ℓ) 0) hd
  nlinarith only [hF, hmul, hδmul, hfactor, hlength, hprod]

/-- On every radius above the covering radius, the price dominates the
subtree mass. Integrating this bound gives the hypothesis of `excess_le`. -/
theorem excess_le_of_monotone (M : ℝ → ℝ) (hmono : Monotone M) {ℓ m q δ : ℝ}
    (hℓ : 0 < ℓ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqℓ : q ≤ ℓ)
    (hδ : 0 ≤ δ) (hm : ℓ - δ ≤ m) (hbudget : primitive M 1 ≤ 1)
    (hprice : ∀ s ∈ Ioo q 1, m ≤ M s) :
    primitive M q - q^2 * m / ℓ ≤ max (2 - ℓ) 0 * (1 - q) - (1 - q)^2 + δ := by
  have htail : m * (1 - q) ≤ ∫ t in q..1, M t := by
    calc
      _ = ∫ _t in q..1, m := by simp [mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hq1 intervalIntegrable_const
        hmono.intervalIntegrable hprice
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (μ := volume) (a := 0) (b := q))
    (hmono.intervalIntegrable (μ := volume) (a := q) (b := 1))
  change primitive M q + (∫ t in q..1, M t) = primitive M 1 at hsplit
  apply excess_le hℓ hq hq1 hqℓ hδ hm
  linarith only [hbudget, hsplit, htail]

/-- The slack bound limits how far the covering radius can fall below one. -/
theorem one_sub_le_of_slack {d e δ η : ℝ} (he : 0 ≤ e) (hη : 0 ≤ η)
    (hδ : δ ≤ 3 * η^2) (hslack : 0 ≤ e * d - d^2 + δ) :
    d ≤ e + 2 * η := by
  by_contra! h
  have hd : 2 * η < d := by linarith
  have h0 : 0 < d := lt_of_le_of_lt (by positivity) hd
  have hmul := mul_lt_mul_of_pos_left (show 2 * η < d - e by linarith) h0
  have hmul' := mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ 2 * η)
  nlinarith only [hslack, hδ, hmul, hmul', sq_nonneg η]

/-- The two affine radii have slopes large enough for the average-price
argument, in each of the two length ranges. -/
theorem averagedRadii_gap {ℓ A B q η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 10000) (hℓlow : 2 - 75 * η ≤ ℓ)
    (hl : 3 * A + B = ℓ) (hB : 0 ≤ B) (hA : A ≤ 1 - 75 * η / 2)
    (hq : 1 - q ≤ max (2 - ℓ) 0 + 2 * η) :
    (if 2 ≤ ℓ then 35 * η else 1 / 4) ≤ q - A := by
  by_cases h : 2 ≤ ℓ
  · rw [ite_eq_left h, max_eq_right (sub_nonpos.mpr h)] at *
    linarith only [hη, hq, hA]
  · rw [ite_eq_right h, max_eq_left (sub_nonneg.mpr (le_of_not_ge h))] at *
    linarith only [h, hℓlow, hl, hB, hq, hηsmall]

/-- Monotonicity and the quadratic bound on the primitive control the price
on the interval above the test radius. -/
theorem price_le_one_add {M : ℝ → ℝ} (hmono : Monotone M) {s ℓ δ : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    (hbudget : primitive M 1 ≤ 1)
    (hquad : (1 - δ / ℓ) * s^2 ≤ primitive M s) :
    M s ≤ 1 + s + δ / (ℓ * (1 - s)) := by
  have htail : (1 - s) * M s ≤ ∫ t in s..1, M t := by
    calc
      _ = ∫ _t in s..1, M s := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hs.2.le
        intervalIntegrable_const hmono.intervalIntegrable (fun _ ht => hmono ht.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (μ := volume) (a := 0) (b := s))
    (hmono.intervalIntegrable (μ := volume) (a := s) (b := 1))
  change primitive M s + (∫ t in s..1, M t) = primitive M 1 at hsplit
  have hsquare : s^2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hmul := mul_le_mul_of_nonneg_left hsquare (div_nonneg hδ hℓ.le)
  have hd : 0 < 1 - s := sub_pos.mpr hs.2
  have hb : (1 - s) * M s ≤ 1 - (1 - δ / ℓ) * s^2 := by
    linarith only [hsplit, htail, hbudget, hquad]
  calc
    _ ≤ (1 - (1 - δ / ℓ) * s^2) / (1 - s) :=
      (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hb)
    _ ≤ (1 - s^2 + δ / ℓ) / (1 - s) :=
      div_le_div_of_nonneg_right (by nlinarith only [hmul]) hd.le
    _ = _ := by field_simp [hℓ.ne', hd.ne']; ring

end Burning.PriceSlack
