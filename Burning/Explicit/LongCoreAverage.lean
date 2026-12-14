module

public import Burning.Explicit.MarginAverage
public import Burning.Explicit.PriceSlack
public import Burning.Explicit.TwoRadiusPrice

public section

namespace Burning.PriceSlack

open Set MeasureTheory PriceCalculus

/-- The two-ball price excess would have incompatible lower and upper
averages for a short exterior group with the stated margin surplus. -/
theorem twoRadius_contradiction (M : ℝ → ℝ) (hmono : Monotone M)
    {ℓ m A B q η δ H₁ H₂ z : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η^2)
    (hℓ : 0 < ℓ) (hℓlow : 2 - 75 * η ≤ ℓ) (hm : ℓ - δ ≤ m)
    (hl : 3 * A + B = ℓ) (hB : 0 ≤ B) (hBA : B ≤ A) (hA : A ≤ 1 - 75 * η / 2)
    (hq : 0 < q) (hq1 : q ≤ 1) (hqℓ : q ≤ ℓ) (hqsum : q ≤ A + B)
    (hbudget : primitive M 1 ≤ 1) (hcoverq : ∀ s ∈ Ioo q 1, m ≤ M s)
    (hH : ∀ t ∈ Ioc (0 : ℝ) q, 0 ≤ primitive M t - t^2 * m / ℓ)
    (hcost : ∀ y ∈ Ioo (0 : ℝ) 1, m ≤ M (A + y * (q - A)) + M (A - y * (q - B)))
    (hmass : η ≤ 6 * η - 2 * z)
    (hgood : ∀ y ∈ Ioo (0 : ℝ) 1 \
      MarginAverage.exceptionalParameters A B q H₁ H₂ (6 * η),
      6 * η - 2 * z ≤ M (A + y * (q - A)) + M (A - y * (q - B)) - m) :
    False := by
  let e := max (2 - ℓ) 0
  let g : ℝ := if 2 ≤ ℓ then 35 * η else 1 / 4
  let Z := fun y : ℝ => M (A + y * (q - A)) + M (A - y * (q - B)) - m
  have he : 0 ≤ e := le_max_right _ _
  have hslack := excess_le_of_monotone M hmono hℓ hq.le hq1 hqℓ hδ hm hbudget hcoverq
  have hslack0 : 0 ≤ e * (1 - q) - (1 - q)^2 + δ := (hH q ⟨hq, le_rfl⟩).trans hslack
  have hqnear := one_sub_le_of_slack he hη.le hδsmall hslack0
  have hgap : g ≤ q - A :=
    averagedRadii_gap hη (hηsmall.trans (by norm_num)) hℓlow hl hB hA hqnear
  have hg : 35 * η ≤ g := by
    unfold g
    split
    · exact le_rfl
    · linarith only [hηsmall]
  have hgp : 0 < g := (by positivity : 0 < 35 * η).trans_le hg
  have hAq : A < q := sub_pos.mp (hgp.trans_le hgap)
  have hBq : B < q := hBA.trans_lt hAq
  have hZ : IntervalIntegrable Z volume 0 1 := by
    have hleft : Monotone (fun y : ℝ => A + y * (q - A)) :=
      fun _ _ hy => add_le_add_right (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hAq.le)) A
    have hright : Antitone (fun y : ℝ => A - y * (q - B)) :=
      fun _ _ hy => sub_le_sub_left (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hBq.le)) A
    exact ((hmono.comp hleft).intervalIntegrable.add
      (hmono.comp_antitone hright).intervalIntegrable).sub intervalIntegrable_const
  have hlower : η / 7 ≤ ∫ y in (0 : ℝ)..1, Z y := by
    refine MarginAverage.manuscript_average_excess_lower hη rfl hg ?_ ?_ hmass hZ
      (fun y hy => sub_nonneg.mpr (hcost y hy)) hgood
    · rw [abs_of_pos (sub_pos.mpr hAq)]
      exact hgap
    · rw [abs_of_pos (sub_pos.mpr hBq)]
      linarith only [hgap, hBA]
  have hu : (∫ y in (0 : ℝ)..1, Z y) ≤ (primitive M q - q^2 * m / ℓ) / (q - A) :=
    (TwoRadiusPrice.average_excess_bounds_of_interior M hBA (hB.trans hBA)
      (sub_nonneg.mpr hqsum) hAq hBq rfl hℓ hl.symm
      hmono.intervalIntegrable hmono.intervalIntegrable hmono.intervalIntegrable hmono.intervalIntegrable
      hcost (fun y hy => hH y ⟨hy.1, hy.2.le⟩)).2
  have hnum : primitive M q - q^2 * m / ℓ ≤ e^2 / 4 + δ := by
    nlinarith only [hslack, sq_nonneg (1 - q - e / 2)]
  have hbound : e^2 / 4 + δ < η / 10 * (q - A) := by
    have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ η / 10)
    by_cases h : 2 ≤ ℓ
    · have heq : e = 0 := max_eq_right (sub_nonpos.mpr h)
      simp only [g, ite_eq_left h] at hmul
      rw [heq]
      nlinarith only [hmul, hδsmall, sq_pos_of_pos hη]
    · have hel : e ≤ 75 * η := by
        unfold e
        exact max_le (by linarith only [hℓlow]) (by positivity)
      have he2 := mul_le_mul hel hel he (by positivity : 0 ≤ 75 * η)
      have hη2 := mul_le_mul_of_nonneg_left hηsmall hη.le
      simp only [g, ite_eq_right h] at hmul
      nlinarith only [hδsmall, he2, hη2, hmul, hη]
  have hstrict : (primitive M q - q^2 * m / ℓ) / (q - A) < η / 10 :=
    (div_lt_iff₀ (sub_pos.mpr hAq)).2 (hnum.trans_lt hbound)
  linarith only [hlower, hu, hstrict, hη]

end Burning.PriceSlack
