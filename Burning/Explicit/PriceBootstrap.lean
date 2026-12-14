module

public import Burning.PriceCalculus

public section

namespace Burning.PriceBootstrap

open Set MeasureTheory PriceCalculus

/-- A small integral of the negative part forces the price above nine
tenths by radius one tenth. -/
theorem nineTenths_lt_of_small_negativePart {M : ℝ → ℝ} (hM : Monotone M)
    (hsmall : (∫ s in (0 : ℝ)..1, max (1 - M s) 0) < 1 / 100) :
    9 / 10 < M (1 / 10) := by
  let neg (s : ℝ) := max (1 - M s) 0
  have hanti : Antitone neg := fun _ _ hab => max_le_max_right _ (sub_le_sub_left (hM hab) _)
  have hneg (s : ℝ) : 0 ≤ neg s := le_max_right _ _
  have hsplit : (∫ s in (0 : ℝ)..(1 / 10), neg s) +
      (∫ s in (1 / 10 : ℝ)..1, neg s) = (∫ s in (0 : ℝ)..1, neg s) :=
    intervalIntegral.integral_add_adjacent_intervals hanti.intervalIntegrable hanti.intervalIntegrable
  have htail : 0 ≤ ∫ s in (1 / 10 : ℝ)..1, neg s :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s _ => hneg s)
  by_contra! h
  have hhead : (1 / 100 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 10), neg s := by
    calc
      _ = ∫ _s in (0 : ℝ)..(1 / 10), (1 / 10 : ℝ) := by norm_num
      _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        intervalIntegrable_const hanti.intervalIntegrable (fun s hs => by
          have hMs := (hM hs.2.le).trans h
          exact (show (1 / 10 : ℝ) ≤ 1 - M s by linarith).trans (le_max_left _ _))
  change (∫ s in (0 : ℝ)..1, neg s) < 1 / 100 at hsmall
  linarith only [hsplit, htail, hhead, hsmall]

/-- If the common price has unit integral budget, the integral of the
positive part of its deviation from one is at most that of its negative part. -/
theorem positivePart_integral_le_negativePart {M : ℝ → ℝ} (hM : Monotone M)
    (hbudget : primitive M 1 ≤ 1) :
    (∫ s in (0 : ℝ)..1, max (M s - 1) 0) ≤ ∫ s in (0 : ℝ)..1, max (1 - M s) 0 := by
  let pos (s : ℝ) := max (M s - 1) 0
  let neg (s : ℝ) := max (1 - M s) 0
  have hp : Monotone pos := fun _ _ hab => max_le_max_right _ (sub_le_sub_right (hM hab) _)
  have hn : Antitone neg := fun _ _ hab => max_le_max_right _ (sub_le_sub_left (hM hab) _)
  have heq : ∀ s, pos s - neg s = M s - 1 := by
    intro s
    dsimp [pos, neg]
    rcases le_total (M s) 1 with hm | hm
    · rw [max_eq_right (sub_nonpos.mpr hm), max_eq_left (sub_nonneg.mpr hm)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hm), max_eq_right (sub_nonpos.mpr hm), sub_zero]
  have hdiff : (∫ s in (0 : ℝ)..1, pos s) - (∫ s in (0 : ℝ)..1, neg s) =
      primitive M 1 - 1 := by
    rw [← intervalIntegral.integral_sub hp.intervalIntegrable hn.intervalIntegrable]
    simp_rw [heq]
    rw [intervalIntegral.integral_sub hM.intervalIntegrable intervalIntegrable_const]
    simp [primitive]
  change (∫ s in (0 : ℝ)..1, pos s) ≤ ∫ s in (0 : ℝ)..1, neg s
  linarith only [hdiff, hbudget]

/-- The monotone price at any radius below one is bounded by the positive
part budget divided by the remaining length of the radius interval. -/
theorem price_le_one_add_of_positivePart {M : ℝ → ℝ} (hM : Monotone M)
    {E s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hbudget : (∫ t in (0 : ℝ)..1, max (M t - 1) 0) ≤ E) :
    M s ≤ 1 + E / (1 - s) := by
  let pos (t : ℝ) := max (M t - 1) 0
  have hp : Monotone pos := fun _ _ hab => max_le_max_right _ (sub_le_sub_right (hM hab) _)
  have hsplit : (∫ t in (0 : ℝ)..s, pos t) + (∫ t in s..1, pos t) =
      (∫ t in (0 : ℝ)..1, pos t) :=
    intervalIntegral.integral_add_adjacent_intervals hp.intervalIntegrable hp.intervalIntegrable
  have hhead : 0 ≤ ∫ t in (0 : ℝ)..s, pos t :=
    intervalIntegral.integral_nonneg hs.1.le (fun t _ => le_max_right _ _)
  have htail : (M s - 1) * (1 - s) ≤ ∫ t in s..1, pos t := by
    calc
      _ = ∫ _t in s..1, (M s - 1) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hs.2.le
        intervalIntegrable_const hp.intervalIntegrable
        (fun t ht => (sub_le_sub_right (hM ht.1.le) _).trans (le_max_left _ _))
  change (∫ t in (0 : ℝ)..1, pos t) ≤ E at hbudget
  have hbound : (M s - 1) * (1 - s) ≤ E := by
    linarith only [hsplit, hhead, htail, hbudget]
  have hdiv := (le_div_iff₀ (sub_pos.mpr hs.2)).2 hbound
  linarith only [hdiv]

end Burning.PriceBootstrap
