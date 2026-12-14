module

public import Mathlib

public section

namespace Burning

open scoped BigOperators

private theorem sum_binWidths (edge : ℕ → ℝ) {a m : ℕ} (ham : a ≤ m) :
    (∑ j ∈ Finset.Ico a m, (edge (j + 1) - edge j)) = edge m - edge a := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

/-- In a partition into bins of width at most the discretization error, the
tail beginning at a bin includes at most one extra bin of error. -/
theorem fractional_bin_tail_le (edge load : ℕ → ℝ) {a m : ℕ} (ham : a < m)
    {k ζ : ℝ} (hk : 0 ≤ k) (hζ : 0 ≤ ζ) (hmono : Monotone edge)
    (hright : edge m = 1 - 6 * ζ) (hwidth : edge (a + 1) - edge a ≤ ζ)
    (hload : ∀ j ∈ Finset.Ico a m, load j ≤ (1 - ζ) * k * (edge (j + 1) - edge j)) :
    (∑ j ∈ Finset.Ico a m, load j) ≤ k * (1 - 6 * ζ - edge (a + 1) + ζ) := by
  have h₀ : edge a ≤ edge m := hmono ham.le
  calc
    _ ≤ ∑ j ∈ Finset.Ico a m, (1 - ζ) * k * (edge (j + 1) - edge j) :=
      Finset.sum_le_sum hload
    _ = (1 - ζ) * k * (edge m - edge a) := by
      rw [← Finset.mul_sum, sum_binWidths edge ham.le]
    _ ≤ k * (edge m - edge a) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hζ hk]) (sub_nonneg.mpr h₀)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk

/-- The extra labels spent on at most one mixed piece per bin fit in the
reserved rounding error. -/
theorem deterministic_rounding_slack {B k ζ C : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 6) (hC : 0 ≤ C)
    (hp : (p : ℝ) ≤ 2 / ζ) (hcount : C ≤ 6 * B / ζ + 2)
    (hlarge : 14 * B ≤ k * ζ^3) :
    (p : ℝ) * C ≤ k * ζ := by
  have hp' : (p : ℝ) * ζ ≤ 2 := (le_div_iff₀ hζ).mp hp
  have hcount' : C * ζ ≤ 6 * B + 2 * ζ := by
    calc
      _ ≤ (6 * B / ζ + 2) * ζ := mul_le_mul_of_nonneg_right hcount hζ.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hζ.ne']
  have hscaled : ((p : ℝ) * C) * ζ^2 ≤ (k * ζ) * ζ^2 := calc
    _ = ((p : ℝ) * ζ) * (C * ζ) := by ring
    _ ≤ 2 * (6 * B + 2 * ζ) :=
      mul_le_mul hp' hcount' (mul_nonneg hC hζ.le) (by norm_num)
    _ ≤ 14 * B := by linarith
    _ ≤ k * ζ^3 := hlarge
    _ = _ := by ring
  exact le_of_mul_le_mul_right hscaled (sq_pos_of_pos hζ)

end Burning
