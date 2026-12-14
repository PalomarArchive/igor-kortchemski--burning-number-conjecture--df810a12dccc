/-
The affine two-radius integral and its normalized excess bound from V3 B.2.
Endpoints of the parameter interval are irrelevant to the integral.  Zero
endpoints of the radii are handled separately when proving nonnegativity of
the normalized excess.
-/
module

public import Burning.RigidityPrice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.TwoRadiusPrice

open MeasureTheory Set
open scoped Interval

private theorem intervalIntegrable_first_radius (M : ℝ → ℝ) {A q : ℝ} (hA : A < q)
    (hAq : IntervalIntegrable M volume A q) :
    IntervalIntegrable (fun t ↦ M (A + t * (q - A))) volume 0 1 := by
  have hqA : q - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have h := (hAq.comp_add_left A).comp_mul_left (c := q - A)
  simp only [sub_self, zero_div, div_self hqA] at h
  simpa only [mul_comm] using h

private theorem intervalIntegrable_second_radius (M : ℝ → ℝ) {A B c q : ℝ}
    (hB : B < q) (hc : c = A + B - q) (hcA : IntervalIntegrable M volume c A) :
    IntervalIntegrable (fun t ↦ M (A - t * (q - B))) volume 0 1 := by
  have hqB : q - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  have hAc : A - c = q - B := by rw [hc]; ring
  have h := ((hcA.comp_sub_left A).comp_mul_left (c := q - B)).symm
  simp only [sub_self, zero_div, hAc, div_self hqB] at h
  simpa only [mul_comm] using h

/-- Generalization of `RigidityPrice.integral_normalized_two_radii` from `1`
to an arbitrary strict upper endpoint `q`. -/
theorem integral_normalized_two_radii (M : ℝ → ℝ) {A B c q : ℝ}
    (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAq : IntervalIntegrable M volume A q)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A) :
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)))) =
      (PriceCalculus.primitive M q - PriceCalculus.primitive M A) / (q - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (q - B) := by
  have hqA : q - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have hqB : q - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (q - A))) volume 0 1 :=
    intervalIntegrable_first_radius M hA hAq
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (q - B))) volume 0 1 :=
    intervalIntegrable_second_radius M hB hc hcA
  rw [intervalIntegral.integral_add hleft hright]
  have hsplitA := intervalIntegral.integral_add_adjacent_intervals h0A hAq
  have hsplitc := intervalIntegral.integral_add_adjacent_intervals h0c hcA
  have hleft_eval : (∫ t in (0 : ℝ)..1, M (A + t * (q - A))) =
      (PriceCalculus.primitive M q - PriceCalculus.primitive M A) / (q - A) := by
    rw [show (fun t ↦ M (A + t * (q - A))) =
        (fun t ↦ M (A + (q - A) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_add_mul _ hqA]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in A..(A + (q - A)), M s) =
        PriceCalculus.primitive M q - PriceCalculus.primitive M A := by
      rw [show A + (q - A) = q by ring]
      dsimp only [PriceCalculus.primitive] at hsplitA ⊢
      linarith
    rw [hvalue]
    ring
  have hright_eval : (∫ t in (0 : ℝ)..1, M (A - t * (q - B))) =
      (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (q - B) := by
    rw [show (fun t ↦ M (A - t * (q - B))) =
        (fun t ↦ M (A - (q - B) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_sub_mul _ hqB]
    simp only [mul_zero, sub_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in (A - (q - B))..A, M s) =
        PriceCalculus.primitive M A - PriceCalculus.primitive M c := by
      rw [show A - (q - B) = c by rw [hc]; ring]
      dsimp only [PriceCalculus.primitive] at hsplitc ⊢
      linarith
    rw [hvalue]
    ring
  rw [hleft_eval, hright_eval]

/-- The normalized excess formula uses `l = 3 * A + B`, twice the average
of the sum of the two radii. -/
theorem average_excess_eq (M : ℝ → ℝ) {A B c q m l : ℝ}
    (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (hlpos : 0 < l) (hl : l = 3 * A + B)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAq : IntervalIntegrable M volume A q)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A) :
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) =
      ((PriceCalculus.primitive M q - q ^ 2 * m / l) -
          (PriceCalculus.primitive M A - A ^ 2 * m / l)) / (q - A) +
        ((PriceCalculus.primitive M A - A ^ 2 * m / l) -
          (PriceCalculus.primitive M c - c ^ 2 * m / l)) / (q - B) := by
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (q - A))) volume 0 1 :=
    intervalIntegrable_first_radius M hA hAq
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (q - B))) volume 0 1 :=
    intervalIntegrable_second_radius M hB hc hcA
  rw [intervalIntegral.integral_sub (hleft.add hright) intervalIntegrable_const]
  rw [integral_normalized_two_radii M hA hB hc h0A hAq h0c hcA]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hqA : q - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have hqB : q - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  have hl0 : l ≠ 0 := ne_of_gt hlpos
  field_simp [hqA, hqB, hl0]
  rw [hl, hc]
  ring

/-- The pointwise lower bound on the open parameter interval gives a
nonnegative average excess, without hypotheses at either parameter endpoint. -/
theorem average_excess_nonneg (M : ℝ → ℝ) {A B c q m : ℝ}
    (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (hAq : IntervalIntegrable M volume A q)
    (hcA : IntervalIntegrable M volume c A)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      m ≤ M (A + t * (q - A)) + M (A - t * (q - B))) :
    0 ≤ ∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m) := by
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (q - A))) volume 0 1 :=
    intervalIntegrable_first_radius M hA hAq
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (q - B))) volume 0 1 :=
    intervalIntegrable_second_radius M hB hc hcA
  calc
    0 = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by simp
    _ ≤ ∫ t in (0 : ℝ)..1,
        (M (A + t * (q - A)) + M (A - t * (q - B)) - m) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
        ((hleft.add hright).sub intervalIntegrable_const) fun t ht ↦ sub_nonneg.mpr (hm t ht)

/-- The normalized excess is at most `H(q) / (q - A)`.  Nonnegativity at `A`
and `c` is an explicit hypothesis so that either zero endpoint can be handled
by direct simplification. -/
theorem average_excess_le (M : ℝ → ℝ) {A B c q m l : ℝ}
    (hBA : B ≤ A) (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (hlpos : 0 < l) (hl : l = 3 * A + B)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAq : IntervalIntegrable M volume A q)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A)
    (hHA : 0 ≤ PriceCalculus.primitive M A - A ^ 2 * m / l)
    (hHc : 0 ≤ PriceCalculus.primitive M c - c ^ 2 * m / l) :
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) ≤
        (PriceCalculus.primitive M q - q ^ 2 * m / l) / (q - A) := by
  rw [average_excess_eq M hA hB hc hlpos hl h0A hAq h0c hcA]
  have hqA : 0 < q - A := sub_pos.mpr hA
  have hqB : 0 < q - B := sub_pos.mpr hB
  have hcoef : 0 ≤ (A - B) / ((q - A) * (q - B)) :=
    div_nonneg (sub_nonneg.mpr hBA) (mul_nonneg hqA.le hqB.le)
  have hnonneg : 0 ≤
      (A - B) / ((q - A) * (q - B)) *
          (PriceCalculus.primitive M A - A ^ 2 * m / l) +
        (PriceCalculus.primitive M c - c ^ 2 * m / l) / (q - B) :=
    add_nonneg (mul_nonneg hcoef hHA) (div_nonneg hHc hqB.le)
  have hid :
      (PriceCalculus.primitive M q - q ^ 2 * m / l) / (q - A) -
        (((PriceCalculus.primitive M q - q ^ 2 * m / l) -
            (PriceCalculus.primitive M A - A ^ 2 * m / l)) / (q - A) +
          ((PriceCalculus.primitive M A - A ^ 2 * m / l) -
            (PriceCalculus.primitive M c - c ^ 2 * m / l)) / (q - B)) =
        (A - B) / ((q - A) * (q - B)) *
            (PriceCalculus.primitive M A - A ^ 2 * m / l) +
          (PriceCalculus.primitive M c - c ^ 2 * m / l) / (q - B) := by
    field_simp [ne_of_gt hqA, ne_of_gt hqB]
    ring
  linarith

/-- Both analytic bounds on the average two-radius excess. -/
theorem average_excess_bounds (M : ℝ → ℝ) {A B c q m l : ℝ}
    (hBA : B ≤ A) (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (hlpos : 0 < l) (hl : l = 3 * A + B)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAq : IntervalIntegrable M volume A q)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      m ≤ M (A + t * (q - A)) + M (A - t * (q - B)))
    (hHA : 0 ≤ PriceCalculus.primitive M A - A ^ 2 * m / l)
    (hHc : 0 ≤ PriceCalculus.primitive M c - c ^ 2 * m / l) :
    0 ≤ (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) ∧
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) ≤
        (PriceCalculus.primitive M q - q ^ 2 * m / l) / (q - A) := by
  constructor
  · exact average_excess_nonneg M hA hB hc hAq hcA hm
  · exact average_excess_le M hBA hA hB hc hlpos hl h0A hAq h0c hcA hHA hHc

/-- Interior nonnegativity of `H` suffices at `A` and `c`; when either is zero,
the primitive and the quadratic term both vanish. -/
theorem average_excess_bounds_of_interior (M : ℝ → ℝ) {A B c q m l : ℝ}
    (hBA : B ≤ A) (hAnonneg : 0 ≤ A) (hcnonneg : 0 ≤ c)
    (hA : A < q) (hB : B < q) (hc : c = A + B - q)
    (hlpos : 0 < l) (hl : l = 3 * A + B)
    (h0A : IntervalIntegrable M volume 0 A)
    (hAq : IntervalIntegrable M volume A q)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      m ≤ M (A + t * (q - A)) + M (A - t * (q - B)))
    (hH : ∀ t ∈ Ioo (0 : ℝ) q, 0 ≤ PriceCalculus.primitive M t - t ^ 2 * m / l) :
    0 ≤ (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) ∧
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (q - A)) + M (A - t * (q - B)) - m)) ≤
        (PriceCalculus.primitive M q - q ^ 2 * m / l) / (q - A) := by
  have hcA_order : c ≤ A := by rw [hc]; linarith
  have hcq : c < q := hcA_order.trans_lt hA
  have hHA : 0 ≤ PriceCalculus.primitive M A - A ^ 2 * m / l := by
    rcases hAnonneg.eq_or_lt with hAzero | hApos
    · rw [← hAzero]
      simp [PriceCalculus.primitive]
    · exact hH A ⟨hApos, hA⟩
  have hHc : 0 ≤ PriceCalculus.primitive M c - c ^ 2 * m / l := by
    rcases hcnonneg.eq_or_lt with hczero | hcpos
    · rw [← hczero]
      simp [PriceCalculus.primitive]
    · exact hH c ⟨hcpos, hcq⟩
  exact average_excess_bounds M hBA hA hB hc hlpos hl h0A hAq h0c hcA hm hHA hHc

end Burning.TwoRadiusPrice
