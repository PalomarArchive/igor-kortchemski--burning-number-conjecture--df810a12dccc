/-
The quantitative mass-deficit and typicality estimates of §4.3.
-/
module

public import Mathlib

@[expose] public section

namespace Burning.MassDeficit

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- The abstract finite inputs for §4.3.  The radius is `1 - 6 * zeta`. -/
structure Input (I : Type*) [Fintype I] where
  zeta : ℝ
  k : ℝ
  ell : I → ℝ
  sigma : I → ℝ
  zeta_nonneg : 0 ≤ zeta
  zeta_lt : zeta < 1 / 6
  k_nonneg : 0 ≤ k
  ell_pos : ∀ i, 0 < ell i
  sigma_nonneg : ∀ i, 0 ≤ sigma i
  sigma_le : ∀ i, sigma i ≤ ell i / (1 - 6 * zeta) ^ 2
  mass_sum : (1 - zeta) * k < ∑ i, sigma i
  length_sum : ∑ i, ell i ≤ k

namespace Input

/-- The radius in the mass bound. -/
def radius (s : Input I) : ℝ := 1 - 6 * s.zeta

/-- The largest mass allowed on piece `i`. -/
noncomputable def capacity (s : Input I) (i : I) : ℝ := s.ell i / s.radius ^ 2

/-- The nonnegative mass deficit on one piece. -/
noncomputable def deficit (s : Input I) (i : I) : ℝ := s.capacity i - s.sigma i

/-- The sum of all one-piece deficits. -/
noncomputable def totalDeficit (s : Input I) : ℝ := ∑ i, s.deficit i

/-- The total length `L_k`. -/
def totalLength (s : Input I) : ℝ := ∑ i, s.ell i

/-- Typicality relative to the mass capacity `ell / r²`. -/
def IsTypical (s : Input I) (i : I) : Prop :=
  (1 - Real.sqrt s.zeta) * s.capacity i ≤ s.sigma i

/-- The finite set of atypical pieces. -/
noncomputable def atypical (s : Input I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬s.IsTypical i

/-- The sum of the lengths of the atypical pieces. -/
noncomputable def atypicalLength (s : Input I) : ℝ := ∑ i ∈ s.atypical, s.ell i

lemma radius_pos (s : Input I) : 0 < s.radius := by
  unfold radius
  linarith [s.zeta_lt]

lemma deficit_nonneg (s : Input I) (i : I) : 0 ≤ s.deficit i := by
  apply sub_nonneg.mpr
  simpa only [capacity, radius] using s.sigma_le i

/-- The exact rational factor in the total-deficit estimate. -/
theorem totalDeficit_lt_exact (s : Input I) :
    s.totalDeficit <
      (s.zeta * (13 - 48 * s.zeta + 36 * s.zeta ^ 2) / s.radius ^ 2) * s.k := by
  classical
  have hdiv : (∑ i, s.ell i) / s.radius ^ 2 ≤ s.k / s.radius ^ 2 :=
    div_le_div_of_nonneg_right s.length_sum (sq_nonneg _)
  have hrewrite : s.totalDeficit =
      (∑ i, s.ell i) / s.radius ^ 2 - ∑ i, s.sigma i := by
    simp only [totalDeficit, deficit, capacity, Finset.sum_sub_distrib, Finset.sum_div]
  rw [hrewrite]
  calc
    (∑ i, s.ell i) / s.radius ^ 2 - ∑ i, s.sigma i <
        s.k / s.radius ^ 2 - (1 - s.zeta) * s.k := by
      linarith [s.mass_sum]
    _ = (s.zeta * (13 - 48 * s.zeta + 36 * s.zeta ^ 2) / s.radius ^ 2) * s.k := by
      have hr : s.radius ≠ 0 := ne_of_gt s.radius_pos
      unfold radius at hr ⊢
      field_simp [hr]
      ring

/-- A denominator-explicit `O(zeta * k)` bound, valid throughout `0 ≤ zeta < 1/6`. -/
theorem totalDeficit_lt_thirteen (s : Input I) :
    s.totalDeficit < (13 * s.zeta / s.radius ^ 2) * s.k := by
  have hpoly : s.zeta * (13 - 48 * s.zeta + 36 * s.zeta ^ 2) ≤ 13 * s.zeta := by
    nlinarith [mul_nonneg (sq_nonneg s.zeta)
      (show (0 : ℝ) ≤ 4 - 3 * s.zeta by linarith [s.zeta_lt])]
  apply (s.totalDeficit_lt_exact).trans_le
  apply mul_le_mul_of_nonneg_right _ s.k_nonneg
  exact div_le_div_of_nonneg_right hpoly (sq_nonneg _)

/-- On `0 ≤ zeta ≤ 1/12`, the total deficit is less than `52 * zeta * k`. -/
theorem totalDeficit_lt_fiftyTwo (s : Input I) (hz : s.zeta ≤ 1 / 12) :
    s.totalDeficit < 52 * s.zeta * s.k := by
  have hr_lower : (1 / 2 : ℝ) ≤ s.radius := by
    unfold radius
    linarith
  have hr_sq : (1 / 4 : ℝ) ≤ s.radius ^ 2 := by
    nlinarith [s.radius_pos]
  have hscaled : (13 * s.zeta / s.radius ^ 2) * s.k ≤ 52 * s.zeta * s.k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos s.radius_pos)]
    nlinarith [mul_nonneg (mul_nonneg s.zeta_nonneg s.k_nonneg)
      (sub_nonneg.mpr hr_sq)]
  exact s.totalDeficit_lt_thirteen.trans_le hscaled

/-- The exact polynomial lower bound for `L_k`. -/
theorem totalLength_lower_exact (s : Input I) :
    (1 - 13 * s.zeta + 48 * s.zeta ^ 2 - 36 * s.zeta ^ 3) * s.k < s.totalLength := by
  classical
  have hs : (∑ i, s.sigma i) ≤ (∑ i, s.ell i) / s.radius ^ 2 := by
    calc
      (∑ i, s.sigma i) ≤ ∑ i, s.capacity i := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [capacity, radius] using s.sigma_le i
      _ = (∑ i, s.ell i) / s.radius ^ 2 := by
        simp only [capacity, Finset.sum_div]
  have hlt : (1 - s.zeta) * s.k < (∑ i, s.ell i) / s.radius ^ 2 :=
    s.mass_sum.trans_le hs
  have hmul := (lt_div_iff₀ (sq_pos_of_pos s.radius_pos)).mp hlt
  change (1 - 13 * s.zeta + 48 * s.zeta ^ 2 - 36 * s.zeta ^ 3) * s.k < ∑ i, s.ell i
  calc
    (1 - 13 * s.zeta + 48 * s.zeta ^ 2 - 36 * s.zeta ^ 3) * s.k =
        (1 - s.zeta) * s.k * s.radius ^ 2 := by
      unfold radius
      ring
    _ < ∑ i, s.ell i := hmul

/-- In particular, `L_k` is strictly larger than `(1 - 13 * zeta) * k`. -/
theorem totalLength_lower (s : Input I) : (1 - 13 * s.zeta) * s.k < s.totalLength := by
  apply (show (1 - 13 * s.zeta) * s.k ≤
    (1 - 13 * s.zeta + 48 * s.zeta ^ 2 - 36 * s.zeta ^ 3) * s.k from ?_).trans_lt
    s.totalLength_lower_exact
  apply mul_le_mul_of_nonneg_right _ s.k_nonneg
  nlinarith [mul_nonneg (sq_nonneg s.zeta)
    (show (0 : ℝ) ≤ 4 - 3 * s.zeta by linarith [s.zeta_lt])]

/-- The precise two-sided form of `L_k = (1 - O(zeta)) * k`. -/
theorem totalLength_deviation_le (s : Input I) :
    |s.totalLength - s.k| ≤ 13 * s.zeta * s.k := by
  rw [abs_le]
  constructor
  · have h := s.totalLength_lower
    nlinarith
  · have h := s.length_sum
    have hz := mul_nonneg s.zeta_nonneg s.k_nonneg
    change (∑ i, s.ell i) ≤ s.k at h
    unfold totalLength
    nlinarith

/-- Atypical pieces have deficit strictly larger than `sqrt(zeta)` times capacity. -/
lemma sqrt_capacity_lt_deficit (s : Input I) {i : I} (hi : i ∈ s.atypical) :
    Real.sqrt s.zeta * s.capacity i < s.deficit i := by
  classical
  change i ∈ Finset.univ.filter (fun i => ¬s.IsTypical i) at hi
  have hi' : ¬(1 - Real.sqrt s.zeta) * s.capacity i ≤ s.sigma i :=
    (Finset.mem_filter.mp hi).2
  have hlt := lt_of_not_ge hi'
  unfold deficit
  nlinarith

/-- The atypical deficit sum, with its normalizing factor, is at most the total deficit. -/
lemma sqrt_mul_atypicalLength_le (s : Input I) :
    (Real.sqrt s.zeta / s.radius ^ 2) * s.atypicalLength ≤ s.totalDeficit := by
  classical
  calc
    (Real.sqrt s.zeta / s.radius ^ 2) * s.atypicalLength =
        ∑ i ∈ s.atypical, Real.sqrt s.zeta * s.capacity i := by
      unfold atypicalLength capacity
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ s.atypical, s.deficit i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (s.sqrt_capacity_lt_deficit hi).le
    _ ≤ ∑ i, s.deficit i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg s.atypical.subset_univ
      intro i _ _
      exact s.deficit_nonneg i
    _ = s.totalDeficit := rfl

/-- The total atypical length is at most `13 * sqrt(zeta) * k`. -/
theorem atypicalLength_le (s : Input I) :
    s.atypicalLength ≤ 13 * Real.sqrt s.zeta * s.k := by
  classical
  by_cases hz : s.zeta = 0
  · have hlow := s.totalLength_lower
    have hlen := s.length_sum
    rw [hz] at hlow
    norm_num at hlow
    unfold totalLength at hlow
    linarith
  · have hzpos : 0 < s.zeta := lt_of_le_of_ne s.zeta_nonneg (Ne.symm hz)
    have hsqrt : 0 < Real.sqrt s.zeta := Real.sqrt_pos.2 hzpos
    have hsquare : Real.sqrt s.zeta ^ 2 = s.zeta := Real.sq_sqrt s.zeta_nonneg
    have hbound : s.totalDeficit <
        (Real.sqrt s.zeta / s.radius ^ 2) * (13 * Real.sqrt s.zeta * s.k) := by
      calc
        s.totalDeficit < (13 * s.zeta / s.radius ^ 2) * s.k := s.totalDeficit_lt_thirteen
        _ = (Real.sqrt s.zeta / s.radius ^ 2) * (13 * Real.sqrt s.zeta * s.k) := by
          conv_lhs => rw [← hsquare]
          ring
    have hfactor : 0 < Real.sqrt s.zeta / s.radius ^ 2 :=
      div_pos hsqrt (sq_pos_of_pos s.radius_pos)
    exact ((mul_lt_mul_iff_right₀ hfactor).mp (s.sqrt_mul_atypicalLength_le.trans_lt hbound)).le

end Input

end Burning.MassDeficit
