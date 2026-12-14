/-
Numerical allocation in §7.5 and retained-triple slack in §7.6 of V3.
-/
module

public import Burning.Explicit.PackingPairReservation
public import Burning.Explicit.PackingTripleSupply
public import Burning.TripleRadii

@[expose] public section

namespace Burning.PackingCases

open LargeLabelGroups (Parameters largestRadius)
open PackingPairReservation (caseTwoB five_mul_caseTwoB_le)
open PackingThresholds (Input)

/-- Scalar data for a row of the allocation table. The first `spent` large
labels also fit the upper distance bound for the compact triples spent there. -/
structure Row (s : Input) (P beta : ℝ) (compact : Bool) (t spent : ℕ) where
  C : ℕ
  valid : (⟨P, beta, t, C⟩ : Parameters).Valid s.H
  spent_le_initial : spent ≤ s.M + t
  spent_le_stock : spent ≤ s.H
  spare_eq : (C : ℝ) = s.A + t + spent
  type_slack : if compact then
    0 < C ∧ TripleRadii.compactL beta P < TripleRadii.gamma C t + (C : ℝ) / 2
    else beta ≤ TripleRadii.gamma C t
  spent_fit : ∀ i : Fin spent,
    2 * s.RStar + TripleRadii.compactL beta P ≤ 2 * largestRadius s.R i.val

private noncomputable def surplus (s : Input) : ℤ := (s.k : ℤ) + s.M - s.q (6000 * s.H)

private theorem cast_surplus (s : Input) : (surplus s : ℝ) = s.A := by
  simp only [surplus, Input.A, Input.r, Int.cast_add, Int.cast_sub, Int.cast_natCast]

private theorem rank_eq (s : Input) : s.r = (s.k : ℝ) + s.M - s.A := by
  unfold Input.A
  ring

private theorem k_pos (s : Input) : (0 : ℝ) < s.k := by
  exact_mod_cast (show 0 < s.k from s.one_le_k)

private theorem one_le_H_real (s : Input) : (1 : ℝ) ≤ s.H := by
  exact_mod_cast s.one_le_H

private theorem exists_natural_spares (s : Input) (b : ℕ) (h : 0 ≤ s.A + b) :
    ∃ C : ℕ, (C : ℝ) = s.A + b := by
  let c : ℤ := surplus s + b
  have hc : (c : ℝ) = s.A + b := by simp only [c, Int.cast_add, Int.cast_natCast, cast_surplus]
  have hc₀ : 0 ≤ c := by exact_mod_cast (hc.symm ▸ h : (0 : ℝ) ≤ c)
  have hNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc₀
  exact ⟨c.toNat, (by exact_mod_cast hNat : (c.toNat : ℝ) = c).trans hc⟩

/-- The positive-`A` row has integral `A ≥ 1`. -/
theorem one_le_A_of_caseOne (s : Input) (hA : (7 / 10000 : ℝ) * s.H ≤ s.A) :
    1 ≤ s.A := by
  have hp : (0 : ℝ) < surplus s := by
    rw [cast_surplus]
    linarith only [hA, one_le_H_real s]
  have hpz : 0 < surplus s := by exact_mod_cast hp
  have h₁ : (1 : ℝ) ≤ surplus s := by exact_mod_cast (show 1 ≤ surplus s by omega)
  simpa only [cast_surplus] using h₁

/-- Case 1 requires strictly less than `0.0062 P k` excess length, with
`P = A` and `β = 2A + 1 - A/5000`. -/
theorem caseOne_length_bound (s : Input) {ell : ℝ}
    (hA : (7 / 10000 : ℝ) * s.H ≤ s.A)
    (hell : ell ≤ (s.k : ℝ)^2 + s.slack) :
    ell - s.r * (s.RStar + (2 * s.A + 1 - s.A / 5000) / 2) <
      (62 / 10000 : ℝ) * s.A * s.k := by
  have hA₁ := one_le_A_of_caseOne s hA
  have hA₀ : 0 ≤ s.A := by linarith only [hA₁]
  have hM₀ : (0 : ℝ) ≤ s.M := by positivity
  have hH₀ : (0 : ℝ) ≤ s.H := by positivity
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hk := k_pos s
  have hDiff₁ : -2 * (s.H : ℝ) ≤ (s.M : ℝ) - s.A := by
    linarith only [hM₀, s.A_le_two_H]
  have hDiff₂ : (s.M : ℝ) - s.A ≤ 2 * (s.H : ℝ) := by
    linarith only [hM, hH₀, hA₀]
  have hSq : ((s.M : ℝ) - s.A)^2 ≤ 4 * (s.H : ℝ)^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hDiff₂)
      (by linarith only [hDiff₁] : (0 : ℝ) ≤ 2 * s.H + (s.M - s.A))
    nlinarith only [hp]
  have hHsq := mul_le_mul_of_nonneg_left s.H_le_k_real hH₀
  have hRank : s.r ≤ (s.k : ℝ) + 2 * s.H := by
    linarith only [rank_eq s, hM, hH₀, hA₀]
  have hAr := mul_le_mul_of_nonneg_left hRank hA₀
  have hAH := mul_le_mul_of_nonneg_left s.H_le_k_real hA₀
  have hAk := mul_le_mul_of_nonneg_right hA hk.le
  have hp : 0 < s.A * (s.k : ℝ) := mul_pos (by linarith only [hA₁]) hk
  have hPoly :
      (s.k : ℝ)^2 - s.r * (s.RStar + (2 * s.A + 1 - s.A / 5000) / 2) =
        ((s.M : ℝ) - s.A)^2 + s.A * s.r / 10000 := by
    rw [rank_eq]
    unfold Input.RStar Input.R
    ring
  unfold Input.slack at hell
  nlinarith only [hell, hPoly, hSq, hHsq, hAr, hAH, hAk, hp]

/-- The close-pair and compact-triple alternatives in Case 1 both satisfy
the same numerical row. -/
theorem caseOne_row (s : Input) (compact : Bool)
    (hA : (7 / 10000 : ℝ) * s.H ≤ s.A) :
    Nonempty (Row s s.A (2 * s.A + 1 - s.A / 5000) compact 0 0) := by
  have hA₁ := one_le_A_of_caseOne s hA
  have hA₀ : 0 ≤ s.A := by linarith only [hA₁]
  obtain ⟨C, hC⟩ := exists_natural_spares s 0 (by simpa only [Nat.cast_zero, add_zero] using hA₀)
  simp only [Nat.cast_zero, add_zero] at hC
  have hCpos : 0 < C := by
    exact_mod_cast (show (0 : ℝ) < C by linarith only [hC, hA₁])
  have hH := one_le_H_real s
  have hA₂ := s.A_le_two_H
  refine ⟨⟨C, ?_, Nat.zero_le _, Nat.zero_le _, by simpa only [Nat.cast_zero, add_zero] using hC,
    ?_, fun i => i.elim0⟩⟩
  · simp only [Parameters.Valid, Nat.cast_zero]
    exact ⟨hA₁, hA₂, by linarith only [hA₁], by linarith only [hA₁],
      by linarith only [hC, hA₁], by linarith only [hC, hA₂],
      le_rfl, by linarith only [hH]⟩
  · cases compact
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, TripleRadii.gamma]
      linarith only [hA₀, hC]
    · simp only [ite_true, Nat.cast_zero, TripleRadii.compactL, TripleRadii.gamma]
      exact ⟨hCpos, by linarith only [hC, hA₁]⟩

private theorem caseTwoB_upper (s : Input) : 5 * (caseTwoB s : ℝ) ≤ s.H := by
  exact_mod_cast five_mul_caseTwoB_le s

private theorem caseTwoB_lower (s : Input) : (s.H : ℝ) < 5 * ((caseTwoB s : ℝ) + 1) := by
  exact_mod_cast (show s.H < 5 * (caseTwoB s + 1) by unfold caseTwoB; omega)

/-- The floor in Case 2 gives the source's two strict bounds on `P=A+b`. -/
theorem caseTwo_P_bounds (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    (198 / 1000 : ℝ) * s.H < s.A + caseTwoB s ∧
      s.A + caseTwoB s < (201 / 1000 : ℝ) * s.H := by
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hAlower := s.neg_inv_pow_five_H_le_A hlen
  constructor
  · linarith only [caseTwoB_lower s, hHR, hAlower]
  · linarith only [caseTwoB_upper s, hHR, hA]

/-- Case 2 has enlarged excess at most `0.001205 H k`. -/
theorem caseTwo_delta_upper (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    s.delta ≤ (1205 / 10^6 : ℝ) * s.H * s.k := by
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  apply (s.delta_upper hlen).trans
  apply mul_le_mul_of_nonneg_right _ (k_pos s).le
  linarith only [hA, hHR]

/-- With `β=0`, the Case 2 length margin suffices for triple selection. -/
theorem caseTwo_length_bound (s : Input) {ell : ℝ} (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack)
    (hell : ell ≤ (s.k : ℝ)^2 + s.slack) :
    ell - s.r * s.RStar < (62 / 10000 : ℝ) * (s.A + caseTwoB s) * s.k := by
  have hΔ := caseTwo_delta_upper s hH hA hlen
  have hP := (caseTwo_P_bounds s hH hA hlen).1
  have hHk : (0 : ℝ) < (s.H : ℝ) * s.k := mul_pos (by linarith only [one_le_H_real s]) (k_pos s)
  have hPk := mul_lt_mul_of_pos_right hP (k_pos s)
  unfold Input.delta at hΔ
  nlinarith only [hell, hΔ, hPk, hHk]

/-- The representative count from §7.3 is below `0.049H` in Case 2. -/
theorem caseTwo_excluded_upper (s : Input) {D : ℕ}
    (hH : 1000 < s.H) (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack)
    (hD : (D : ℝ) ≤ 1 + 14 * s.delta / s.k) :
    (D : ℝ) < (49 / 1000 : ℝ) * s.H := by
  have hd := caseTwo_delta_upper s hH hA hlen
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hquot : s.delta / s.k ≤ (1205 / 10^6 : ℝ) * s.H :=
    (div_le_iff₀ (k_pos s)).mpr hd
  rw [mul_div_assoc] at hD
  linarith only [hD, hquot, hHR]

/-- The general representative count leaves room for the first reservation
and the exclusions required by triple selection. -/
theorem excluded_le (s : Input) {D : ℕ}
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack)
    (hD : (D : ℝ) ≤ 1 + 14 * s.delta / s.k) :
    D ≤ 100 * s.H := by
  have hquot := (div_le_iff₀ (k_pos s)).mpr (s.delta_upper hlen)
  rw [mul_div_assoc] at hD
  have h : (D : ℝ) ≤ 100 * s.H := by
    linarith only [hD, hquot, s.A_le_two_H, one_le_H_real s]
  exact_mod_cast h

/-- At `β=0`, separation excludes pair groups. -/
theorem compact_of_beta_zero {I : Type*} {RStar P : ℝ} {dist : I → I → ℝ}
    (hSep : ∀ i j, i ≠ j → 2 * RStar < dist i j)
    {compact : Bool} (g : Fin 3 ↪ I)
    (hFit : PackingTripleSupply.TripleFits RStar dist P 0 compact g) :
    compact = true := by
  cases compact
  · change dist (g 0) (g 1) ≤ 2 * RStar + 0 ∧ _ at hFit
    have hne : g 0 ≠ g 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (g.injective h)
    exfalso
    linarith only [hFit.1, hSep (g 0) (g 1) hne]
  · rfl

private theorem caseTwo_row_data (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    ∃ C : ℕ, (C : ℝ) = s.A + caseTwoB s ∧ 1 ≤ (C : ℝ) ∧
      (C : ℝ) ≤ 2 * s.H ∧
      TripleRadii.compactL 0 (s.A + caseTwoB s) <
        TripleRadii.gamma C (caseTwoB s) + (C : ℝ) / 2 := by
  obtain ⟨hlo, hhi⟩ := caseTwo_P_bounds s hH hA hlen
  have hHR : (1000 : ℝ) < s.H := by exact_mod_cast hH
  have hAlower := s.neg_inv_pow_five_H_le_A hlen
  obtain ⟨C, hC⟩ := exists_natural_spares s (caseTwoB s) (by linarith only [hlo, hHR])
  refine ⟨C, hC, by linarith only [hC, hlo, hHR], by linarith only [hC, hhi, hHR], ?_⟩
  unfold TripleRadii.compactL TripleRadii.gamma
  linarith only [hC, hlo, hAlower, hHR]

/-- In Case 2 with `H<2M`, the first `b` labels fit the compact triples. -/
theorem caseTwo_first_radius_fit (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H) (hHM : s.H < 2 * s.M)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) (i : Fin (caseTwoB s)) :
    2 * s.RStar + TripleRadii.compactL 0 (s.A + caseTwoB s) ≤ 2 * largestRadius s.R i.val := by
  have hHMreal : (s.H : ℝ) < 2 * s.M := by exact_mod_cast hHM
  have hi : (i.val : ℝ) < caseTwoB s := by exact_mod_cast i.isLt
  have hP := (caseTwo_P_bounds s hH hA hlen).2
  unfold Input.RStar TripleRadii.compactL largestRadius
  linarith only [hHMreal, hi, hP, caseTwoB_upper s, one_le_H_real s]

/-- Case 2 with `H<2M`: reserve first-threshold pairs and spend `b` triples. -/
theorem caseTwo_first_row (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H) (hHM : s.H < 2 * s.M)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    Nonempty (Row s (s.A + caseTwoB s) 0 true 0 (caseTwoB s)) := by
  obtain ⟨C, hC, hC₁, hC₂, hSlack⟩ := caseTwo_row_data s hH hA hlen
  have hb := five_mul_caseTwoB_le s
  have hb₀ : (0 : ℝ) ≤ caseTwoB s := by positivity
  have hCpos : 0 < C := by exact_mod_cast (show (0 : ℝ) < C by linarith only [hC₁])
  refine ⟨⟨C, ?_, by omega, by omega, ?_, ⟨hCpos, ?_⟩,
    caseTwo_first_radius_fit s hH hA hHM hlen⟩⟩
  · simp only [Parameters.Valid, Nat.cast_zero]
    exact ⟨by linarith only [hC, hC₁], by linarith only [hC, hC₂], le_rfl,
      by linarith only [hC, hC₁], by linarith only [hC₁], hC₂, le_rfl,
      by linarith only [one_le_H_real s]⟩
  · simpa only [Nat.cast_zero, add_zero] using hC
  · unfold TripleRadii.gamma at hSlack ⊢
    rw [Nat.cast_zero]
    linarith only [hSlack, hb₀]

/-- Case 2 with `H≥2M`: use the second-threshold reservation for all large
labels and retain the compact stock without spending any of it. -/
theorem caseTwo_second_row (s : Input) (hH : 1000 < s.H)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    Nonempty (Row s (s.A + caseTwoB s) 0 true (caseTwoB s) 0) := by
  obtain ⟨C, hC, hC₁, hC₂, hSlack⟩ := caseTwo_row_data s hH hA hlen
  have hb₀ : (0 : ℝ) ≤ caseTwoB s := by positivity
  have hCpos : 0 < C := by exact_mod_cast (show (0 : ℝ) < C by linarith only [hC₁])
  refine ⟨⟨C, ?_, Nat.zero_le _, Nat.zero_le _, ?_, ⟨hCpos, hSlack⟩,
    fun i => i.elim0⟩⟩
  · unfold Parameters.Valid
    exact ⟨by linarith only [hC, hC₁], by linarith only [hC, hC₂], le_rfl,
      by linarith only [hC, hC₁], by linarith only [hC₁], hC₂, hb₀,
      by linarith only [caseTwoB_upper s, hb₀]⟩
  · simpa only [Nat.cast_zero, add_zero] using hC

/-- In the small-`H` row, the source's narrow interval forces `A=0`. -/
theorem caseThree_A_eq_zero (s : Input) (hH : s.H ≤ 1000)
    (hA : s.A < (7 / 10000 : ℝ) * s.H)
    (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) : s.A = 0 := by
  have hHR : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  have hl := s.neg_inv_pow_five_H_le_A hlen
  have hlo : (-1 : ℝ) < s.A := by linarith only [hl, hHR]
  have hhi : s.A < 1 := by linarith only [hA, hHR]
  rw [← cast_surplus] at hlo hhi ⊢
  have hzlo : (-1 : ℤ) < surplus s := by exact_mod_cast hlo
  have hzhi : surplus s < 1 := by exact_mod_cast hhi
  have hz : surplus s = 0 := by omega
  simp only [hz, Int.cast_zero]

/-- The small Case 3 selection length uses `P=β=1` and `A=0`. -/
theorem caseThree_length_bound (s : Input) {ell : ℝ} (hH : s.H ≤ 1000)
    (hA : s.A = 0) (hell : ell ≤ (s.k : ℝ)^2 + s.slack) :
    ell - s.r * (s.RStar + 1 / 2) < (62 / 10000 : ℝ) * s.k := by
  have hm₀ : (0 : ℝ) ≤ s.M := by positivity
  have hmH : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hMscale := mul_le_mul_of_nonneg_left s.M_le_k_real hm₀
  have hMprod := mul_le_mul_of_nonneg_right hmH (k_pos s).le
  have hHR : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  have hHprod := mul_le_mul_of_nonneg_right hHR (k_pos s).le
  rw [rank_eq, hA]
  unfold Input.RStar Input.R
  unfold Input.slack at hell
  nlinarith only [hell, hMscale, hMprod, hHprod, k_pos s]

/-- The enlarged defect in Case 3 is at most `0.505k`. -/
theorem caseThree_delta_upper (s : Input) (hH : s.H ≤ 1000)
    (hA : s.A = 0) (hlen : s.r * s.RStar < (s.k : ℝ)^2 + s.slack) :
    s.delta ≤ (505 / 1000 : ℝ) * s.k := by
  have hHR : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hH
  apply (s.delta_upper hlen).trans
  apply mul_le_mul_of_nonneg_right _ (k_pos s).le
  linarith only [hA, hHR]

/-- With positive `M`, spend one triple when the stock is compact. -/
theorem caseThree_positive_row (s : Input) (compact : Bool)
    (hA : s.A = 0) (hM : 0 < s.M) :
    Nonempty (Row s 1 1 compact 0 (if compact then 1 else 0)) := by
  have hH := one_le_H_real s
  cases compact
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨0, ?_, Nat.zero_le _, Nat.zero_le _, ?_, ?_, fun i => i.elim0⟩⟩
    · simp only [Parameters.Valid, Nat.cast_zero]
      exact ⟨le_rfl, by linarith only [hH], zero_le_one, by norm_num,
        le_rfl, by linarith only [hH], le_rfl, by linarith only [hH]⟩
    · simp [hA]
    · norm_num [TripleRadii.gamma]
  · simp only [ite_true]
    refine ⟨⟨1, ?_, by omega, s.one_le_H, ?_, ?_, ?_⟩⟩
    · simp only [Parameters.Valid, Nat.cast_zero, Nat.cast_one]
      exact ⟨le_rfl, by linarith only [hH], zero_le_one, by norm_num,
        zero_le_one, by linarith only [hH], le_rfl, by linarith only [hH]⟩
    · simp [hA]
    · norm_num [TripleRadii.gamma, TripleRadii.compactL]
    · intro i
      have hi : i.val = 0 := by have := i.isLt; omega
      have hm : (1 : ℝ) ≤ s.M := by exact_mod_cast hM
      rw [hi]
      unfold Input.RStar largestRadius TripleRadii.compactL
      norm_num only [Nat.cast_zero, sub_zero]
      linarith only [hm]

/-- For the zero-defect close-pair alternative, the one large label is
spent on the reserved pair and the stock may have either type. -/
theorem caseThree_zero_row (s : Input) (compact : Bool) (hA : s.A = 0) :
    Nonempty (Row s 1 1 compact 1 0) := by
  have hH := one_le_H_real s
  refine ⟨⟨1, ?_, Nat.zero_le _, Nat.zero_le _, by simp [hA], ?_, fun i => i.elim0⟩⟩
  · simp only [Parameters.Valid, Nat.cast_one]
    exact ⟨le_rfl, by linarith only [hH], zero_le_one, by norm_num,
      zero_le_one, by linarith only [hH], zero_le_one, hH⟩
  · cases compact <;> norm_num [TripleRadii.gamma, TripleRadii.compactL]

end Burning.PackingCases
