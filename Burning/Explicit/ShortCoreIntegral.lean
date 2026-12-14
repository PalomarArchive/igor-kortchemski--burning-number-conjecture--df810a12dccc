/-
The scalar integral conclusion of Appendix B.3, independently of the tree
geometry which supplies the two pointwise lower bounds.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Burning.ShortCoreIntegral

open MeasureTheory Set

private theorem posPart_intervalIntegrable (M : ℝ → ℝ) (hM : Monotone M) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ max (1 - M s) 0) volume a b := by
  have hsub : IntervalIntegrable (fun s ↦ 1 - M s) volume a b :=
    intervalIntegrable_const.sub hM.intervalIntegrable
  exact ⟨hsub.1.pos_part, hsub.2.pos_part⟩

private theorem integral_posPart_le_const (M : ℝ → ℝ) (hM : Monotone M) {a b c : ℝ}
    (hab : a ≤ b) (hbound : ∀ s ∈ Ioo a b, max (1 - M s) 0 ≤ c) :
    (∫ s in a..b, max (1 - M s) 0) ≤ (b - a) * c := by
  calc
    (∫ s in a..b, max (1 - M s) 0) ≤ ∫ _s in a..b, c :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab
        (posPart_intervalIntegrable M hM a b) intervalIntegrable_const hbound
    _ = (b - a) * c := by simp

/-- The two scalar consequences of the selected deep set in V3, Appendix B.3.
The integral bounds use only values on open intervals; changing endpoints has
no effect. -/
theorem shortCore_bounds (M : ℝ → ℝ) {J τ m : ℝ}
    (hM : Monotone M) (hM_nonneg : ∀ s, 0 ≤ M s)
    (hM_le_one : ∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hτ : 0 ≤ τ)
    (hm : 1 + J - 3 * τ ≤ m)
    (hhalf : ∀ s, 8 * τ < s → m / 2 ≤ M s)
    (hfull : ∀ s, J < s → m ≤ M s) :
    J * (1 - J) / 2 ≤ 10 * τ ∧
      (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * τ := by
  have hwhole : (∫ s in (0 : ℝ)..1, M s) ≤ 1 := by
    calc
      (∫ s in (0 : ℝ)..1, M s) ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          hM.intervalIntegrable intervalIntegrable_const hM_le_one
      _ = 1 := by simp
  have hJ_bound : J * (1 - J) / 2 ≤ 10 * τ := by
    by_cases hlarge : 1 ≤ 8 * τ
    · nlinarith [mul_nonneg hJ0 (sub_nonneg.mpr hJ1)]
    have hr1 : 8 * τ ≤ 1 := le_of_not_ge hlarge
    by_cases hJsmall : J ≤ 8 * τ
    · nlinarith [mul_nonneg hJ0 (sub_nonneg.mpr hJ1)]
    have hrJ : 8 * τ ≤ J := le_of_not_ge hJsmall
    have hinitial : 0 ≤ ∫ s in (0 : ℝ)..(8 * τ), M s :=
      intervalIntegral.integral_nonneg_of_forall (by positivity) fun s ↦ hM_nonneg s
    have hmiddle : (J - 8 * τ) * (m / 2) ≤ ∫ s in (8 * τ)..J, M s := by
      calc
        (J - 8 * τ) * (m / 2) = ∫ _s in (8 * τ)..J, m / 2 := by simp; ring
        _ ≤ ∫ s in (8 * τ)..J, M s :=
          intervalIntegral.integral_mono_on_of_le_Ioo hrJ intervalIntegrable_const
            hM.intervalIntegrable fun s hs ↦ hhalf s hs.1
    have hlast : (1 - J) * m ≤ ∫ s in J..1, M s := by
      calc
        (1 - J) * m = ∫ _s in J..1, m := by simp
        _ ≤ ∫ s in J..1, M s :=
          intervalIntegral.integral_mono_on_of_le_Ioo hJ1 intervalIntegrable_const
            hM.intervalIntegrable fun s hs ↦ hfull s hs.1
    have hsplit_middle :
        (∫ s in (0 : ℝ)..(8 * τ), M s) + (∫ s in (8 * τ)..J, M s) =
          ∫ s in (0 : ℝ)..J, M s :=
      intervalIntegral.integral_add_adjacent_intervals
        hM.intervalIntegrable hM.intervalIntegrable
    have hsplit_last :
        (∫ s in (0 : ℝ)..J, M s) + (∫ s in J..1, M s) =
          ∫ s in (0 : ℝ)..1, M s :=
      intervalIntegral.integral_add_adjacent_intervals
        hM.intervalIntegrable hM.intervalIntegrable
    have hcoarse : (8 * τ - J) * (m / 2) + (1 - 8 * τ) * m ≤ 1 := by
      have hmid_coef := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (J - 8 * τ) / 2)
      have hlast_coef := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hJ1)
      nlinarith
    have hτfactor : 0 ≤ τ * (3 - 5 * J / 2 + 12 * τ) := by
      apply mul_nonneg hτ
      nlinarith
    nlinarith
  refine ⟨hJ_bound, ?_⟩
  have hone : ∀ s, max (1 - M s) 0 ≤ 1 := by
    intro s
    exact max_le (by linarith [hM_nonneg s]) zero_le_one
  by_cases hlarge : 1 ≤ 8 * τ
  · have hbound : (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ (1 - 0) * 1 :=
      integral_posPart_le_const M hM zero_le_one fun s _hs ↦ hone s
    norm_num at hbound
    linarith
  have hr1 : 8 * τ ≤ 1 := le_of_not_ge hlarge
  have hr0 : 0 ≤ 8 * τ := by positivity
  by_cases hJsmall : J ≤ 8 * τ
  · have hfirst : (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) ≤
        (8 * τ - 0) * 1 :=
      integral_posPart_le_const M hM hr0 fun s _hs ↦ hone s
    have hlast : (∫ s in (8 * τ)..1, max (1 - M s) 0) ≤
        (1 - 8 * τ) * (3 * τ) := by
      apply integral_posPart_le_const M hM hr1
      intro s hs
      have hsJ : J < s := hJsmall.trans_lt hs.1
      have hdefect : 1 - M s ≤ 3 * τ := by
        have := hfull s hsJ
        linarith
      exact max_le hdefect (by linarith)
    have hsplit :
        (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) +
            (∫ s in (8 * τ)..1, max (1 - M s) 0) =
          ∫ s in (0 : ℝ)..1, max (1 - M s) 0 :=
      intervalIntegral.integral_add_adjacent_intervals
        (posPart_intervalIntegrable M hM 0 (8 * τ))
        (posPart_intervalIntegrable M hM (8 * τ) 1)
    nlinarith [sq_nonneg τ]
  have hrJ : 8 * τ ≤ J := le_of_not_ge hJsmall
  have hfirst : (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) ≤
      (8 * τ - 0) * 1 :=
    integral_posPart_le_const M hM hr0 fun s _hs ↦ hone s
  have hmiddle : (∫ s in (8 * τ)..J, max (1 - M s) 0) ≤
      (J - 8 * τ) * ((1 - J + 3 * τ) / 2) := by
    apply integral_posPart_le_const M hM hrJ
    intro s hs
    have hdefect : 1 - M s ≤ (1 - J + 3 * τ) / 2 := by
      have := hhalf s hs.1
      linarith
    exact max_le hdefect (by linarith)
  have hlast : (∫ s in J..1, max (1 - M s) 0) ≤ (1 - J) * (3 * τ) := by
    apply integral_posPart_le_const M hM hJ1
    intro s hs
    have hdefect : 1 - M s ≤ 3 * τ := by
      have := hfull s hs.1
      linarith
    exact max_le hdefect (by linarith)
  have hsplit_middle :
      (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) +
          (∫ s in (8 * τ)..J, max (1 - M s) 0) =
        ∫ s in (0 : ℝ)..J, max (1 - M s) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (posPart_intervalIntegrable M hM 0 (8 * τ))
      (posPart_intervalIntegrable M hM (8 * τ) J)
  have hsplit_last :
      (∫ s in (0 : ℝ)..J, max (1 - M s) 0) +
          (∫ s in J..1, max (1 - M s) 0) =
        ∫ s in (0 : ℝ)..1, max (1 - M s) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (posPart_intervalIntegrable M hM 0 J)
      (posPart_intervalIntegrable M hM J 1)
  have hB0 : 0 ≤ (1 - J + 3 * τ) / 2 := by linarith
  have hrelax : 0 ≤ 8 * τ * ((1 - J + 3 * τ) / 2) + 3 * J * τ := by
    positivity
  have hJτ : J * τ ≤ τ := by nlinarith
  nlinarith

end Burning.ShortCoreIntegral
