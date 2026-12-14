/-
The two V3 packing thresholds and the arithmetic estimates of §§7.1--7.2.
The geometric input is an abstract nondecreasing packing-count function.
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Burning.PackingThresholds

/-- The numerical and packing hypotheses used to define the two V3 thresholds. -/
structure Input where
  q : ℕ → ℕ
  k : ℕ
  d : ℕ
  q_mono : Monotone q
  hd : 1 ≤ d
  hkd : 10 ^ 12 * d ≤ k
  hqd : k - d ≤ q d

namespace Input

variable (s : Input)

/-- The first rounding scale `D₀ = 105d` in V3 §7.1. -/
def D0 : ℕ := 105 * s.d

lemma d_le_D0 : s.d ≤ s.D0 := by
  dsimp only [D0]
  nlinarith

lemma D0_le_k : s.D0 ≤ s.k := by
  dsimp only [D0]
  calc
    105 * s.d ≤ 10 ^ 12 * s.d := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ s.k := s.hkd

lemma one_hundred_five_le_D0 : 105 ≤ s.D0 := by
  dsimp only [D0]
  nlinarith [s.hd]

lemma one_le_k : 1 ≤ s.k := by
  have := s.hkd
  have := s.hd
  nlinarith

lemma large_k : 10 ^ 12 ≤ s.k := by
  nlinarith [s.hkd, s.hd]

lemma exists_M_witness : ∃ j, s.k - s.D0 ≤ s.q j :=
  ⟨s.d, (Nat.sub_le_sub_left s.d_le_D0 s.k).trans s.hqd⟩

/-- The exact least threshold at which the packing count reaches `k - D₀`. -/
noncomputable def M : ℕ := Nat.find s.exists_M_witness

lemma M_spec : s.k - s.D0 ≤ s.q s.M := Nat.find_spec s.exists_M_witness

lemma M_le_of_spec {j : ℕ} (hj : s.k - s.D0 ≤ s.q j) : s.M ≤ j :=
  Nat.find_min' s.exists_M_witness hj

lemma M_le_d : s.M ≤ s.d :=
  s.M_le_of_spec ((Nat.sub_le_sub_left s.d_le_D0 s.k).trans s.hqd)

lemma q_M_lt_of_pos (hM : 0 < s.M) : s.q (s.M - 1) < s.k - s.D0 := by
  have hnot := Nat.find_min s.exists_M_witness (Nat.sub_one_lt hM.ne')
  exact Nat.not_le.mp hnot

lemma exists_H_witness : ∃ j, max 1 s.M ≤ j ∧ s.k - j ≤ s.q (6000 * j) := by
  refine ⟨s.d, max_le s.hd s.M_le_d, s.hqd.trans (s.q_mono ?_)⟩
  nlinarith

/-- The exact least threshold above `max 1 M` at the scale `6000 j`. -/
noncomputable def H : ℕ := Nat.find s.exists_H_witness

lemma H_spec : max 1 s.M ≤ s.H ∧ s.k - s.H ≤ s.q (6000 * s.H) :=
  Nat.find_spec s.exists_H_witness

lemma H_le_of_spec {j : ℕ} (hj : max 1 s.M ≤ j) (hq : s.k - j ≤ s.q (6000 * j)) :
    s.H ≤ j :=
  Nat.find_min' s.exists_H_witness ⟨hj, hq⟩

lemma H_le_d : s.H ≤ s.d :=
  s.H_le_of_spec (max_le s.hd s.M_le_d)
    (s.hqd.trans (s.q_mono (by nlinarith : s.d ≤ 6000 * s.d)))

lemma one_le_H : 1 ≤ s.H := (le_max_left _ _).trans s.H_spec.1

lemma M_le_H : s.M ≤ s.H := (le_max_right _ _).trans s.H_spec.1

lemma H_le_k : s.H ≤ s.k := s.H_le_d.trans (by
  exact (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10 ^ 12)).trans s.hkd)

lemma H_mul_105_le_D0 : 105 * s.H ≤ s.D0 := by
  dsimp only [D0]
  exact Nat.mul_le_mul_left _ s.H_le_d

lemma q_H_lt_of_gt_max (hH : max 1 s.M < s.H) :
    s.q (6000 * (s.H - 1)) < s.k - (s.H - 1) := by
  have hnot := Nat.find_min s.exists_H_witness (Nat.sub_one_lt (by omega : s.H ≠ 0))
  have hlower : max 1 s.M ≤ s.H - 1 := by omega
  exact Nat.not_le.mp fun hq => hnot ⟨hlower, hq⟩

lemma d_le_k_real : (s.d : ℝ) ≤ (s.k : ℝ) / 10 ^ 12 := by
  have hkd : (10 ^ 12 : ℝ) * s.d ≤ s.k := by exact_mod_cast s.hkd
  linarith

lemma M_le_k_real : (s.M : ℝ) ≤ (s.k : ℝ) / 10 ^ 12 :=
  (by exact_mod_cast s.M_le_d : (s.M : ℝ) ≤ s.d).trans s.d_le_k_real

lemma H_le_k_real : (s.H : ℝ) ≤ (s.k : ℝ) / 10 ^ 12 :=
  (by exact_mod_cast s.H_le_d : (s.H : ℝ) ≤ s.d).trans s.d_le_k_real

lemma D0_le_k_real : (s.D0 : ℝ) ≤ 105 * ((s.k : ℝ) / 10 ^ 12) := by
  have hd := mul_le_mul_of_nonneg_left s.d_le_k_real (by norm_num : (0 : ℝ) ≤ 105)
  simpa only [D0, Nat.cast_mul, Nat.cast_ofNat] using hd

lemma q_M_spec_real : (s.k : ℝ) - s.D0 ≤ s.q s.M := by
  have h : ((s.k - s.D0 : ℕ) : ℝ) ≤ (s.q s.M : ℝ) := by exact_mod_cast s.M_spec
  simpa only [Nat.cast_sub s.D0_le_k] using h

lemma q_H_spec_real : (s.k : ℝ) - s.H ≤ s.q (6000 * s.H) := by
  have h : ((s.k - s.H : ℕ) : ℝ) ≤ (s.q (6000 * s.H) : ℝ) := by
    exact_mod_cast s.H_spec.2
  simpa only [Nat.cast_sub s.H_le_k] using h

/-- The radius before subtracting either threshold. -/
noncomputable def R : ℝ := (s.k : ℝ) - 1 / 2

/-- The remaining large radius `R_* = R - M`. -/
noncomputable def RStar : ℝ := s.R - s.M

/-- The smaller original separation radius `R' = R - 6000H`. -/
noncomputable def RPrime : ℝ := s.R - 6000 * s.H

lemma RStar_pos : 0 < s.RStar := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hm := s.M_le_k_real
  dsimp only [RStar, R]
  nlinarith

lemma half_k_le_RStar : (s.k : ℝ) / 2 ≤ s.RStar := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hm := s.M_le_k_real
  dsimp only [RStar, R]
  nlinarith

lemma RPrime_gt : (999 / 1000 : ℝ) * s.k < s.RPrime := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hH := s.H_le_k_real
  dsimp only [RPrime, R]
  nlinarith

lemma RPrime_pos : 0 < s.RPrime := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  exact (mul_pos (by norm_num) (by linarith : (0 : ℝ) < s.k)).trans s.RPrime_gt

/-- The exact radius comparison needed by the multi-occupancy append estimate. -/
lemma RStar_RPrime_close : 201 * s.RStar ≤ 202 * s.RPrime := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hH := s.H_le_k_real
  have hM : (0 : ℝ) ≤ s.M := by positivity
  dsimp only [RStar, RPrime, R]
  nlinarith

/-- `r = q₆₀₀₀H`, coerced to the real numbers. -/
noncomputable def r : ℝ := s.q (6000 * s.H)

/-- `A = k + M - r`; this real subtraction is allowed to be negative. -/
noncomputable def A : ℝ := (s.k : ℝ) + s.M - s.r

lemma A_le_two_H : s.A ≤ 2 * s.H := by
  have hr := s.q_H_spec_real
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  dsimp only [A, r]
  linarith

/-- The first deficit `Δ₀ = k² - q_M R_*`. -/
noncomputable def delta0 : ℝ := (s.k : ℝ) ^ 2 - (s.q s.M : ℝ) * s.RStar

lemma delta0_le_main : s.delta0 ≤ ((s.D0 : ℝ) + s.M + 1 / 2) * s.k := by
  have hq := mul_le_mul_of_nonneg_right s.q_M_spec_real s.RStar_pos.le
  have hD : (0 : ℝ) ≤ s.D0 := by positivity
  have hM : (0 : ℝ) ≤ s.M + 1 / 2 := by positivity
  have hDrop := mul_nonneg hD hM
  dsimp only [delta0, RStar, R] at hq ⊢
  nlinarith

/-- The V3 rounding inequality; unlike the released bound it holds at `d = M = 1`. -/
lemma M_add_half_le : (s.M : ℝ) + 1 / 2 ≤ (3 / 200 : ℝ) * s.D0 := by
  have hm : (s.M : ℝ) ≤ s.d := by exact_mod_cast s.M_le_d
  have hd : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd
  norm_num only [D0, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

lemma delta0_le_rounded : s.delta0 ≤ (203 / 200 : ℝ) * s.D0 * s.k := by
  have habsorb := mul_le_mul_of_nonneg_right s.M_add_half_le (Nat.cast_nonneg s.k)
  have hmain := s.delta0_le_main
  nlinarith

/-- The source slack `μHk`, with `μ = 4 × 10⁻⁶`. -/
noncomputable def slack : ℝ := (4 / 10 ^ 6 : ℝ) * s.H * s.k

/-- A real-valued append-count bound, as returned by `PackingBudget`, pays for the
source slack. No geometric fact about the appended segments is assumed here. -/
lemma enlarged_length_bound {ell : ℝ} {segments : ℕ}
    (hell : ell ≤ (s.k : ℝ) ^ 2 + (segments : ℝ) * (12000 * s.H))
    (hsegments : (segments : ℝ) < (31 / 10 : ℝ) * s.D0) :
    ell ≤ (s.k : ℝ) ^ 2 + s.slack := by
  have hseg := mul_le_mul_of_nonneg_right hsegments.le
    (by positivity : (0 : ℝ) ≤ 12000 * s.H)
  have hH : (0 : ℝ) ≤ s.H := by positivity
  have hscale := mul_le_mul_of_nonneg_right s.D0_le_k_real
    (by positivity : (0 : ℝ) ≤ 12000 * s.H)
  dsimp only [slack]
  nlinarith

/-- The second, enlarged-tree deficit `Δ = k² + μHk - rR_*`. -/
noncomputable def delta : ℝ := (s.k : ℝ) ^ 2 + s.slack - s.r * s.RStar

lemma delta_pos_of_length (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    0 < s.delta := by
  dsimp only [delta]
  linarith

/-- The source lower bound on `A`, using only the traversal/length comparison. -/
lemma neg_inv_pow_five_H_le_A
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    -(s.H : ℝ) / 10 ^ 5 ≤ s.A := by
  have hk : (10 ^ 12 : ℝ) ≤ s.k := by exact_mod_cast s.large_k
  have hkpos : (0 : ℝ) < s.k := by linarith
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hHpos : (0 : ℝ) < s.H := by linarith
  have hH0 : (0 : ℝ) ≤ s.H := hHpos.le
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hm0 : (0 : ℝ) ≤ s.M := by positivity
  have hMscale := s.M_le_k_real
  have hHscale := s.H_le_k_real
  by_contra hcontra
  have hA : s.A < -(s.H : ℝ) / 10 ^ 5 := lt_of_not_ge hcontra
  have hkr : (s.k : ℝ) + s.M < s.r := by
    have : (0 : ℝ) < s.H / 10 ^ 5 := by positivity
    dsimp only [A] at hA
    linarith
  change (s.k : ℝ) + s.M < (s.q (6000 * s.H) : ℝ) at hkr
  have hkrNat : s.k + s.M ≤ s.q (6000 * s.H) := by exact_mod_cast hkr.le
  let e : ℕ := s.q (6000 * s.H) - (s.k + s.M)
  have he : (s.r : ℝ) = (s.k : ℝ) + s.M + e := by
    dsimp only [r, e]
    rw [Nat.cast_sub hkrNat]
    simp only [Nat.cast_add]
    linarith
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by
      dsimp only [e]
      have hkrNatLt : s.k + s.M < s.q (6000 * s.H) := by exact_mod_cast hkr
      omega
    exact_mod_cast this
  have he0 : (0 : ℝ) ≤ e := by positivity
  have heH : (s.H : ℝ) / 10 ^ 5 < e := by
    dsimp only [A] at hA
    rw [he] at hA
    linarith
  rw [he] at hlength
  have hmain :
      (e : ℝ) * ((s.k : ℝ) - s.M - 1 / 2) <
        (s.k : ℝ) / 2 + (s.M : ℝ) ^ 2 + (s.M : ℝ) / 2 + s.slack := by
    dsimp only [RStar, R] at hlength
    nlinarith [hlength]
  have hMhalf : (s.M : ℝ) + 1 / 2 ≤ 2 * ((s.k : ℝ) / 10 ^ 12) := by
    nlinarith
  have hleft :
      (e : ℝ) * ((1 / 2 - 2 / 10 ^ 12) * s.k) ≤
        (e : ℝ) * ((s.k : ℝ) - s.M - 1 / 2) := by
    apply mul_le_mul_of_nonneg_left _ he0
    nlinarith
  have hMsquare : (s.M : ℝ) ^ 2 + (s.M : ℝ) / 2 ≤
      2 * ((s.k : ℝ) / 10 ^ 12) * s.H := by
    have hmul := mul_le_mul hm hMhalf
      (by positivity : (0 : ℝ) ≤ (s.M : ℝ) + 1 / 2) (by positivity : (0 : ℝ) ≤ (s.H : ℝ))
    nlinarith
  have hE :
      (e : ℝ) * ((1 / 2 - 2 / 10 ^ 12) * s.k) <
        ((4 / 10 ^ 6 : ℝ) + 2 / 10 ^ 12) * s.H * s.k := by
    dsimp only [slack] at hmain
    nlinarith
  have hE' : (e : ℝ) * (1 / 2 - 2 / 10 ^ 12) <
      ((4 / 10 ^ 6 : ℝ) + 2 / 10 ^ 12) * s.H := by
    apply (mul_lt_mul_iff_right₀ hkpos).mp
    convert hE using 1 <;> ring
  have hc : (0 : ℝ) < 1 / 2 - 2 / 10 ^ 12 := by norm_num
  have heHmul := mul_lt_mul_of_pos_right heH hc
  have hfinal : (s.H : ℝ) / 10 ^ 5 * (1 / 2 - 2 / 10 ^ 12) <
      ((4 / 10 ^ 6 : ℝ) + 2 / 10 ^ 12) * s.H := hE'.trans' heHmul
  have hfinal' : (1 / 10 ^ 5 : ℝ) * (1 / 2 - 2 / 10 ^ 12) <
      (4 / 10 ^ 6 : ℝ) + 2 / 10 ^ 12 := by
    apply (mul_lt_mul_iff_right₀ hHpos).mp
    convert hfinal using 1 <;> ring
  norm_num at hfinal'

lemma r_le_k_add_two_H
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    s.r ≤ (s.k : ℝ) + 2 * s.H := by
  have ha := s.neg_inv_pow_five_H_le_A hlength
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  dsimp only [A] at ha
  linarith

lemma delta_upper
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    s.delta ≤ (s.A + 1 / 2 + 5 * (s.H : ℝ) / 10 ^ 6) * s.k := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have ha := s.neg_inv_pow_five_H_le_A hlength
  have hMA : (s.M : ℝ) - s.A ≤ 2 * s.H := by
    linarith
  have hMhalf : (s.M : ℝ) + 1 / 2 ≤ 3 * s.H / 2 := by linarith
  have hprod₁ := mul_le_mul_of_nonneg_right hMA
    (by positivity : (0 : ℝ) ≤ (s.M : ℝ) + 1 / 2)
  have hprod₂ := mul_le_mul_of_nonneg_left hMhalf
    (by positivity : (0 : ℝ) ≤ 2 * s.H)
  have hsquare := mul_le_mul_of_nonneg_left s.H_le_k_real hH0
  dsimp only [delta, slack, A, r, RStar, R] at hMA hprod₁ hprod₂ ⊢
  nlinarith

end Input

end Burning.PackingThresholds
