/-
The two packing thresholds and the arithmetic length estimates of §§7.1--7.2.
The geometric input is an abstract nondecreasing packing-count function.
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Burning.SeparationThresholds

/-- The numerical and packing hypotheses used to define the two thresholds. -/
structure Input where
  q : ℕ → ℕ
  k : ℕ
  d : ℕ
  q_mono : Monotone q
  hd : 1 ≤ d
  hkd : 10 ^ 30 * d ≤ k
  hqd : k - d ≤ q d

namespace Input

variable (s : Input)

/-- The rounding scale `D₀` in §7.1. -/
def D0 : ℕ := s.k / 10 ^ 16

lemma d_le_D0 : s.d ≤ s.D0 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10 ^ 16)).2
  nlinarith [s.hkd]

lemma D0_le_k : s.D0 ≤ s.k := Nat.div_le_self _ _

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

lemma H_le_k : s.H ≤ s.k := s.H_le_d.trans (by nlinarith [s.hkd])

lemma q_H_lt_of_gt_max (hH : max 1 s.M < s.H) :
    s.q (6000 * (s.H - 1)) < s.k - (s.H - 1) := by
  have hnot := Nat.find_min s.exists_H_witness (Nat.sub_one_lt (by omega : s.H ≠ 0))
  have hlower : max 1 s.M ≤ s.H - 1 := by omega
  exact Nat.not_le.mp fun hq => hnot ⟨hlower, hq⟩

lemma D0_large : 10 ^ 14 * s.d ≤ s.D0 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10 ^ 16)).2
  nlinarith [s.hkd]

lemma D0_absorbs_M : 100 * s.M + 50 ≤ s.D0 := by
  have hlarge := s.D0_large
  have hm := s.M_le_d
  have hd := s.hd
  omega

lemma d_le_k_real : (s.d : ℝ) ≤ (s.k : ℝ) / 10 ^ 30 := by
  have hkd : (10 ^ 30 : ℝ) * s.d ≤ s.k := by exact_mod_cast s.hkd
  linarith

lemma M_le_k_real : (s.M : ℝ) ≤ (s.k : ℝ) / 10 ^ 30 :=
  (by exact_mod_cast s.M_le_d : (s.M : ℝ) ≤ s.d).trans s.d_le_k_real

lemma H_le_k_real : (s.H : ℝ) ≤ (s.k : ℝ) / 10 ^ 30 :=
  (by exact_mod_cast s.H_le_d : (s.H : ℝ) ≤ s.d).trans s.d_le_k_real

lemma D0_le_k_real : (s.D0 : ℝ) ≤ (s.k : ℝ) / 10 ^ 16 := by
  have h : (s.D0 : ℝ) * 10 ^ 16 ≤ s.k := by
    exact_mod_cast (Nat.div_mul_le_self s.k (10 ^ 16))
  linarith

lemma q_M_spec_real : (s.k : ℝ) - s.D0 ≤ s.q s.M := by
  have h : ((s.k - s.D0 : ℕ) : ℝ) ≤ (s.q s.M : ℝ) := by exact_mod_cast s.M_spec
  simpa only [Nat.cast_sub s.D0_le_k] using h

lemma q_H_spec_real : (s.k : ℝ) - s.H ≤ s.q (6000 * s.H) := by
  have h : ((s.k - s.H : ℕ) : ℝ) ≤ (s.q (6000 * s.H) : ℝ) := by
    exact_mod_cast s.H_spec.2
  simpa only [Nat.cast_sub s.H_le_k] using h

/-- The remaining large radius `R_*`. -/
noncomputable def RStar : ℝ := (s.k : ℝ) - 1 / 2 - s.M

lemma RStar_pos : 0 < s.RStar := by
  have hk : (10 ^ 30 : ℝ) * s.d ≤ s.k := by exact_mod_cast s.hkd
  have hd : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd
  have hm : (s.M : ℝ) ≤ s.d := by exact_mod_cast s.M_le_d
  dsimp only [RStar]
  nlinarith

lemma half_k_le_RStar : (s.k : ℝ) / 2 ≤ s.RStar := by
  have hk : (10 ^ 30 : ℝ) * s.d ≤ s.k := by exact_mod_cast s.hkd
  have hd : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd
  have hm : (s.M : ℝ) ≤ s.d := by exact_mod_cast s.M_le_d
  dsimp only [RStar]
  nlinarith

/-- `r = q₆₀₀₀H`, coerced to the real numbers. -/
noncomputable def r : ℝ := s.q (6000 * s.H)

/-- `A = k + M - r`; this is a real subtraction and may be negative. -/
noncomputable def A : ℝ := (s.k : ℝ) + s.M - s.r

lemma A_le_two_H : s.A ≤ 2 * s.H := by
  have hr := s.q_H_spec_real
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  dsimp only [A, r]
  linarith

/-- The exact first defect `k² - |W₀| R_*` when `|W₀| = q_M`. -/
noncomputable def delta0 : ℝ := (s.k : ℝ) ^ 2 - (s.q s.M : ℝ) * s.RStar

lemma delta0_le_main : s.delta0 ≤ ((s.D0 : ℝ) + s.M + 1 / 2) * s.k := by
  have hq := mul_le_mul_of_nonneg_right s.q_M_spec_real s.RStar_pos.le
  have hD : (0 : ℝ) ≤ s.D0 := by positivity
  have hM : (0 : ℝ) ≤ s.M + 1 / 2 := by positivity
  have hDrop := mul_nonneg hD hM
  dsimp only [delta0, RStar] at hq ⊢
  nlinarith

lemma delta0_le_rounded : s.delta0 ≤ (101 / 100 : ℝ) * s.D0 * s.k := by
  have habsorb : (100 : ℝ) * s.M + 50 ≤ s.D0 := by exact_mod_cast s.D0_absorbs_M
  have hscaled := mul_le_mul_of_nonneg_right habsorb (Nat.cast_nonneg s.k)
  have hmain := s.delta0_le_main
  nlinarith

/-- The extra length supplied by the appended segments in §7.2. -/
noncomputable def slack : ℝ := (24 / 10 ^ 12 : ℝ) * s.H * s.k

/-- Bounding the number and lengths of the appended segments gives the input length
bound used below. No geometric fact about the segments is assumed in this lemma. -/
lemma enlarged_length_bound {ell : ℝ} {segments : ℕ}
    (hell : ell ≤ (s.k : ℝ) ^ 2 + (segments : ℝ) * (12000 * s.H))
    (hsegments : segments < 20 * s.D0) :
    ell ≤ (s.k : ℝ) ^ 2 + s.slack := by
  have hsNat : segments ≤ 20 * s.D0 := hsegments.le
  have hs : (segments : ℝ) ≤ 20 * s.D0 := by exact_mod_cast hsNat
  have hH : (0 : ℝ) ≤ s.H := by positivity
  have hseg := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 12000 * s.H)
  have hD := mul_le_mul_of_nonneg_right s.D0_le_k_real
    (by positivity : (0 : ℝ) ≤ 240000 * s.H)
  dsimp only [slack]
  nlinarith

/-- The exact second defect from the enlarged-tree length bound. -/
noncomputable def delta : ℝ := (s.k : ℝ) ^ 2 + s.slack - s.r * s.RStar

lemma delta_pos_of_length (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    0 < s.delta := by
  dsimp only [delta]
  linarith

/-- The lower bound on `A` follows from the traversal inequality and the enlarged-tree
length bound. Their composition is kept as this explicit input hypothesis. -/
lemma neg_inv_pow_six_H_le_A
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    -(s.H : ℝ) / 10 ^ 6 ≤ s.A := by
  have hkNat : 1 ≤ s.k := by nlinarith [s.hkd, s.hd]
  have hk : (1 : ℝ) ≤ s.k := by exact_mod_cast hkNat
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hm0 : (0 : ℝ) ≤ s.M := by positivity
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hscale := s.H_le_k_real
  by_contra hcontra
  have hA : s.A < -(s.H : ℝ) / 10 ^ 6 := lt_of_not_ge hcontra
  have hkr : (s.k : ℝ) + s.M < s.r := by
    have : (0 : ℝ) < s.H / 10 ^ 6 := by positivity
    dsimp only [A] at hA
    linarith
  change (s.k : ℝ) + s.M < (s.q (6000 * s.H) : ℝ) at hkr
  have hkrNat : s.k + s.M ≤ s.q (6000 * s.H) := by exact_mod_cast hkr.le
  have hkrNatLt : s.k + s.M < s.q (6000 * s.H) := by exact_mod_cast hkr
  let e : ℕ := s.q (6000 * s.H) - (s.k + s.M)
  have he : (s.r : ℝ) = (s.k : ℝ) + s.M + e := by
    dsimp only [r, e]
    rw [Nat.cast_sub hkrNat]
    simp only [Nat.cast_add]
    linarith
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by dsimp only [e]; omega
    exact_mod_cast this
  have he0 : (0 : ℝ) ≤ e := by positivity
  have heH : (s.H : ℝ) / 10 ^ 6 < e := by
    dsimp only [A] at hA
    rw [he] at hA
    linarith
  rw [he] at hlength
  have hmain :
      (e : ℝ) * ((s.k : ℝ) - s.M - 1 / 2) <
        (s.k : ℝ) / 2 + (s.M : ℝ) ^ 2 + (s.M : ℝ) / 2 + s.slack := by
    dsimp only [RStar] at hlength
    nlinarith [hlength]
  have hkE : (s.k : ℝ) / 2 ≤ (e : ℝ) * s.k / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right he1 (by positivity : (0 : ℝ) ≤ (s.k : ℝ) / 2)]
  have hreduced :
      (e : ℝ) * ((s.k : ℝ) / 2 - s.M - 1 / 2) <
        (s.M : ℝ) ^ 2 + (s.M : ℝ) / 2 + s.slack := by
    nlinarith [hmain]
  have hthird : (s.M : ℝ) + 1 / 2 ≤ (s.k : ℝ) / 6 := by
    have hmscale := s.M_le_k_real
    nlinarith
  have hleft : (e : ℝ) * s.k / 3 ≤
      (e : ℝ) * ((s.k : ℝ) / 2 - s.M - 1 / 2) := by
    nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤ (s.k : ℝ) / 2 - s.M - 1 / 2 - s.k / 3)]
  have hmsquare : (s.M : ℝ) ^ 2 ≤ s.H * (s.k / 10 ^ 30) := by
    nlinarith [mul_le_mul hm s.M_le_k_real hm0 hH0]
  have hmlinear : (s.M : ℝ) / 2 ≤ s.H * (s.k / 10 ^ 30) / 2 := by
    have hmscale := s.M_le_k_real
    nlinarith [mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (s.k : ℝ) / 10 ^ 30 / 2)]
  have hslack : s.slack = (24 / 10 ^ 12 : ℝ) * s.H * s.k := rfl
  have heScale : (s.H : ℝ) * s.k / (3 * 10 ^ 6) < (e : ℝ) * s.k / 3 := by
    have hmul := mul_lt_mul_of_pos_right heH (by linarith : (0 : ℝ) < s.k)
    nlinarith
  nlinarith

lemma delta_upper
    (hlength : s.r * s.RStar < (s.k : ℝ) ^ 2 + s.slack) :
    s.delta ≤ (s.A + 1 / 2 + (s.H : ℝ) / 10 ^ 10) * s.k := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hH0 : (0 : ℝ) ≤ s.H := by positivity
  have hm : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have hr := s.q_H_spec_real
  have ha := s.neg_inv_pow_six_H_le_A hlength
  have hMA : (s.M : ℝ) - s.A ≤ 2 * s.H := by
    linarith
  have hMhalf : (s.M : ℝ) + 1 / 2 ≤ 3 * s.H / 2 := by linarith
  have hprod₁ := mul_le_mul_of_nonneg_right hMA
    (by positivity : (0 : ℝ) ≤ (s.M : ℝ) + 1 / 2)
  have hprod₂ := mul_le_mul_of_nonneg_left hMhalf
    (by positivity : (0 : ℝ) ≤ 2 * s.H)
  have hsquare := mul_le_mul_of_nonneg_left s.H_le_k_real hH0
  dsimp only [delta, slack, A, r, RStar] at hMA hprod₁ hprod₂ ⊢
  nlinarith

end Input

end Burning.SeparationThresholds
