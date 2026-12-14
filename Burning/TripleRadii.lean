/-
Finite arithmetic for the retained triples in §7.6.

The arm radii and charges below are the expressions in the manuscript, not
bounds postulated separately.  The distance criterion reduces the geometric
intersection hypothesis to pairwise numerical inequalities.  The remainder
checks the compact-triple width schedule and the numerical slack in its three
allocation cases.
-/
module
public import Mathlib.Basic.Real.Basic

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning
namespace TripleRadii

/-- Charge of an arm with no small ball (`none`) or with a small ball of
width `w` (`some w`). -/
def armCharge (s b : ℝ) : Option ℝ → ℝ
  | none => b - s
  | some w => w - b - s

/-- The corresponding auxiliary radius in the enlarged tree. -/
def armRadius (R s b : ℝ) : Option ℝ → ℝ
  | none => R - s
  | some w => R - s + w - 2 * b

/-- The explicit family of three auxiliary radii. -/
def threeArmRadii (R s : ℝ) (b : Fin 3 → ℝ) (w : Fin 3 → Option ℝ) : Fin 3 → ℝ :=
  fun i => armRadius R s (b i) (w i)

@[simp] theorem armRadius_none (R s b : ℝ) :
    armRadius R s b none = R - s := rfl

@[simp] theorem armRadius_some (R s b w : ℝ) :
    armRadius R s b (some w) = R - s + w - 2 * b := rfl

/-- Both branches of the radius family are exactly `R + p - b`. -/
theorem armRadius_eq_charge (R s b : ℝ) (w : Option ℝ) :
    armRadius R s b w = R + armCharge s b w - b := by
  cases w <;> simp only [armRadius, armCharge] <;> ring

/-- Passing from `U` to `F` subtracts the two stem lengths.  Thus the pairwise
charge criterion gives the pairwise radius-sum criterion in the enlarged tree. -/
theorem dist_sub_stems_le_armRadius_add {R s dU bi bj : ℝ} {wi wj : Option ℝ}
    (h : dU ≤ 2 * R + armCharge s bi wi + armCharge s bj wj) :
    dU - bi - bj ≤ armRadius R s bi wi + armRadius R s bj wj := by
  rw [armRadius_eq_charge, armRadius_eq_charge]
  linarith

/-- The three-arm distance criterion, stated for the whole explicit family. -/
theorem threeArm_pair_distance {R s : ℝ} {b : Fin 3 → ℝ} {w : Fin 3 → Option ℝ}
    {dU : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j, i ≠ j → dU i j ≤ 2 * R + armCharge s (b i) (w i) +
      armCharge s (b j) (w j))
    {i j : Fin 3} (hij : i ≠ j) :
    dU i j - b i - b j ≤ threeArmRadii R s b w i + threeArmRadii R s b w j := by
  exact dist_sub_stems_le_armRadius_add (h i j hij)

/-- If one small-ball arm has charge no larger than the unsplit arm, width
`2s + L` gives slack `L` for their pair. -/
theorem compact_large_small_charge {s L b smallB w : ℝ}
    (horder : smallB ≤ b) (hw : 2 * s + L ≤ w) :
    L ≤ armCharge s smallB (some w) + armCharge s b none := by
  simp only [armCharge]
  linarith

/-- Two small-ball arms have strict slack `L` once their widths are at least
`2s + L` and their two stem lengths sum to less than `L`. -/
theorem compact_two_small_charges {s L b₀ b₁ w₀ w₁ : ℝ}
    (hs : 0 ≤ s) (hb : b₀ + b₁ < L)
    (hw₀ : 2 * s + L ≤ w₀) (hw₁ : 2 * s + L ≤ w₁) :
    L < armCharge s b₀ (some w₀) + armCharge s b₁ (some w₁) := by
  simp only [armCharge]
  linarith

/-- The three charge inequalities for compact triples, with small balls on the
two arms of smallest charge. -/
theorem compact_armCharge_bounds {s L b₀ b₁ b₂ w₀ w₁ : ℝ}
    (hs : 0 ≤ s) (h₀₂ : b₀ ≤ b₂) (h₁₂ : b₁ ≤ b₂) (h₀₁ : b₀ + b₁ < L)
    (hw₀ : 2 * s + L ≤ w₀) (hw₁ : 2 * s + L ≤ w₁) :
    L ≤ armCharge s b₀ (some w₀) + armCharge s b₂ none ∧
    L ≤ armCharge s b₁ (some w₁) + armCharge s b₂ none ∧
    L ≤ armCharge s b₀ (some w₀) + armCharge s b₁ (some w₁) := by
  exact ⟨compact_large_small_charge h₀₂ hw₀,
    compact_large_small_charge h₁₂ hw₁,
    (compact_two_small_charges hs h₀₁ hw₀ hw₁).le⟩

/-- The constant `γ = 2(C-t)+1` in the compact-triple calculation. -/
def gamma (C t : ℝ) : ℝ := 2 * (C - t) + 1

/-- `L = β + 0.4P`, with `0.4` represented exactly. -/
noncomputable def compactL (β P : ℝ) : ℝ := β + (2 / 5) * P

/-- Width of the ball labelled `C+i`. -/
def scheduledWidth (C : ℝ) (i : ℕ) : ℝ := 2 * (C + i) + 1

/-- For small-ball index `i`, the large radius has shift `t + ⌊i/2⌋`. -/
def tripleShift (t : ℝ) (i : ℕ) : ℝ := t + ((i / 2 : ℕ) : ℝ)

/-- Exact parity identity underlying `ω_i - 2s = γ + i + (i mod 2)`. -/
theorem scheduledWidth_sub_two_shift (C t : ℝ) (i : ℕ) :
    scheduledWidth C i - 2 * tripleShift t i =
      gamma C t + i + ((i % 2 : ℕ) : ℝ) := by
  have hi : 2 * (i / 2) + i % 2 = i := by omega
  have hiR : 2 * ((i / 2 : ℕ) : ℝ) + ((i % 2 : ℕ) : ℝ) = (i : ℝ) := by
    exact_mod_cast hi
  simp only [scheduledWidth, tripleShift, gamma]
  linarith

/-- In particular, the unaugmented width has slack at least `γ+i`. -/
theorem scheduledWidth_slack_lower (C t : ℝ) (i : ℕ) :
    gamma C t + i ≤ scheduledWidth C i - 2 * tripleShift t i := by
  rw [scheduledWidth_sub_two_shift]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Number of augmented small balls, `m = ⌈C/2⌉` for natural `C`. -/
def reserveCount (C : ℕ) : ℕ := (C + 1) / 2

/-- Width after assigning one reserve label to each of the first `m` balls. -/
noncomputable def augmentedWidth (C : ℕ) (i : ℕ) : ℝ :=
  scheduledWidth (C : ℝ) i + if i < reserveCount C then (C : ℝ) / 2 else 0

/-- Every scheduled effective width, augmented or not, has slack at least
`γ+C/2`.  For later indices this follows from `m = ⌈C/2⌉`. -/
theorem augmentedWidth_slack (C : ℕ) (t : ℝ) (i : ℕ) :
    gamma (C : ℝ) t + (C : ℝ) / 2 ≤
      augmentedWidth C i - 2 * tripleShift t i := by
  have hbase := scheduledWidth_slack_lower (C : ℝ) t i
  by_cases hi : i < reserveCount C
  · simp only [augmentedWidth, hi, ↓reduceIte]
    linarith
  · have hmi : reserveCount C ≤ i := Nat.le_of_not_gt hi
    have hCm : C ≤ 2 * reserveCount C := by
      simp only [reserveCount]
      omega
    have hCiNat : C ≤ 2 * i := hCm.trans (Nat.mul_le_mul_left 2 hmi)
    have hCi : (C : ℝ) ≤ 2 * (i : ℝ) := by
      exact_mod_cast hCiNat
    simp only [augmentedWidth, hi, ↓reduceIte, add_zero]
    linarith

/-- The numerical requirement for every ball in the compact schedule follows
from the single case-specific inequality `L < γ+C/2`. -/
theorem augmentedWidth_meets_requirement (C : ℕ) {t L : ℝ}
    (hL : L < gamma (C : ℝ) t + (C : ℝ) / 2) (i : ℕ) :
    2 * tripleShift t i + L ≤ augmentedWidth C i := by
  have h := augmentedWidth_slack C t i
  linarith

/-- The smallest reserve width is `2⌊C/2⌋+1`. -/
def smallestReserveWidth (C : ℕ) : ℝ := 2 * ((C / 2 : ℕ) : ℝ) + 1

/-- The smallest reserve label supplies width at least `C`. -/
theorem le_smallestReserveWidth (C : ℕ) : (C : ℝ) ≤ smallestReserveWidth C := by
  have h : C ≤ 2 * (C / 2) + 1 := by omega
  change (C : ℝ) ≤ 2 * ((C / 2 : ℕ) : ℝ) + 1
  exact_mod_cast h

/-- Case 1 has the exact slack `L - γ = 0.39C`. -/
theorem caseOne_L_sub_gamma (A : ℝ) :
    compactL (2 * A + 1 - A / 100) A - gamma A 0 = (39 / 100) * A := by
  unfold compactL gamma
  ring

/-- Positive Case 1 allocations have strictly more than the required slack. -/
theorem caseOne_compact_slack {A : ℝ} (hA : 0 < A) :
    compactL (2 * A + 1 - A / 100) A < gamma A 0 + A / 2 := by
  have h := caseOne_L_sub_gamma A
  linarith

/-- Case 2 slack from `C-t ≥ -10⁻⁶H` and `C > 0.12H`. -/
theorem caseTwo_compact_slack {H C t : ℝ}
    (hH : 0 ≤ H) (hC : (12 / 100) * H < C)
    (hCt : -(1 / 1000000) * H ≤ C - t) :
    compactL 0 C < gamma C t + C / 2 := by
  unfold compactL gamma
  nlinarith

/-- Case 3: `L = 1.4`, `C = 1`, and `t ≤ 1` give strict slack. -/
theorem caseThree_compact_slack {t : ℝ} (ht : t ≤ 1) :
    compactL 1 1 < gamma 1 t + (1 : ℝ) / 2 := by
  unfold compactL gamma
  norm_num
  linarith

/-- The shift used in the two-ball splitting calculation. -/
noncomputable def splitShift (B z : ℝ) : ℝ := max 0 (B - z / 2)

/-- Given the exact split identities `3A+B=l` and `A+B≤l/2`, the manuscript's
choice `t=max(0,B-z/2)` makes the two radii at most `w/2` and `z/2`. -/
theorem splitShift_radius_bounds {l w z A B : ℝ}
    (hz : 0 < z) (hw : 2 * z ≤ w) (hB : 0 ≤ B)
    (heq : 3 * A + B = l) (hhalf : A + B ≤ l / 2) (hlw : l ≤ w + z) :
    0 ≤ splitShift B z ∧ splitShift B z ≤ B ∧
      A + splitShift B z ≤ w / 2 ∧ B - splitShift B z ≤ z / 2 := by
  by_cases h : B - z / 2 ≤ 0
  · rw [splitShift, max_eq_left h]
    refine ⟨le_rfl, hB, ?_, ?_⟩ <;> nlinarith
  · have h' : 0 ≤ B - z / 2 := le_of_not_ge h
    rw [splitShift, max_eq_right h']
    refine ⟨h', by linarith, by nlinarith, by ring_nf; exact le_rfl⟩

/-- The original scheduled width satisfies the input constraint for a reserve
ball of width `z=C/2` (indeed, `ω_i ≥ 2C+1`). -/
theorem scheduledWidth_reserve_compatible (C : ℕ) (i : ℕ) :
    2 * ((C : ℝ) / 2) ≤ scheduledWidth (C : ℝ) i := by
  simp only [scheduledWidth]
  have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

end TripleRadii
end Burning
