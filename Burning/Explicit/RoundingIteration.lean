/-
The abstract accounting for the length-halving phase of simultaneous rounding.

The input distributions range over prospective children.  Their old balls are
therefore already allocated to at most one child; central balls and choices
fixed at earlier stages are carried separately in `setAside`.
-/
module

public import Burning.Explicit.RoundingLengthSplit
public import Burning.Explicit.TailCountReduction

@[expose] public section

namespace Burning.RoundingIteration

open scoped BigOperators

open CoverNormalization TailCountReduction

private lemma gridTail_nonneg {X : Type*} {b : ℕ} (z : ℝ)
    (balls : List (CoverBall X)) (i : Fin b) : 0 ≤ gridTail z balls i := by
  exact Nat.cast_nonneg _

private lemma countP_antitone (radii : List ℝ) {q q' : ℝ} (hqq : q ≤ q') :
    radii.countP (fun s => decide (q' ≤ s)) ≤ radii.countP (fun s => decide (q ≤ s)) := by
  induction radii with
  | nil => simp
  | cons a radii ih =>
      simp only [List.countP_cons]
      by_cases h' : q' ≤ a
      · have h : q ≤ a := hqq.trans h'
        simp [h, h']
        omega
      · by_cases h : q ≤ a
        · simp [h, h']
          omega
        · simpa [h, h'] using ih

private lemma radiusTail_antitone_of_le {X : Type*} (balls : List (CoverBall X))
    {q q' : ℝ} (hqq : q ≤ q') : radiusTail q' balls ≤ radiusTail q balls :=
  countP_antitone (balls.map CoverBall.radius) hqq

private lemma gridRadius_le_gridRadius_iff {b : ℕ} {z : ℝ} (hz : 0 < z)
    (i j : Fin b) : gridRadius z i ≤ gridRadius z j ↔ i ≤ j := by
  simp only [gridRadius, Fin.le_iff_val_le_val]
  constructor <;> intro h
  · have hc : (i.val + 1 : ℝ) ≤ (j.val + 1 : ℝ) :=
      (mul_le_mul_iff_left₀ hz).mp (by
        simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h)
    have hn : i.val + 1 ≤ j.val + 1 := by exact_mod_cast hc
    omega
  · have hc : (i.val + 1 : ℕ) ≤ j.val + 1 := Nat.add_le_add_right h 1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hz.le

private lemma gridTail_antitone {X : Type*} {b : ℕ} {z : ℝ} (hz : 0 < z)
    (balls : List (CoverBall X)) : Antitone (gridTail (b := b) z balls) := by
  intro i j hij
  change (radiusTail (gridRadius z j) balls : ℝ) ≤ radiusTail (gridRadius z i) balls
  exact_mod_cast radiusTail_antitone_of_le balls ((gridRadius_le_gridRadius_iff hz i j).2 hij)

/-- Compress the marginal distributions on an arbitrary finite family of
prospective children.  The hypothesis `hpreSplit` is the normalized mass
bound summed over their at most `Q` parents.  At most `Q` children remain
mixed.  The `setAside` term is unchanged, while every frozen-plus-active child
tail exceeds its parent bound by at most `2 * (L + r) / (z * Q)`. -/
theorem exists_length_halving_compression_with_frozen {I X : Type*} [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] {b Q : ℕ} (hQ : 0 < Q)
    {z L r : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hpreSplit : z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) ≤
      (Q : ℝ) * (L + r))
    (parentTail setAside : Fin b → ℝ)
    (htail : ∀ q, (∑ i, ∑ j, w i j * gridTail z (covers i j) q) ≤ parentTail q) :
    ∃ (v : (i : I) → C i → ℝ) (mixed : Finset I) (choice : (i : I) → C i)
      (fixed : Fin b → ℝ),
      (∀ i j, 0 ≤ v i j) ∧
      (∀ i, ∑ j, v i j = 1) ∧
      mixed.card ≤ Q ∧
      (∀ i, i ∉ mixed → v i (choice i) = 1) ∧
      (∀ i, i ∉ mixed → ∀ j, j ≠ choice i → v i j = 0) ∧
      (∀ tail : (i : I) → C i → ℝ,
        (∑ i, ∑ j, v i j * tail i j) =
          (∑ i ∈ mixedᶜ, tail i (choice i)) +
            ∑ i ∈ mixed, ∑ j, v i j * tail i j) ∧
      (∀ q, fixed q = ∑ i ∈ mixedᶜ, gridTail z (covers i (choice i)) q) ∧
      ∀ q : Fin b, setAside q + (fixed q +
        ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q) ≤
          setAside q + (parentTail q + 2 * (L + r) / (z * Q)) := by
  classical
  let a : (i : I) → C i → Fin b → ℝ := fun i j k => gridTail z (covers i j) k
  let ε : ℝ := 2 * (L + r) / (z * Q)
  have hQreal : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) hLr) (mul_pos hz hQreal)
  have hgridSum : z * (∑ k, ∑ i, ∑ j, w i j * a i j k) ≤
      (Q : ℝ) * (L + r) := by
    simpa only [a] using hpreSplit
  have hsumUpper : (∑ k, ∑ i, ∑ j, w i j * a i j k) ≤
      ((Q : ℝ) * (L + r)) / z := by
    apply (le_div_iff₀ hz).2
    simpa only [mul_comm] using hgridSum
  have heq : ε * (Q : ℝ) * ((Q : ℝ) + 1) / 2 =
      ((L + r) * ((Q : ℝ) + 1)) / z := by
    dsimp only [ε]
    field_simp
  have hstrict : ((Q : ℝ) * (L + r)) / z <
      ε * (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
    rw [heq]
    apply (div_lt_div_iff_of_pos_right hz).2
    nlinarith
  have hsum : (∑ k, ∑ i, ∑ j, w i j * a i j k) <
      ε * (Q : ℝ) * ((Q : ℝ) + 1) / 2 := hsumUpper.trans_lt hstrict
  obtain ⟨v, mixed, choice, hv, hvunit, hmixed, hpureUnit, hpure, haccount, hbound⟩ :=
    TailCoordinates.exists_mixture_compression_with_retained_coordinates a w hw hunit
      (fun i j k => gridTail_nonneg z (covers i j) k)
      (fun i j => gridTail_antitone hz (covers i j)) hε hsum
  let fixed : Fin b → ℝ := fun q =>
    ∑ i ∈ mixedᶜ, gridTail z (covers i (choice i)) q
  refine ⟨v, mixed, choice, fixed, hv, hvunit, hmixed, hpureUnit, hpure, haccount, (fun _ => rfl),
    fun q => ?_⟩
  have hsum : (∑ i ∈ mixed, ∑ j, v i j * gridTail z (covers i j) q) =
      ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q := by
    rw [← mixed.sum_attach]
    rfl
  have hacc := haccount (fun i j => gridTail z (covers i j) q)
  calc
    setAside q + (fixed q + ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q) =
        setAside q + ∑ i, ∑ j, v i j * gridTail z (covers i j) q := by
      rw [hacc, hsum]
    _ ≤ setAside q + ((∑ i, ∑ j, w i j * gridTail z (covers i j) q) + ε) :=
      add_le_add le_rfl (by simpa only [a] using hbound q)
    _ ≤ setAside q + (parentTail q + ε) :=
      add_le_add le_rfl (add_le_add (htail q) le_rfl)
    _ = setAside q + (parentTail q + 2 * (L + r) / (z * Q)) := rfl

/-- Compress the marginal distributions on an arbitrary finite family of
prospective children.  The hypothesis `hpreSplit` is the normalized mass
bound summed over their at most `Q` parents.  At most `Q` children remain
mixed.  The `setAside` term is unchanged, while every frozen-plus-active child
tail exceeds its parent bound by at most `2 * (L + r) / (z * Q)`. -/
theorem exists_length_halving_compression {I X : Type*} [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] {b Q : ℕ} (hQ : 0 < Q)
    {z L r : ℝ} (hz : 0 < z) (hLr : 0 < L + r)
    (covers : (i : I) → C i → List (CoverBall X))
    (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (hpreSplit : z * (∑ k : Fin b, ∑ i, ∑ j, w i j * gridTail z (covers i j) k) ≤
      (Q : ℝ) * (L + r))
    (parentTail setAside : Fin b → ℝ)
    (htail : ∀ q, (∑ i, ∑ j, w i j * gridTail z (covers i j) q) ≤ parentTail q) :
    ∃ (v : (i : I) → C i → ℝ) (mixed : Finset I) (choice : (i : I) → C i)
      (fixed : Fin b → ℝ),
      (∀ i j, 0 ≤ v i j) ∧
      (∀ i, ∑ j, v i j = 1) ∧
      mixed.card ≤ Q ∧
      (∀ i, i ∉ mixed → v i (choice i) = 1) ∧
      (∀ i, i ∉ mixed → ∀ j, j ≠ choice i → v i j = 0) ∧
      (∀ tail : (i : I) → C i → ℝ,
        (∑ i, ∑ j, v i j * tail i j) =
          (∑ i ∈ mixedᶜ, tail i (choice i)) +
            ∑ i ∈ mixed, ∑ j, v i j * tail i j) ∧
      ∀ q : Fin b, setAside q + (fixed q +
        ∑ i : mixed, ∑ j, v i.1 j * gridTail z (covers i.1 j) q) ≤
          setAside q + (parentTail q + 2 * (L + r) / (z * Q)) := by
  obtain ⟨v, mixed, choice, fixed, hv, hu, hm, h1, h0, ha, _, ht⟩ :=
    exists_length_halving_compression_with_frozen hQ hz hLr covers w hw hunit
      hpreSplit parentTail setAside htail
  exact ⟨v, mixed, choice, fixed, hv, hu, hm, h1, h0, ha, ht⟩

private lemma geometric_length_sum_bound {L : ℝ} (h : ℕ) :
    (∑ j ∈ Finset.range h, L / (2 : ℝ) ^ j) + 2 * (L / (2 : ℝ) ^ h) ≤ 2 * L := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ]
      have hid : 2 * (L / (2 : ℝ) ^ (h + 1)) = L / (2 : ℝ) ^ h := by
        rw [pow_succ]
        field_simp
      rw [hid]
      calc
        (∑ j ∈ Finset.range h, L / (2 : ℝ) ^ j) + L / (2 : ℝ) ^ h +
            L / (2 : ℝ) ^ h =
            (∑ j ∈ Finset.range h, L / (2 : ℝ) ^ j) + 2 * (L / (2 : ℝ) ^ h) := by
          ring
        _ ≤ 2 * L := ih

/-- The tail error accumulated by `h` length-halving steps is at most
`(4 * L + 2 * h * r) / (z * Q)`. -/
theorem sum_length_halving_errors_le {L r z : ℝ} (hL : 0 ≤ L) (hz : 0 < z) {Q : ℕ} (hQ : 0 < Q) (h : ℕ) :
    (∑ j ∈ Finset.range h, 2 * (L / (2 : ℝ) ^ j + r) / (z * Q)) ≤
      (4 * L + 2 * (h : ℝ) * r) / (z * Q) := by
  have hQreal : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hD : 0 < z * (Q : ℝ) := mul_pos hz hQreal
  have hgeo := geometric_length_sum_bound (L := L) h
  have hlast : 0 ≤ 2 * (L / (2 : ℝ) ^ h) := by positivity
  have hsum : (∑ j ∈ Finset.range h, L / (2 : ℝ) ^ j) ≤ 2 * L := by linarith
  calc
    (∑ j ∈ Finset.range h, 2 * (L / (2 : ℝ) ^ j + r) / (z * Q)) =
        (2 * (∑ j ∈ Finset.range h, L / (2 : ℝ) ^ j) + 2 * (h : ℝ) * r) /
          (z * Q) := by
      rw [← Finset.sum_div]
      congr 1
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (4 * L + 2 * (h : ℝ) * r) / (z * Q) := by
      apply (div_le_div_iff_of_pos_right hD).2
      nlinarith

/-- There is one set-aside central-ball allowance at each of the `h` splitting
stages and one final-ball allowance for each remaining active family. -/
theorem length_halving_extra_balls (h Q : ℕ) :
    (∑ _j ∈ Finset.range (h + 1), Q) = (h + 1) * Q := by simp

/-- The combined extra-ball and weighted-tail loss for `h` length-halving
steps. -/
theorem length_halving_total_loss_le {L r z : ℝ} (hL : 0 ≤ L) (hz : 0 < z) {Q : ℕ} (hQ : 0 < Q) (h : ℕ) :
    ((h + 1 : ℕ) : ℝ) * (Q : ℝ) +
        (∑ j ∈ Finset.range h, 2 * (L / (2 : ℝ) ^ j + r) / (z * Q)) ≤
      ((h + 1 : ℕ) : ℝ) * (Q : ℝ) + (4 * L + 2 * (h : ℝ) * r) / (z * Q) :=
  add_le_add le_rfl (sum_length_halving_errors_le hL hz hQ h)

end Burning.RoundingIteration
