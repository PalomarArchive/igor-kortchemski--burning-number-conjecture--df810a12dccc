module

public import Mathlib
public import Burning.MixtureSupport

public section

namespace Burning

open scoped BigOperators

variable {I R : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Rounding an already sparse mixture. At most `p` pieces have two or
more active alternatives. On each such piece, using its fallback increases
any nonnegative count by at most `C`. On every other piece, use the unique
active alternative. All count constraints hold for the same selection. -/
theorem exists_selection_of_sparse_mixture
    (w : (i : I) → J i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (p : ℕ) (hsparse : (∑ i, (Finset.univ.filter fun j => 0 < w i j).card) ≤
      Fintype.card I + p)
    (fallback : (i : I) → J i) (cost : (i : I) → J i → R → ℝ)
    (hcost : ∀ i j r, 0 ≤ cost i j r) (C : ℝ) (hC : 0 ≤ C)
    (hfall : ∀ i r, cost i (fallback i) r ≤ C) :
    ∃ choice : (i : I) → J i, ∀ r,
      (∑ i, cost i (choice i) r) ≤ (∑ i, ∑ j, w i j * cost i j r) + (p : ℝ) * C := by
  classical
  let active (i : I) := Finset.univ.filter fun j => 0 < w i j
  have hactive (i : I) : (active i).Nonempty := by
    by_contra hnone
    have hz (j : J i) : w i j = 0 := by
      by_contra hne
      have hpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hne)
      exact hnone ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
    have h := hunit i
    simp [hz] at h
  choose first hfirst using hactive
  let mixed := Finset.univ.filter fun i => 2 ≤ (active i).card
  have hcount : mixed.card ≤ p := by
    have hsum : (∑ i, ((1 : ℕ) + if i ∈ mixed then 1 else 0)) ≤
        ∑ i, (active i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ mixed
      · simpa only [ite_eq_left hi] using (Finset.mem_filter.mp hi).2
      · have hpos := Finset.card_pos.mpr (show (active i).Nonempty from ⟨first i, hfirst i⟩)
        simp only [ite_eq_right hi, add_zero]
        omega
    have hcountSum : (∑ i, if i ∈ mixed then (1 : ℕ) else 0) = mixed.card := by
      rw [← Finset.sum_filter]
      simp
    have hone : (∑ _ : I, (1 : ℕ)) = Fintype.card I := by simp
    rw [Finset.sum_add_distrib, hcountSum, hone] at hsum
    change (∑ i, (active i).card) ≤ Fintype.card I + p at hsparse
    omega
  let choice (i : I) := if i ∈ mixed then fallback i else first i
  have hpure (i : I) (hi : i ∉ mixed) : ∀ j, j ≠ first i → w i j = 0 := by
    have hc : (active i).card ≤ 1 := by
      have hnot : ¬ 2 ≤ (active i).card :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    intro j hne
    by_contra hzero
    have hpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hzero)
    have hj : j ∈ active i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    exact hne (Finset.card_le_one.mp hc j hj (first i) (hfirst i))
  refine ⟨choice, fun r => ?_⟩
  have hpoint (i : I) :
      cost i (choice i) r ≤ (∑ j, w i j * cost i j r) + if i ∈ mixed then C else 0 := by
    by_cases hi : i ∈ mixed
    · simp only [choice, ite_eq_left hi]
      exact (hfall i r).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (hcost i j r)))
    · have hfirstUnit : w i (first i) = 1 := by
        have h := hunit i
        rw [Finset.sum_eq_single (first i)] at h
        · exact h
        · intro j _ hj
          exact hpure i hi j hj
        · simp
      simp only [choice, ite_eq_right hi, add_zero]
      rw [Finset.sum_eq_single (first i)]
      · rw [hfirstUnit, one_mul]
      · intro j _ hj
        rw [hpure i hi j hj, zero_mul]
      · simp
  have hcostSum : (∑ i, if i ∈ mixed then C else 0) = (mixed.card : ℝ) * C := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ ≤ ∑ i, ((∑ j, w i j * cost i j r) + if i ∈ mixed then C else 0) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = (∑ i, ∑ j, w i j * cost i j r) + (mixed.card : ℝ) * C := by
      rw [Finset.sum_add_distrib, hcostSum]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show (mixed.card : ℝ) ≤ p by exact_mod_cast hcount) hC)

/-- Simultaneous deterministic rounding of any grouped mixture, with one
possible fallback loss per budget constraint. The budget constraints can be
the tail counts, so the error is charged once to an entire tail. -/
theorem exists_selection_of_mixture [Fintype R]
    (w : (i : I) → J i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1)
    (fallback : (i : I) → J i) (cost : (i : I) → J i → R → ℝ)
    (hcost : ∀ i j r, 0 ≤ cost i j r) (C : ℝ) (hC : 0 ≤ C)
    (hfall : ∀ i r, cost i (fallback i) r ≤ C) :
    ∃ choice : (i : I) → J i, ∀ r,
      (∑ i, cost i (choice i) r) ≤ (∑ i, ∑ j, w i j * cost i j r) + (Fintype.card R : ℝ) * C := by
  classical
  obtain ⟨y, hy, htotal, hload, hcard⟩ := exists_mixture_support_reduction
    (fun ij r => cost ij.1 ij.2 r) (fun ij => w ij.1 ij.2) (fun ij => hw ij.1 ij.2)
  let v (i : I) (j : J i) := y ⟨i, j⟩
  have hv : ∀ i j, 0 ≤ v i j := fun i j => hy ⟨i, j⟩
  have hvtotal (i : I) : ∑ j, v i j = 1 := (htotal i).trans (hunit i)
  have hvload (r : R) : (∑ i, ∑ j, v i j * cost i j r) = ∑ i, ∑ j, w i j * cost i j r := by
    simpa only [Fintype.sum_sigma] using hload r
  have hcounts :
      (∑ i, (Finset.univ.filter fun j => 0 < v i j).card) =
        (Finset.univ.filter fun ij => y ij ≠ 0).card := by
    simp only [Finset.card_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have heq : (0 < v i j) = (y ⟨i, j⟩ ≠ 0) :=
      propext (lt_iff_le_and_ne.trans (by simp [v, hy ⟨i, j⟩, ne_comm]))
    simp only [heq]
  obtain ⟨choice, hchoice⟩ := exists_selection_of_sparse_mixture v hv hvtotal (Fintype.card R)
    (hcounts.trans_le hcard) fallback cost hcost C hC hfall
  exact ⟨choice, fun r => hvload r ▸ hchoice r⟩

end Burning
