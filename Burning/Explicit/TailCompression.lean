module

public import Mathlib
public import Burning.MixtureSupport

public section

namespace Burning
namespace TailCompression

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : I → Type*} [∀ i, Fintype (C i)]

/-- A sparse normalized mixture has at most one active piece per spare
support coordinate. Away from those mixed pieces, `choice` is the unique
active alternative. Expected values split into the fixed contribution of
these pure choices and the unchanged expectation on the mixed pieces. -/
theorem exists_pure_mixed_accounting
    (w : (i : I) → C i → ℝ) (hunit : ∀ i, ∑ j, w i j = 1)
    (p : ℕ) (hsparse : (∑ i, (Finset.univ.filter fun j => w i j ≠ 0).card) ≤
      Fintype.card I + p) :
    ∃ (mixed : Finset I) (choice : (i : I) → C i),
      mixed.card ≤ p ∧
      (∀ i, i ∉ mixed → w i (choice i) = 1) ∧
      (∀ i, i ∉ mixed → ∀ j, j ≠ choice i → w i j = 0) ∧
      ∀ tail : (i : I) → C i → ℝ,
        (∑ i, ∑ j, w i j * tail i j) =
          (∑ i ∈ mixedᶜ, tail i (choice i)) +
            ∑ i ∈ mixed, ∑ j, w i j * tail i j := by
  classical
  let active (i : I) := Finset.univ.filter fun j => w i j ≠ 0
  have hactive (i : I) : (active i).Nonempty := by
    by_contra hnone
    have hz (j : C i) : w i j = 0 := by
      by_contra hne
      exact hnone ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    have h := hunit i
    simp [hz] at h
  choose choice hchoice using hactive
  let mixed := Finset.univ.filter fun i => 2 ≤ (active i).card
  have hcount : mixed.card ≤ p := by
    have hsum : (∑ i, ((1 : ℕ) + if i ∈ mixed then 1 else 0)) ≤
        ∑ i, (active i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ mixed
      · simpa only [ite_eq_left hi] using (Finset.mem_filter.mp hi).2
      · have hpos := Finset.card_pos.mpr
          (show (active i).Nonempty from ⟨choice i, hchoice i⟩)
        simp only [ite_eq_right hi, add_zero]
        omega
    have hcountSum : (∑ i, if i ∈ mixed then (1 : ℕ) else 0) = mixed.card := by
      rw [← Finset.sum_filter]
      simp
    have hone : (∑ _ : I, (1 : ℕ)) = Fintype.card I := by simp
    rw [Finset.sum_add_distrib, hcountSum, hone] at hsum
    change (∑ i, (active i).card) ≤ Fintype.card I + p at hsparse
    omega
  have hpure (i : I) (hi : i ∉ mixed) : ∀ j, j ≠ choice i → w i j = 0 := by
    have hc : (active i).card ≤ 1 := by
      have hnot : ¬2 ≤ (active i).card :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    intro j hne
    by_contra hzero
    have hj : j ∈ active i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩
    exact hne (Finset.card_le_one.mp hc j hj (choice i) (hchoice i))
  have hpureUnit (i : I) (hi : i ∉ mixed) : w i (choice i) = 1 := by
    have h := hunit i
    rw [Finset.sum_eq_single (choice i)] at h
    · exact h
    · intro j _ hj
      exact hpure i hi j hj
    · simp
  refine ⟨mixed, choice, hcount, hpureUnit, hpure, fun tail => ?_⟩
  have hexpectation (i : I) (hi : i ∉ mixed) :
      (∑ j, w i j * tail i j) = tail i (choice i) := by
    rw [Finset.sum_eq_single (choice i)]
    · rw [hpureUnit i hi, one_mul]
    · intro j _ hj
      rw [hpure i hi j hj, zero_mul]
    · simp
  calc
    (∑ i, ∑ j, w i j * tail i j) =
        (∑ i ∈ mixed, ∑ j, w i j * tail i j) +
          ∑ i ∈ mixedᶜ, ∑ j, w i j * tail i j :=
      (mixed.sum_add_sum_compl fun i => ∑ j, w i j * tail i j).symm
    _ = (∑ i ∈ mixed, ∑ j, w i j * tail i j) +
          ∑ i ∈ mixedᶜ, tail i (choice i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hexpectation i (Finset.mem_compl.mp hi)
    _ = _ := add_comm _ _

/-- Thin a finite mixture while preserving all selected coordinates. At most
one piece per selected coordinate remains mixed; every other piece is fixed
at one pure choice. The total expectation of any tail is the sum of the fixed
contribution and the expectation over the remaining mixed pieces. -/
theorem exists_mixture_compression {B : Type*} [Fintype B]
    (a : (i : I) → C i → B → ℝ) (w : (i : I) → C i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hunit : ∀ i, ∑ j, w i j = 1) :
    ∃ (v : (i : I) → C i → ℝ) (mixed : Finset I) (choice : (i : I) → C i),
      (∀ i j, 0 ≤ v i j) ∧
      (∀ i, ∑ j, v i j = 1) ∧
      (∀ b, (∑ i, ∑ j, v i j * a i j b) = ∑ i, ∑ j, w i j * a i j b) ∧
      mixed.card ≤ Fintype.card B ∧
      (∀ i, i ∉ mixed → v i (choice i) = 1) ∧
      (∀ i, i ∉ mixed → ∀ j, j ≠ choice i → v i j = 0) ∧
      ∀ tail : (i : I) → C i → ℝ,
        (∑ i, ∑ j, v i j * tail i j) =
          (∑ i ∈ mixedᶜ, tail i (choice i)) +
            ∑ i ∈ mixed, ∑ j, v i j * tail i j := by
  classical
  obtain ⟨y, hy, htotal, hload, hcard⟩ := exists_mixture_support_reduction
    (fun ij b => a ij.1 ij.2 b) (fun ij => w ij.1 ij.2) (fun ij => hw ij.1 ij.2)
  let v (i : I) (j : C i) := y ⟨i, j⟩
  have hv : ∀ i j, 0 ≤ v i j := fun i j => hy ⟨i, j⟩
  have hvtotal (i : I) : ∑ j, v i j = 1 := (htotal i).trans (hunit i)
  have hvload (b : B) : (∑ i, ∑ j, v i j * a i j b) =
      ∑ i, ∑ j, w i j * a i j b := by
    simpa only [Fintype.sum_sigma] using hload b
  have hcounts :
      (∑ i, (Finset.univ.filter fun j => v i j ≠ 0).card) =
        (Finset.univ.filter fun ij => y ij ≠ 0).card := by
    simp only [Finset.card_filter, Fintype.sum_sigma, v]
  obtain ⟨mixed, choice, hmixed, hpureUnit, hpure, htail⟩ :=
    exists_pure_mixed_accounting v hvtotal (Fintype.card B) (hcounts.trans_le hcard)
  exact ⟨v, mixed, choice, hv, hvtotal, hvload, hmixed, hpureUnit, hpure, htail⟩

end TailCompression
end Burning
