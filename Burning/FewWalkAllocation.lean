module

public import Burning.WalkBudgets

public section

namespace Burning.WalkBudgets

open Finset
open scoped BigOperators

/-- Allocate high widths to walks that can absorb them in full. If each walk is
shorter than the high-width threshold, allocate just the low widths. -/
theorem exists_high_then_odd_width_allocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (high low : Finset ℕ) (length : ι → ℝ) (threshold : ℝ)
    (hdis : Disjoint high low) (hhigh : ∀ w ∈ high, (w : ℝ) ≤ threshold)
    (hsubset : low ⊆ oddLabels q) (hholes : (oddLabels q \ low).card ≤ 11 * Fintype.card ι)
    (hlow : threshold * Fintype.card ι + 30 * (Fintype.card ι : ℝ)^2 ≤ widthSum low)
    (hnonneg : ∀ i, 0 ≤ length i)
    (hslack : 30 * (Fintype.card ι : ℝ)^2 ≤ widthSum (high ∪ low) - lengthSum univ length) :
    ∃ assign : ℕ → Option ι, ∀ i, length i ≤ assignedWidth (high ∪ low) assign i := by
  classical
  induction high using Finset.induction_on generalizing length with
  | empty =>
    simp only [empty_union] at hslack ⊢
    exact exists_odd_width_allocation q low length hsubset hholes hnonneg hslack
  | @insert w high hw ih =>
    have hwlow : w ∉ low := fun hw' ↦ (Finset.disjoint_left.mp hdis (mem_insert_self _ _) hw')
    have hdis' : Disjoint high low := hdis.mono_left (subset_insert _ _)
    have hwunion : w ∉ high ∪ low := fun h ↦ (mem_union.mp h).elim hw hwlow
    have hhigh' : ∀ a ∈ high, (a : ℝ) ≤ threshold := fun a ha ↦ hhigh a (mem_insert_of_mem ha)
    have hunion : insert w high ∪ low = insert w (high ∪ low) := by ext a; simp
    by_cases hlong : ∃ i, threshold ≤ length i
    · obtain ⟨i, hi⟩ := hlong
      let shorter (j : ι) := if j = i then length j - (w : ℝ) else length j
      have hwi := (hhigh w (mem_insert_self _ _)).trans hi
      have hshorter (j : ι) : 0 ≤ shorter j := by
        by_cases he : j = i
        · subst j
          simpa [shorter] using sub_nonneg.mpr hwi
        · simpa [shorter, he] using hnonneg j
      have hsum : lengthSum univ shorter = lengthSum univ length - (w : ℝ) := by
        have herase : ∑ j ∈ univ.erase i, shorter j = ∑ j ∈ univ.erase i, length j := by
          refine sum_congr rfl fun j hj ↦ ?_
          simp only [shorter, ite_eq_right (mem_erase.mp hj).1]
        rw [lengthSum, ← sum_erase_add _ shorter (mem_univ i), herase, lengthSum,
          ← sum_erase_add _ length (mem_univ i)]
        simp only [shorter, ite_true]
        ring
      have hslack' : 30 * (Fintype.card ι : ℝ)^2 ≤
          widthSum (high ∪ low) - lengthSum univ shorter := by
        rw [hunion, widthSum, sum_insert hwunion] at hslack
        rw [hsum]
        unfold widthSum
        linarith
      obtain ⟨assign, hassign⟩ := ih shorter hdis' hhigh' hshorter hslack'
      let extend : ℕ → Option ι := Function.update assign w (some i)
      refine ⟨extend, fun j ↦ ?_⟩
      have hwidth : assignedWidth (insert w high ∪ low) extend j =
          (if i = j then (w : ℝ) else 0) + assignedWidth (high ∪ low) assign j := by
        rw [hunion]
        simp only [assignedWidth, sum_insert hwunion, extend, Function.update_self, Option.some.injEq]
        congr 1
        refine sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ w := fun he ↦ hwunion (he ▸ ha)
        simp only [Function.update_of_ne hne]
      rw [hwidth]
      by_cases he : i = j
      · subst j
        have hc := hassign i
        simp only [shorter, ite_true] at hc ⊢
        linarith
      · have hc := hassign j
        simpa [shorter, Ne.symm he, he] using hc
    · have hsmall : lengthSum univ length ≤ threshold * Fintype.card ι := by
        unfold lengthSum
        calc
          _ ≤ ∑ _j : ι, threshold := sum_le_sum fun j _ ↦ le_of_not_ge (fun hj ↦ hlong ⟨j, hj⟩)
          _ = _ := by simp [mul_comm]
      have hlowSlack : 30 * (Fintype.card ι : ℝ)^2 ≤ widthSum low - lengthSum univ length := by
        linarith
      obtain ⟨assign, hassign⟩ := exists_odd_width_allocation q low length hsubset hholes hnonneg hlowSlack
      refine ⟨assign, fun j ↦ (hassign j).trans ?_⟩
      unfold assignedWidth
      exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun a _ _ ↦ by split <;> positivity)

end Burning.WalkBudgets
