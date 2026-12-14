module

public import Burning.Explicit.FixedMesh

@[expose] public section

namespace Burning.FixedMesh

noncomputable def typicalDeficit : ℝ := 1 / 10^35

noncomputable def shortCoreScale : ℝ := 2 / 10^15

noncomputable def cutRate : ℝ := 14 * mesh / typicalDeficit

open Finset

variable {I : Type*} [Fintype I]

/-- Every atypical piece uses more than one typical deficit from the
common deficit budget. -/
theorem atypical_card_le (deficit : I → ℝ) (k : ℝ)
    (hnonneg : ∀ i, 0 ≤ deficit i) (hsum : ∑ i, deficit i ≤ 14 * mesh * k) :
    ((univ.filter fun i => typicalDeficit < deficit i).card : ℝ) ≤ cutRate * k := by
  let bad := univ.filter fun i => typicalDeficit < deficit i
  have hδ : 0 < typicalDeficit := by norm_num [typicalDeficit]
  have hcount : (bad.card : ℝ) * typicalDeficit ≤ 14 * mesh * k := calc
    _ = ∑ _i ∈ bad, typicalDeficit := by simp
    _ ≤ ∑ i ∈ bad, deficit i := by
      apply sum_le_sum
      intro i hi
      exact (mem_filter.mp hi).2.le
    _ ≤ ∑ i, deficit i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hnonneg i)
    _ ≤ _ := hsum
  change (bad.card : ℝ) ≤ cutRate * k
  unfold cutRate
  rw [show 14 * mesh / typicalDeficit * k = (14 * mesh * k) / typicalDeficit by ring]
  exact (le_div_iff₀ hδ).2 hcount

/-- A bound on the length of one atypical piece converts the count bound to
a bound on their total length. -/
theorem atypical_length_le (length deficit : I → ℝ) {k U : ℝ}
    (hU : 0 ≤ U) (hne : ∀ i, 0 ≤ deficit i)
    (hsum : ∑ i, deficit i ≤ 14 * mesh * k)
    (hL : ∀ i, typicalDeficit < deficit i → length i ≤ U) :
    (∑ i ∈ univ.filter (fun i => typicalDeficit < deficit i), length i) ≤ U * cutRate * k := by
  let bad := univ.filter fun i => typicalDeficit < deficit i
  calc
    _ ≤ ∑ _i ∈ bad, U := sum_le_sum fun i hi => hL i (mem_filter.mp hi).2
    _ = U * (bad.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (atypical_card_le deficit k hne hsum) hU

/-- The starting family contains a typical piece, because its total length
exceeds the maximum combined length of the atypical pieces. -/
theorem exists_initial_typical (length deficit : I → ℝ) {k : ℝ} (hk : 0 < k)
    (hne : ∀ i, 0 ≤ deficit i) (hsum : ∑ i, deficit i ≤ 14 * mesh * k)
    (hL : ∀ i, length i ≤ 4 * pieceLength)
    (hTotal : (1 - 13 * mesh) * k ≤ ∑ i, length i) :
    ∃ i, deficit i ≤ typicalDeficit := by
  by_contra! h
  have hs := atypical_length_le length deficit (U := 4 * pieceLength)
    (by norm_num [pieceLength]) hne hsum (fun i _ => hL i)
  have heq : univ.filter (fun i => typicalDeficit < deficit i) = (univ : Finset I) := by
    ext i
    simp [h i]
  rw [heq] at hs
  have hconst : 4 * pieceLength * cutRate < 1 - 13 * mesh := by
    norm_num [pieceLength, cutRate, typicalDeficit, mesh]
  exact (mul_lt_mul_of_pos_right hconst hk).not_ge (hTotal.trans hs)

theorem refinement_depth : 4 * pieceLength * (2 / 3 : ℝ)^87 < 24 := by
  norm_num [pieceLength]

/-- The initial number of pieces and the per-level cut budget bound the
number of pieces after 87 levels. -/
theorem refined_count_lt {k p : ℝ} (hk : 0 < k)
    (hp : p ≤ k / pieceLength + 87 * cutRate * k) :
    p < 7 * shortCoreScale * k := by
  have hconst : 1 / pieceLength + 87 * cutRate < 7 * shortCoreScale := by
    norm_num [pieceLength, cutRate, typicalDeficit, mesh, shortCoreScale]
  apply hp.trans_lt
  convert mul_lt_mul_of_pos_right hconst hk using 1
  rw [add_mul]
  ring

theorem final_atypical_length_lt (length deficit : I → ℝ) {k : ℝ} (hk : 0 < k)
    (hne : ∀ i, 0 ≤ deficit i) (hsum : ∑ i, deficit i ≤ 14 * mesh * k)
    (hL : ∀ i, typicalDeficit < deficit i → length i ≤ 24) :
    (∑ i ∈ univ.filter (fun i => typicalDeficit < deficit i), length i) <
      2 * shortCoreScale * k := by
  have hconst : 24 * cutRate < 2 * shortCoreScale := by
    norm_num [cutRate, typicalDeficit, mesh, shortCoreScale]
  exact (atypical_length_le length deficit (by norm_num) hne hsum hL).trans_lt
    (mul_lt_mul_of_pos_right hconst hk)

end Burning.FixedMesh
