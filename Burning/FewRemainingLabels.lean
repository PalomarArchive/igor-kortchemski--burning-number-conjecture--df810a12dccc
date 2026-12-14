module

public import Burning.FewWalkAllocation
public import Burning.SweepLabels

public section

namespace Burning

open Finset SweepOverlap WalkBudgets
open scoped BigOperators

namespace FewRemainingLabels

@[expose] def widthIndex (j : ℕ) : ℕ := 2 * j + 1

theorem widthIndex_injective : Function.Injective widthIndex := by
  intro i j h
  dsimp [widthIndex] at h
  omega

@[simp] theorem cast_widthIndex (j : ℕ) : (widthIndex j : ℝ) = oddWidth j := by
  simp [widthIndex, oddWidth]

theorem sum_oddWidth_range (k : ℕ) : (∑ j ∈ range k, oddWidth j) = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [oddWidth, Nat.cast_add, Nat.cast_one]
    ring

theorem sum_remaining_oddWidth {k : ℕ} {used : Finset ℕ} (hused : used ⊆ range k) :
    (∑ j ∈ range k \ used, oddWidth j) = (k : ℝ)^2 - ∑ j ∈ used, oddWidth j := by
  have h := sum_sdiff (f := oddWidth) hused
  rw [sum_oddWidth_range] at h
  linarith

/-- Restrict natural indices to the indices of the actual prescribed balls. -/
@[expose] def toLabels (k : ℕ) (stock : Finset ℕ) : Finset (Fin k) :=
  univ.filter fun j ↦ j.val ∈ stock

@[simp] theorem mem_toLabels {k : ℕ} {j : Fin k} {stock : Finset ℕ} :
    j ∈ toLabels k stock ↔ j.val ∈ stock := by
  simp [toLabels]

theorem toLabels_nonempty {k : ℕ} {stock : Finset ℕ} (hstock : stock ⊆ range k)
    (hne : stock.Nonempty) : (toLabels k stock).Nonempty := by
  obtain ⟨j, hj⟩ := hne
  exact ⟨⟨j, mem_range.mp (hstock hj)⟩, mem_toLabels.mpr hj⟩

theorem sum_toLabels {k : ℕ} {stock : Finset ℕ} (hstock : stock ⊆ range k) :
    (∑ j ∈ toLabels k stock, (2 * j.val + 1 : ℝ)) = ∑ j ∈ stock, oddWidth j := by
  have himage : (toLabels k stock).image Fin.val = stock := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_toLabels.mp hi
    · intro hj
      exact mem_image.mpr ⟨⟨j, mem_range.mp (hstock hj)⟩, mem_toLabels.mpr hj, rfl⟩
  calc
    _ = ∑ j ∈ (toLabels k stock).image Fin.val, oddWidth j := by
      rw [sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
      rfl
    _ = _ := by rw [himage]

theorem toLabels_disjoint {k : ℕ} {a b : Finset ℕ} (h : Disjoint a b) :
    Disjoint (toLabels k a) (toLabels k b) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ Finset.disjoint_left.mp h (mem_toLabels.mp ha) (mem_toLabels.mp hb)

private theorem widthSum_image (stock : Finset ℕ) :
    widthSum (stock.image widthIndex) = ∑ j ∈ stock, oddWidth j := by
  rw [widthSum, sum_image (fun _ _ _ _ h ↦ widthIndex_injective h)]
  simp only [cast_widthIndex]

private theorem image_sdiff_width (a b : Finset ℕ) :
    (a \ b).image widthIndex = a.image widthIndex \ b.image widthIndex := by
  ext w
  constructor
  · intro hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    obtain ⟨hja, hjb⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨j, hja, rfl⟩, fun h ↦ ?_⟩
    obtain ⟨t, ht, he⟩ := mem_image.mp h
    exact hjb (widthIndex_injective he ▸ ht)
  · intro hw
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
    exact mem_image.mpr ⟨j, mem_sdiff.mpr ⟨hj, fun he ↦ h2 (mem_image.mpr ⟨j, he, rfl⟩)⟩, rfl⟩

private theorem lowStock_large {k N : ℕ} (hN : 10^8 * N ≤ 3 * k)
    (stock : Finset ℕ) (hholes : (range ((k + 1) / 2) \ stock).card ≤ 11 * N) :
    2 * (k : ℝ) * N + 30 * (N : ℝ)^2 ≤
      ∑ j ∈ stock ∩ range ((k + 1) / 2), oddWidth j := by
  let m := (k + 1) / 2
  have hsym : range m \ (stock ∩ range m) = range m \ stock := by ext j; simp
  have hsplit := sum_sdiff (f := oddWidth) (inter_subset_right (s₁ := stock) (s₂ := range m))
  rw [hsym, sum_oddWidth_range] at hsplit
  have hmiss : (∑ j ∈ range m \ stock, oddWidth j) ≤ (k : ℝ) * (11 * N) := by
    calc
      _ ≤ ∑ _j ∈ range m \ stock, (k : ℝ) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj' := mem_range.mp (mem_sdiff.mp hj).1
        have hle : 2 * j + 1 ≤ k := by dsimp [m] at hj'; omega
        simpa only [cast_widthIndex] using (show (widthIndex j : ℝ) ≤ k by exact_mod_cast hle)
      _ = ((range m \ stock).card : ℝ) * (k : ℝ) := by simp
      _ ≤ _ := by
        have hcast : ((range m \ stock).card : ℝ) ≤ 11 * (N : ℝ) := by exact_mod_cast hholes
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg k)
  have hmk_nat : k ≤ 2 * m := by dsimp [m]; omega
  have hmk : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hmk_nat
  have h1 : (k : ℝ)^2 / 4 ≤ (m : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hn_nat : 1000 * N ≤ k := by omega
  have hn : 1000 * (N : ℝ) ≤ k := by exact_mod_cast hn_nat
  have hnk : (N : ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h2 : (N : ℝ)^2 ≤ (k : ℝ) * N := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hnk)]
  have h3 : 1000 * (k : ℝ) * N ≤ (k : ℝ)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hn)]
  change _ ≤ ∑ j ∈ stock ∩ range m, oddWidth j
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) N)]

/-- Assign the remaining ball indices to finitely many residual walks. A zero
duration may be used for an index whose piece needs no residual walk. -/
theorem exists_remaining_label_allocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (stock : Finset ℕ) (length : ι → ℝ)
    (hstock : stock ⊆ range k) (hcount : 10^8 * Fintype.card ι ≤ 3 * k)
    (hholes : (range ((k + 1) / 2) \ stock).card ≤ 11 * Fintype.card ι)
    (hnonneg : ∀ i, 0 ≤ length i)
    (hslack : 30 * (Fintype.card ι : ℝ)^2 ≤
      (∑ j ∈ stock, oddWidth j) - ∑ i, length i) :
    ∃ assign : ι → Finset ℕ, (∀ i, assign i ⊆ stock) ∧
      (Pairwise fun i j ↦ Disjoint (assign i) (assign j)) ∧
      ∀ i, length i ≤ ∑ j ∈ assign i, oddWidth j := by
  classical
  let m := (k + 1) / 2
  let high := stock \ range m
  let low := stock ∩ range m
  let H := high.image widthIndex
  let L := low.image widthIndex
  have hUnion : H ∪ L = stock.image widthIndex := by
    change high.image widthIndex ∪ low.image widthIndex = stock.image widthIndex
    rw [← image_union]
    congr 1
    ext j
    simp only [high, low, mem_union, mem_sdiff, mem_inter]
    tauto
  have hdis : Disjoint H L := Finset.disjoint_left.mpr fun w hH hL ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hH
    obtain ⟨j, hj, hji⟩ := mem_image.mp hL
    exact (mem_sdiff.mp hi).2 (widthIndex_injective hji ▸ (mem_inter.mp hj).2)
  have hH (w) (hw : w ∈ H) : (w : ℝ) ≤ 2 * (k : ℝ) := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    have hlt : j < k := mem_range.mp (hstock (mem_sdiff.mp hj).1)
    exact_mod_cast (show widthIndex j ≤ 2 * k by dsimp [widthIndex]; omega)
  have hL : L ⊆ oddLabels m := image_subset_image inter_subset_right
  have hmissing : (oddLabels m \ L).card ≤ 11 * Fintype.card ι := by
    change ((range m).image widthIndex \ low.image widthIndex).card ≤ 11 * Fintype.card ι
    rw [← image_sdiff_width, card_image_of_injective _ widthIndex_injective]
    have hdiff : range m \ low = range m \ stock := by ext j; simp [low]
    rwa [hdiff]
  have hlow : 2 * (k : ℝ) * Fintype.card ι + 30 * (Fintype.card ι : ℝ)^2 ≤ widthSum L := by
    rw [widthSum_image]
    exact lowStock_large hcount stock hholes
  have hslack' : 30 * (Fintype.card ι : ℝ)^2 ≤ widthSum (H ∪ L) - lengthSum univ length := by
    rw [hUnion, widthSum_image]
    exact hslack
  obtain ⟨f, hf⟩ := exists_high_then_odd_width_allocation m H L length (2 * (k : ℝ))
    hdis hH hL hmissing hlow hnonneg hslack'
  let assign (i : ι) := stock.filter fun j ↦ f (widthIndex j) = some i
  refine ⟨assign, fun _ ↦ filter_subset _ _, ?_, ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun w hi hj ↦ hij
      (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  · intro i
    have h := hf i
    rw [hUnion, assignedWidth, sum_image (fun _ _ _ _ he ↦ widthIndex_injective he)] at h
    simpa only [assign, sum_filter, cast_widthIndex] using h

end FewRemainingLabels

end Burning
