/-
Deep-set marks and the final packing arithmetic in §8.4 of V3.

The geometric pricing input is isolated as a bound at the diameter scale.
No short-core estimate is assumed or proved here.
-/
module

public import Burning.Explicit.Targets
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Burning.DeepMarks

open Set Metric MeasureTheory
open scoped BigOperators ENNReal

/-- One mark is used below the diameter cutoff and two above it. -/
noncomputable def markCount (J τ : ℝ) : ℕ := if J ≤ 1 - 100 * τ then 1 else 2

/-- The scalar mass estimate for one deep set.  `massU = massY + massRem`
is the decomposition of its component into the deep set and its remainder. -/
theorem mass_le_markCount_add_remainder {M : ℝ → ℝ}
    {J τ δ ell massY massU massRem : ℝ}
    (hτ : 0 < τ) (_hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hJ0 : 0 ≤ J) (_hJ1 : J ≤ 1)
    (hprice : ∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1 + 24 * τ / (1 - s))
    (hball_zero : J = 0 → massY ≤ 1) (hball_pos : 0 < J → massY ≤ M J)
    (hlength : 1 + J - τ ≤ ell) (hell : ell ≤ 2)
    (hmass_lower : ell - δ ≤ massU) (hmass_upper : massU ≤ ell + δ)
    (hmass_mono : massY ≤ massU) (hmass_decomp : massU = massY + massRem)
    (_hmassRem : 0 ≤ massRem) :
    massY ≤ (1 + 50 * τ) * (markCount J τ : ℝ) + massRem := by
  by_cases hsmall : J ≤ 1 - 100 * τ
  · have hJlt : J < 1 := by linarith
    have hden : 0 < 1 - J := sub_pos.mpr hJlt
    have hball : massY ≤ 1 + 24 * τ / (1 - J) := by
      rcases hJ0.eq_or_lt with hJ | hJ
      · have hz := hball_zero hJ.symm
        rw [← hJ]
        norm_num only [sub_zero, div_one]
        linarith
      · exact (hball_pos hJ).trans (hprice J ⟨hJ, hJlt⟩)
    have hmid : 48 * τ / (1 - J) ≤ 48 * τ + J := by
      rw [div_le_iff₀ hden]
      have hnonneg : 0 ≤ J * (1 - J - 48 * τ) :=
        mul_nonneg hJ0 (by linarith)
      nlinarith
    have hdouble : 2 * massY ≤ 2 + 48 * τ / (1 - J) := by
      calc
        2 * massY ≤ 2 * (1 + 24 * τ / (1 - J)) := by gcongr
        _ = 2 + 48 * τ / (1 - J) := by ring
    simp only [markCount, hsmall, ↓reduceIte, Nat.cast_one, mul_one]
    nlinarith
  · simp only [markCount, hsmall, ↓reduceIte, Nat.cast_ofNat]
    nlinarith

/-- The same estimate with masses given by a finite Borel measure. -/
theorem measureReal_deepSet_le {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {Y U : Set X} {M : ℝ → ℝ}
    {J τ δ ell : ℝ} (hY : MeasurableSet Y) (hYU : Y ⊆ U)
    (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    (hprice : ∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1 + 24 * τ / (1 - s))
    (hball_zero : J = 0 → σ.real Y ≤ 1) (hball_pos : 0 < J → σ.real Y ≤ M J)
    (hlength : 1 + J - τ ≤ ell) (hell : ell ≤ 2)
    (hmass_lower : ell - δ ≤ σ.real U) (hmass_upper : σ.real U ≤ ell + δ) :
    σ.real Y ≤ (1 + 50 * τ) * (markCount J τ : ℝ) + σ.real (U \ Y) := by
  apply mass_le_markCount_add_remainder hτ hδ0 hδτ hJ0 hJ1 hprice hball_zero
    hball_pos hlength hell hmass_lower hmass_upper
    (measureReal_mono hYU) _ measureReal_nonneg
  have h := measureReal_add_sdiff (μ := σ) (t := U) hY
  rw [union_eq_self_of_subset_left hYU] at h
  exact h.symm

/-- Sum the local estimates over disjoint open components.  The outside set is
`P \ ⋃ i, Y i`; its mass is charged once for the deep-set deficit and once
more through the component remainders. -/
theorem deepFamily_markCount_lower {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] (σ : Measure X) [IsFiniteMeasure σ]
    (Y U : ι → Set X) (J : ι → ℝ) (M : ℝ → ℝ) {P : Set X} {L τ δ : ℝ}
    (_hP : MeasurableSet P) (hY : ∀ i, MeasurableSet (Y i))
    (hUopen : ∀ i, IsOpen (U i)) (hYU : ∀ i, Y i ⊆ U i) (hUP : ∀ i, U i ⊆ P)
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 50) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hL : 0 ≤ L) (hLmass : L - δ ≤ σ.real P) (houtside : σ.real (P \ ⋃ i, Y i) ≤ 2)
    (hJ0 : ∀ i, 0 ≤ J i) (hJ1 : ∀ i, J i ≤ 1)
    (hprice : ∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1 + 24 * τ / (1 - s))
    (hball_zero : ∀ i, J i = 0 → σ.real (Y i) ≤ 1)
    (hball_pos : ∀ i, 0 < J i → σ.real (Y i) ≤ M (J i))
    (hlength : ∀ i, ∃ ell, 1 + J i - τ ≤ ell ∧ ell ≤ 2 ∧
      ell - δ ≤ σ.real (U i) ∧ σ.real (U i) ≤ ell + δ) :
    (1 - 50 * τ) * L - 5 ≤ ∑ i, (markCount (J i) τ : ℝ) := by
  have hlocal (i : ι) : σ.real (Y i) ≤
      (1 + 50 * τ) * (markCount (J i) τ : ℝ) + σ.real (U i \ Y i) := by
    obtain ⟨ell, hl, hu, hml, hmu⟩ := hlength i
    exact measureReal_deepSet_le σ (hY i) (hYU i) hτ hδ0 hδτ (hJ0 i) (hJ1 i)
      hprice (hball_zero i) (hball_pos i) hl hu hml hmu
  have hYdisj : Pairwise (Function.onFun Disjoint Y) := by
    intro i j hij
    exact (hdisj hij).mono (hYU i) (hYU j)
  have hRdisj : Pairwise (Function.onFun Disjoint (fun i => U i \ Y i)) := by
    intro i j hij
    exact (hdisj hij).mono (sdiff_subset) (sdiff_subset)
  have hYunion : σ.real (⋃ i, Y i) = ∑ i, σ.real (Y i) :=
    measureReal_iUnion_fintype hYdisj hY
  have hRunion : σ.real (⋃ i, U i \ Y i) = ∑ i, σ.real (U i \ Y i) :=
    measureReal_iUnion_fintype hRdisj fun i => (hUopen i).measurableSet.diff (hY i)
  have hRsub : (⋃ i, U i \ Y i) ⊆ P \ ⋃ i, Y i := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    refine ⟨hUP i hxi.1, ?_⟩
    intro hxY
    simp only [mem_iUnion] at hxY
    obtain ⟨j, hxj⟩ := hxY
    by_cases hij : i = j
    · subst j
      exact hxi.2 hxj
    · exact Set.disjoint_left.mp (hdisj hij) hxi.1 (hYU j hxj)
  have hRsum : (∑ i, σ.real (U i \ Y i)) ≤ σ.real (P \ ⋃ i, Y i) := by
    rw [← hRunion]
    exact measureReal_mono hRsub
  have hsplit : σ.real P = (∑ i, σ.real (Y i)) + σ.real (P \ ⋃ i, Y i) := by
    rw [← hYunion]
    have h := measureReal_add_sdiff (μ := σ) (t := P) (MeasurableSet.iUnion hY)
    rw [union_eq_self_of_subset_left (iUnion_subset fun i => (hYU i).trans (hUP i))] at h
    exact h.symm
  have hsum : (∑ i, σ.real (Y i)) ≤
      (1 + 50 * τ) * (∑ i, (markCount (J i) τ : ℝ)) + ∑ i, σ.real (U i \ Y i) := by
    calc
      _ ≤ ∑ i, ((1 + 50 * τ) * (markCount (J i) τ : ℝ) + σ.real (U i \ Y i)) :=
        Finset.sum_le_sum fun i _ => hlocal i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have ha : 0 < 1 + 50 * τ := by linarith
  apply (mul_le_mul_iff_right₀ ha).mp
  have hsq : 0 ≤ τ ^ 2 * L := mul_nonneg (sq_nonneg τ) hL
  nlinarith

/-- Select one or two prescribed marks per component.  Same-component and
cross-component distances can be supplied directly, avoiding component
indexing in the geometric development. -/
theorem deepFamily_separation {X ι : Type*} [MetricSpace X] [DecidableEq X] [Fintype ι]
    (Y : ι → Set X) (J : ι → ℝ) (marks : ι → Finset X) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ 1 / 100)
    (hcard : ∀ i, (marks i).card = markCount (J i) τ)
    (hmarks : ∀ i, (marks i : Set X) ⊆ Y i)
    (hsame : ∀ i, (marks i : Set X).Pairwise fun x y => 2 - 200 * τ ≤ dist x y)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ marks i, ∀ y ∈ marks j,
      2 - 2 * τ ≤ dist x y) :
    (Finset.univ.biUnion marks : Finset X).card = ∑ i, markCount (J i) τ ∧
      (Finset.univ.biUnion marks : Set X) ⊆ ⋃ i, Y i ∧
      (Finset.univ.biUnion marks : Set X).Pairwise fun x y => 2 - 200 * τ ≤ dist x y := by
  classical
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint marks := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hd := hcross i j hij x hxi x hxj
    rw [dist_self] at hd
    linarith
  have hsep : (Finset.univ.biUnion marks : Set X).Pairwise fun x y => 2 - 200 * τ ≤ dist x y := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, hxi⟩ := hx
    obtain ⟨j, hyj⟩ := hy
    by_cases hij : i = j
    · subst j
      exact hsame i hxi hyj hxy
    · exact (show 2 - 200 * τ ≤ 2 - 2 * τ by linarith).trans
        (hcross i j hij x hxi y hyj)
  refine ⟨?_, ?_, hsep⟩
  · rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ => hcard i
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hxi⟩ := hx
    exact mem_iUnion.mpr ⟨i, hmarks i hxi⟩

/-- The numerical constants at the end of §8.4. -/
noncomputable def manyH : ℝ := 2 / 10 ^ 15
noncomputable def manyZ : ℝ := 1 / 10 ^ 52
noncomputable def manyR : ℝ := 1 - 6 * manyZ

/-- Each local mark count loses at most five marks. Merging all the pieces
loses at most one more mark per gluing. -/
theorem final_merged_count {k m N card : ℕ}
    (hk : 10 ^ 87 ≤ k) (hm : 1 ≤ m)
    (hm_bound : (m : ℝ) < 7 * manyH * k)
    (hN : (1 - 50 * (4 * manyH)) * (1 - 13 * manyZ - 2 * manyH) * k - 5 * m ≤ N)
    (hloss : N ≤ card + (m - 1)) :
    (1 - 250 * manyH) * k < card := by
  have hkR : (10 ^ 87 : ℝ) ≤ k := by exact_mod_cast hk
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hlossR : (N : ℝ) ≤ (card : ℝ) + (m : ℝ) - 1 := by
    have h := (show (N : ℝ) ≤ (card + (m - 1) : ℕ) by exact_mod_cast hloss)
    rw [Nat.cast_add, hmcast] at h
    linarith
  have hm6 : 6 * (m : ℝ) < 42 * manyH * k := by
    calc
      6 * (m : ℝ) < 6 * (7 * manyH * k) := by gcongr
      _ = 42 * manyH * k := by ring
  have hmerged :
      (1 - 50 * (4 * manyH)) * (1 - 13 * manyZ - 2 * manyH) * k -
          42 * manyH * k + 1 < card := by
    linarith
  have hcoeff : (1 - 250 * manyH) * k <
      (1 - 50 * (4 * manyH)) * (1 - 13 * manyZ - 2 * manyH) * k -
        42 * manyH * k + 1 := by
    have hkpos : (0 : ℝ) < k := by linarith
    simp only [manyH, manyZ]
    norm_num at hkpos ⊢
    nlinarith
  exact hcoeff.trans hmerged

/-- Convert the merged marks into the `Many12` packing criterion.  Distances
in `hsep` are in the original tree; the factor `manyR * k` is precisely the
two restorations of scale from the rescaled pieces. -/
theorem many12_of_deep_mark_budget {X : Type*} [MetricSpace X]
    {S : Set X} {k m N : ℕ} {t : Finset X}
    (hk : 10 ^ 87 ≤ k) (hm : 1 ≤ m)
    (hm_bound : (m : ℝ) < 7 * manyH * k)
    (hN : (1 - 50 * (4 * manyH)) * (1 - 13 * manyZ - 2 * manyH) * k - 5 * m ≤ N)
    (hloss : N ≤ t.card + (m - 1))
    (htS : (t : Set X) ⊆ S)
    (hsep : (t : Set X).Pairwise fun x y =>
      manyR * (2 - 2 * (100 * (4 * manyH))) * k ≤ dist x y) :
    Many12 S k := by
  have hk12 : 10 ^ 12 ≤ k := (by norm_num : 10 ^ 12 ≤ 10 ^ 87).trans hk
  have hd : 1 ≤ k / 10 ^ 12 := Nat.div_pos hk12 (by norm_num)
  have hkR : (10 ^ 87 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hmod := Nat.mod_lt k (by norm_num : 0 < 10 ^ 12)
  have hdivmod := Nat.div_add_mod k (10 ^ 12)
  have hklt : k < (k / 10 ^ 12 + 1) * 10 ^ 12 := by omega
  have hkltR : (k : ℝ) < ((k / 10 ^ 12 : ℕ) + 1 : ℕ) * 10 ^ 12 := by
    exact_mod_cast hklt
  have hd_lower : 450 * manyH * k < (k / 10 ^ 12 : ℕ) := by
    simp only [manyH] at hkltR ⊢
    norm_num at hkltR ⊢
    nlinarith
  have hcount := final_merged_count hk hm hm_bound hN hloss
  have hkcard : k < t.card + k / 10 ^ 12 := by
    have hreal : (k : ℝ) < (t.card : ℝ) + (k / 10 ^ 12 : ℕ) := by
      simp only [manyH] at hcount hd_lower
      norm_num at hcount hd_lower
      nlinarith
    exact_mod_cast hreal
  refine ⟨k / 10 ^ 12, t, hd, ?_, hkcard.le, htS, ?_⟩
  · convert Nat.div_mul_le_self k (10 ^ 12) using 1
    norm_num [Nat.mul_comm]
  · intro x hx y hy hxy
    apply lt_of_lt_of_le _ (hsep hx hy hxy)
    simp only [manyR, manyZ, manyH] at hd_lower ⊢
    norm_num at hd_lower ⊢
    have hkR' : (0 : ℝ) ≤ k := hkpos.le
    nlinarith

end Burning.DeepMarks
