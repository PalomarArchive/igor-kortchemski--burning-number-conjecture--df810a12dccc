/-
Numerical label availability and rounding of small sets in §5.4.
Labels are natural indices `j < k`; their actual widths are `oddWidth j`.
-/
module

public import Burning.WalkBudgets
public import Burning.SweepOverlap

@[expose] public section

namespace Burning.SweepLabels

open Finset
open scoped BigOperators

open SweepOverlap

/-- The high labels, starting at the ceiling of `k / 2`. -/
def highLabels (k : ℕ) : Finset ℕ := Finset.Ico ((k + 1) / 2) k

/-- The labels whose odd widths lie in the low band `[k / 2, 3k / 4]`. -/
noncomputable def lowLabels (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter fun j =>
    (k : ℝ) / 2 ≤ oddWidth j ∧ oddWidth j ≤ 3 * (k : ℝ) / 4

@[simp] theorem mem_highLabels {k j : ℕ} :
    j ∈ highLabels k ↔ (k + 1) / 2 ≤ j ∧ j < k := by
  simp [highLabels]

@[simp] theorem mem_lowLabels {k j : ℕ} :
    j ∈ lowLabels k ↔ j < k ∧
      (k : ℝ) / 2 ≤ oddWidth j ∧ oddWidth j ≤ 3 * (k : ℝ) / 4 := by
  classical
  simp [lowLabels]

private lemma half_ceil_le (k : ℕ) : 2 * ((k + 1) / 2) ≤ k + 1 := by
  omega

private lemma half_ceil_lt (k : ℕ) : (k + 1) / 2 < k + 1 := by
  omega

/-- The sum of all odd widths indexed by `range k`. -/
private lemma sum_oddWidth_range (k : ℕ) :
    (∑ j ∈ Finset.range k, oddWidth j) = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [oddWidth, Nat.cast_add, Nat.cast_one]
    ring

/-- The initial high-width sum is `k² - ⌈k/2⌉²`. -/
theorem sum_highLabels (k : ℕ) :
    (∑ j ∈ highLabels k, oddWidth j) =
      (k : ℝ)^2 - (((k + 1) / 2 : ℕ) : ℝ)^2 := by
  let m := (k + 1) / 2
  have hmk : m ≤ k := by dsimp [m]; omega
  rw [show highLabels k = Finset.Ico m k from rfl]
  rw [Finset.sum_Ico_eq_sub _ hmk, sum_oddWidth_range, sum_oddWidth_range]

/-- A convenient linear lower bound for the initial low band. -/
theorem lowLabels_card_lower_bound {k : ℕ} (hk : 100 ≤ k) :
    (k : ℝ) / 24 - 1 ≤ (lowLabels k).card := by
  let n := k / 4
  have hk_eq : k = 4 * n + k % 4 := by dsimp [n]; omega
  have h4n_nat : 4 * n ≤ k := by omega
  have h4n : 4 * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4n_nat
  let r := n / 6
  let a : ℕ := n + if k % 4 = 3 then 1 else 0
  have ha_lower_nat : k ≤ 4 * a + 2 := by
    dsimp [a, n]
    split_ifs <;> omega
  have ha_lower : (k : ℝ) / 2 ≤ 2 * (a : ℝ) + 1 := by
    have he : (k : ℝ) ≤ 4 * (a : ℝ) + 2 := by exact_mod_cast ha_lower_nat
    linarith
  have hrpos : 1 ≤ r := by dsimp [r, n]; omega
  have h3n : 3 * n + 1 < k := by dsimp [n]; omega
  have ha_upper_nat : 2 * (a + 2 * (r - 1)) + 1 ≤ 3 * n := by
    dsimp [a, r]
    split_ifs <;> omega
  have ha_upper : 2 * ((a : ℝ) + 2 * ((r - 1 : ℕ) : ℝ)) + 1 ≤
      3 * (k : ℝ) / 4 := by
    have hreal : 2 * ((a : ℝ) + 2 * ((r - 1 : ℕ) : ℝ)) + 1 ≤ 3 * (n : ℝ) := by
      exact_mod_cast ha_upper_nat
    linarith
  let g : ℕ → ℕ := fun t => a + t
  have hg_upper (t : ℕ) (ht : t < r) :
      2 * ((g t : ℕ) : ℝ) + 1 ≤ 3 * (k : ℝ) / 4 := by
    have htcast : (t : ℝ) ≤ (r - 1 : ℕ) := by
      exact_mod_cast (show t ≤ r - 1 by omega)
    dsimp [g]
    push_cast
    linarith
  have hg : ∀ t ∈ Finset.range r, g t ∈ lowLabels k := by
    intro t ht
    have htr : t < r := Finset.mem_range.mp ht
    have hu := hg_upper t htr
    have hg_lt_real : 2 * ((g t : ℕ) : ℝ) + 1 < (k : ℝ) := by
      have hnreal : 2 * ((a : ℝ) + 2 * ((r - 1 : ℕ) : ℝ)) + 1 ≤
          3 * (n : ℝ) := by exact_mod_cast ha_upper_nat
      have h3ncast : 3 * (n : ℝ) + 1 < (k : ℝ) := by exact_mod_cast h3n
      linarith
    have hg_lt_nat : 2 * g t + 1 < k := by exact_mod_cast hg_lt_real
    have hgtk : g t < k := by omega
    rw [mem_lowLabels]
    refine ⟨hgtk, ?_, ?_⟩
    · dsimp [g, oddWidth]
      push_cast
      have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      linarith
    · simpa only [oddWidth] using hu
  have hginj : Function.Injective g := by
    intro s t hst
    dsimp [g] at hst
    omega
  have himage : (Finset.range r).image g ⊆ lowLabels k := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact hg t ht
  have hcard : r ≤ (lowLabels k).card := by
    rw [← Finset.card_range r, ← Finset.card_image_of_injective _ hginj]
    exact Finset.card_le_card himage
  have hcardreal : (r : ℝ) ≤ ((lowLabels k).card : ℝ) := by exact_mod_cast hcard
  have hkr : k ≤ 24 * r + 23 := by dsimp [r, n]; omega
  have hrreal : (k : ℝ) ≤ 24 * (r : ℝ) + 23 := by exact_mod_cast hkr
  linarith


/-- More than `k / 30` high labels remain after the high-width budget
`2k²/3 + 5kN + 2Hk` has been spent. -/
theorem high_available_count {k N : ℕ} {H : ℝ} (used : Finset ℕ)
    (hk : 10^9 ≤ k) (hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ))
    (hH : H = (k : ℝ) / 256) (hused : used ⊆ highLabels k)
    (hsum : (∑ j ∈ used, oddWidth j) ≤
      2 * (k : ℝ)^2 / 3 + 5 * (k : ℝ) * (N : ℝ) + 2 * H * (k : ℝ)) :
    (k : ℝ) / 30 < ((highLabels k \ used).card : ℝ) := by
  let m := (k + 1) / 2
  have hm : m ≤ k := by dsimp [m]; omega
  have htotal : (∑ j ∈ highLabels k, oddWidth j) = (k : ℝ)^2 - (m : ℝ)^2 := by
    simpa only [m] using sum_highLabels k
  have hsplit : (∑ j ∈ highLabels k \ used, oddWidth j) +
      (∑ j ∈ used, oddWidth j) = ∑ j ∈ highLabels k, oddWidth j :=
    Finset.sum_sdiff hused
  have hmreal : 2 * (m : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast half_ceil_le k
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hprod : 0 ≤ ((k : ℝ) + 1 - 2 * (m : ℝ)) *
      ((k : ℝ) + 1 + 2 * (m : ℝ)) :=
    mul_nonneg (by linarith) (by positivity)
  have hmk : (k : ℝ) * (N : ℝ) ≤
      (3 * 10^(-8 : ℝ)) * (k : ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left hN hk0
    nlinarith
  have hkR : (10^9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_sq : (m : ℝ)^2 ≤ ((k : ℝ) + 1)^2 / 4 := by
    nlinarith [hprod]
  have hNk : 5 * ((k : ℝ) * (N : ℝ)) ≤
      5 * ((3 * 10^(-8 : ℝ)) * (k : ℝ)^2) :=
    mul_le_mul_of_nonneg_left hmk (by norm_num)
  have hbase : 2 * (k : ℝ)^2 / 30 < (k : ℝ)^2 - ((k : ℝ) + 1)^2 / 4 -
      (2 * (k : ℝ)^2 / 3 + 5 * ((3 * 10^(-8 : ℝ)) * (k : ℝ)^2) +
        2 * ((k : ℝ) / 256) * (k : ℝ)) := by
    have hksq := mul_nonneg hk0 (sub_nonneg.mpr hkR)
    norm_num at hksq ⊢
    nlinarith
  have hleft : 2 * (k : ℝ)^2 / 30 < (k : ℝ)^2 - (m : ℝ)^2 -
      (2 * (k : ℝ)^2 / 3 + 5 * (k : ℝ) * (N : ℝ) +
        2 * ((k : ℝ) / 256) * (k : ℝ)) := by
    calc
      _ < (k : ℝ)^2 - ((k : ℝ) + 1)^2 / 4 -
          (2 * (k : ℝ)^2 / 3 + 5 * ((3 * 10^(-8 : ℝ)) * (k : ℝ)^2) +
            2 * ((k : ℝ) / 256) * (k : ℝ)) := hbase
      _ ≤ (k : ℝ)^2 - (m : ℝ)^2 -
          (2 * (k : ℝ)^2 / 3 + 5 * ((3 * 10^(-8 : ℝ)) * (k : ℝ)^2) +
            2 * ((k : ℝ) / 256) * (k : ℝ)) := by nlinarith [hm_sq]
      _ ≤ _ := by
        have hNk' : 5 * (k : ℝ) * (N : ℝ) ≤
            5 * (3 * 10^(-8 : ℝ) * (k : ℝ)^2) := by nlinarith [hNk]
        gcongr
  have havail_lower : 2 * (k : ℝ)^2 / 30 <
      ∑ j ∈ highLabels k \ used, oddWidth j := by
    rw [hH] at hsum
    linarith
  have havail_upper : (∑ j ∈ highLabels k \ used, oddWidth j) ≤
      2 * (k : ℝ) * ((highLabels k \ used).card : ℝ) := by
    calc
      (∑ j ∈ highLabels k \ used, oddWidth j) ≤
          ∑ _j ∈ highLabels k \ used, 2 * (k : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j < k := (mem_highLabels.mp (Finset.mem_sdiff.mp hj).1).2
        have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
        dsimp [oddWidth]
        linarith
      _ = 2 * (k : ℝ) * ((highLabels k \ used).card : ℝ) := by
        simp [mul_comm]
  by_contra! hcard
  have hnonneg : 0 ≤ 2 * (k : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hcard hnonneg
  linarith

/-- The low band retains more than `k / 30` labels after at most `10N`
of its labels have been used. -/
theorem low_available_count {k N : ℕ} (used : Finset ℕ)
    (hk : 10^9 ≤ k) (hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ))
    (hused : used.card ≤ 10 * N) :
    (k : ℝ) / 30 < ((lowLabels k \ used).card : ℝ) := by
  have hkR : (10^9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hinitial := lowLabels_card_lower_bound (k := k) (by omega)
  have husedreal : ((used ∩ lowLabels k).card : ℝ) ≤ 10 * (N : ℝ) := by
    have hcard : (used ∩ lowLabels k).card ≤ 10 * N :=
      (Finset.card_le_card (Finset.inter_subset_left)).trans hused
    exact_mod_cast hcard
  have hcard : ((lowLabels k \ used).card : ℝ) =
      ((lowLabels k).card : ℝ) - ((used ∩ lowLabels k).card : ℝ) := by
    rw [Finset.card_sdiff, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
  have hN' : 10 * (N : ℝ) ≤ 30 * 10^(-8 : ℝ) * (k : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 10)]
  have hlow : (k : ℝ) / 30 < (k : ℝ) / 24 - 1 - 10 * (N : ℝ) := by
    norm_num at hN' ⊢
    linarith
  rw [hcard]
  linarith


/-- Labels which can occur in the small-set rounding stage.  They remain
below the high labels because of the numerical estimates below. -/
def IsSmallLabel (k N j : ℕ) : Prop :=
  j < k ∧ oddWidth j ≤ 3 * (k : ℝ) / 4 + 24 * (N : ℝ)

/-- Gap estimate for the least unused fitting odd width.  Every skipped
label immediately below that width must already have been used. -/
private lemma min_fitting_oddWidth_loss {k w : ℕ} {used : Finset ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hw : w ∈ Finset.range k \ used) (_hfit : d ≤ oddWidth w)
    (hmin : ∀ u ∈ Finset.range k \ used, u < w → oddWidth u < d) :
    oddWidth w - d ≤ 2 * (used.card : ℝ) + 2 := by
  classical
  have hwk : w < k := Finset.mem_range.mp (Finset.mem_sdiff.mp hw).1
  by_contra! hloss
  have hcardw : used.card < w := by
    by_contra! hle
    have hwcast : (w : ℝ) ≤ (used.card : ℝ) := by exact_mod_cast hle
    dsimp [oddWidth] at hloss
    linarith
  let start := w - (used.card + 1)
  let g : ℕ → ℕ := fun t => start + t
  let lower : Finset ℕ := (Finset.range (used.card + 1)).image g
  have hstart : start + (used.card + 1) = w := by dsimp [start]; omega
  have hginj : Function.Injective g := by
    intro s t hst
    dsimp [g] at hst
    omega
  have hlowercard : lower.card = used.card + 1 := by
    dsimp [lower]
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range]
  have hlowersub : lower ⊆ used := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htlt : t < used.card + 1 := Finset.mem_range.mp ht
    have hgtw : g t < w := by dsimp [g]; omega
    have hgtk : g t < k := hgtw.trans hwk
    have hreal : d < oddWidth (g t) := by
      have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have hstartcast : (w : ℝ) = (start : ℝ) + (used.card : ℝ) + 1 := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) hstart
        push_cast at h
        linarith
      dsimp [g, oddWidth]
      push_cast
      dsimp [oddWidth] at hloss
      linarith
    by_contra hgused
    have hgavail : g t ∈ Finset.range k \ used :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hgtk, hgused⟩
    exact (not_lt_of_ge hreal.le) (hmin (g t) hgavail hgtw)
  have := Finset.card_le_card hlowersub
  rw [hlowercard] at this
  omega


/-- The result of sequential greedy rounding for a finite collection of
small sets.  Labels on distinct sets are distinct and fresh. -/
structure SmallSetAssignment (k N : ℕ) {κ : Type*} [DecidableEq κ]
    (remaining : Finset κ) (used : Finset ℕ) (diameter : κ → ℝ) where
  label : κ → ℕ
  label_small : ∀ i ∈ remaining, IsSmallLabel k N (label i)
  label_fresh : ∀ i ∈ remaining, label i ∉ used
  label_injective : Set.InjOn label remaining
  fits : ∀ i ∈ remaining, diameter i ≤ oddWidth (label i)
  loss_le : ∀ i ∈ remaining, oddWidth (label i) - diameter i ≤ 24 * (N : ℝ)
  loss_sum : (∑ i ∈ remaining, (oddWidth (label i) - diameter i)) ≤
    24 * (remaining.card : ℝ) * (N : ℝ)
  used_card : ((remaining.image label) ∪ used).card ≤ 11 * N

private lemma exists_smallSetAssignment_aux {κ : Type*} [DecidableEq κ]
    (k N : ℕ) (remaining : Finset κ) (used : Finset ℕ) (diameter : κ → ℝ)
    (hk : 10^9 ≤ k) (hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ))
    (hused_range : used ⊆ Finset.range k)
    (hused_small : ∀ j ∈ used, oddWidth j ≤ 3 * (k : ℝ) / 4 + 24 * (N : ℝ))
    (hcard : used.card + remaining.card ≤ 11 * N)
    (hd0 : ∀ i ∈ remaining, 0 ≤ diameter i)
    (hd : ∀ i ∈ remaining, diameter i < 3 * (k : ℝ) / 4) :
    Nonempty (SmallSetAssignment k N remaining used diameter) := by
  classical
  have hkR : (10^9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN24 := mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 24)
  have htop : 3 * (k : ℝ) / 4 + 24 * (N : ℝ) < 2 * (k : ℝ) - 1 := by
    norm_num at hN24
    linarith
  induction remaining using Finset.induction_on generalizing used with
  | empty =>
      refine ⟨{
        label := (fun _ => 0)
        label_small := by simp
        label_fresh := by simp
        label_injective := by simp [Set.InjOn]
        fits := by simp
        loss_le := by simp
        loss_sum := by simp
        used_card := by simpa using hcard }⟩
  | @insert i remaining hi ih =>
      have hid : diameter i < 3 * (k : ℝ) / 4 := hd i (Finset.mem_insert_self i remaining)
      have hknat : 0 < k := by omega
      have htop_mem : k - 1 ∈ Finset.range k \ used := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
        intro hmem
        have hle := hused_small (k - 1) hmem
        have hcast : oddWidth (k - 1) = 2 * (k : ℝ) - 1 := by
          dsimp [oddWidth]
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast
          ring
        rw [hcast] at hle
        linarith
      have htopfit : k - 1 ∈ (Finset.range k \ used).filter
          (fun j => diameter i ≤ oddWidth j) := by
        apply Finset.mem_filter.mpr
        refine ⟨htop_mem, ?_⟩
        have hcast : oddWidth (k - 1) = 2 * (k : ℝ) - 1 := by
          dsimp [oddWidth]
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast
          ring
        rw [hcast]
        linarith
      let fitting := (Finset.range k \ used).filter (fun j => diameter i ≤ oddWidth j)
      have hne : fitting.Nonempty := ⟨k - 1, htopfit⟩
      let w := fitting.min' hne
      have hwfit : w ∈ fitting := Finset.min'_mem _ _
      have hw : w ∈ Finset.range k \ used := (Finset.mem_filter.mp hwfit).1
      have hwfit' : diameter i ≤ oddWidth w := (Finset.mem_filter.mp hwfit).2
      have hmin : ∀ u ∈ Finset.range k \ used, u < w → oddWidth u < diameter i := by
        intro u hu hlt
        by_contra! hufit
        have humem : u ∈ fitting := Finset.mem_filter.mpr ⟨hu, hufit⟩
        exact (not_le_of_gt hlt) (Finset.min'_le fitting u humem)
      have hwloss : oddWidth w - diameter i ≤ 2 * (used.card : ℝ) + 2 :=
        min_fitting_oddWidth_loss (hd0 i (Finset.mem_insert_self i remaining))
          hw hwfit' hmin
      have husedlt : used.card + 1 ≤ 11 * N := by
        rw [Finset.card_insert_of_notMem hi] at hcard
        omega
      have hlossN_nat : 2 * used.card + 2 ≤ 24 * N := by omega
      have hlossN : 2 * (used.card : ℝ) + 2 ≤ 24 * (N : ℝ) := by
        exact_mod_cast hlossN_nat
      have hwsmall : IsSmallLabel k N w := by
        refine ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp hw).1, ?_⟩
        have hwupper : oddWidth w < 3 * (k : ℝ) / 4 + 24 * (N : ℝ) := by linarith
        exact hwupper.le
      have hwused : w ∉ used := (Finset.mem_sdiff.mp hw).2
      have hnext_range : insert w used ⊆ Finset.range k := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (Finset.mem_sdiff.mp hw).1
        · exact hused_range hj
      have hnext_small : ∀ j ∈ insert w used,
          oddWidth j ≤ 3 * (k : ℝ) / 4 + 24 * (N : ℝ) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hwsmall.2
        · exact hused_small j hj
      have hnext_card : (insert w used).card + remaining.card ≤ 11 * N := by
        rw [Finset.card_insert_of_notMem hwused]
        rw [Finset.card_insert_of_notMem hi] at hcard
        omega
      obtain ⟨a⟩ := ih (insert w used) hnext_range hnext_small hnext_card
        (fun j hj => hd0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      let label := Function.update a.label i w
      have hlabel_of_mem {j : κ} (hj : j ∈ remaining) : label j = a.label j := by
        dsimp [label]
        apply Function.update_of_ne
        intro hji
        subst j
        exact hi hj
      have himage : (insert i remaining).image label = insert w (remaining.image a.label) := by
        rw [Finset.image_insert]
        have hu : remaining.image label = remaining.image a.label := by
          apply Finset.image_congr
          intro j hj
          exact hlabel_of_mem hj
        rw [hu]
        simp [label]
      refine ⟨{
        label := label
        label_small := ?_
        label_fresh := ?_
        label_injective := ?_
        fits := ?_
        loss_le := ?_
        loss_sum := ?_
        used_card := ?_ }⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [label] using hwsmall
        · rw [hlabel_of_mem hj]
          exact a.label_small j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [label] using hwused
        · rw [hlabel_of_mem hj]
          exact fun hmem => a.label_fresh j hj (Finset.mem_insert_of_mem hmem)
      · intro x hx y hy hxy
        by_cases hxi : x = i
        · subst x
          by_cases hyi : y = i
          · subst y
            rfl
          · have hyrem : y ∈ remaining := (Finset.mem_insert.mp hy).resolve_left hyi
            have heq : w = a.label y := by
              calc
                w = label i := by simp [label]
                _ = label y := hxy
                _ = a.label y := hlabel_of_mem hyrem
            have hfresh := a.label_fresh y hyrem
            have hm : a.label y ∈ insert w used := by
              rw [← heq]
              exact Finset.mem_insert_self w used
            exact (hfresh hm).elim
        · by_cases hyi : y = i
          · subst y
            have hxrem : x ∈ remaining := (Finset.mem_insert.mp hx).resolve_left hxi
            have heq : a.label x = w := by
              calc
                a.label x = label x := (hlabel_of_mem hxrem).symm
                _ = label i := hxy
                _ = w := by simp [label]
            have hfresh := a.label_fresh x hxrem
            have hm : a.label x ∈ insert w used := by
              rw [heq]
              exact Finset.mem_insert_self w used
            exact (hfresh hm).elim
          · have hxrem : x ∈ remaining := (Finset.mem_insert.mp hx).resolve_left hxi
            have hyrem : y ∈ remaining := (Finset.mem_insert.mp hy).resolve_left hyi
            rw [hlabel_of_mem hxrem, hlabel_of_mem hyrem] at hxy
            exact a.label_injective hxrem hyrem hxy
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [label] using hwfit'
        · rw [hlabel_of_mem hj]
          exact a.fits j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp only [label, Function.update_self]
          exact hwloss.trans hlossN
        · rw [hlabel_of_mem hj]
          exact a.loss_le j hj
      · rw [Finset.sum_insert hi]
        have hsum : (∑ j ∈ remaining, (oddWidth (label j) - diameter j)) =
            ∑ j ∈ remaining, (oddWidth (a.label j) - diameter j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hlabel_of_mem hj]
        rw [hsum]
        have hicurrent : oddWidth (label i) - diameter i ≤ 24 * (N : ℝ) := by
          simp only [label, Function.update_self]
          exact hwloss.trans hlossN
        have hrest := a.loss_sum
        simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        nlinarith
      · have hunion : (insert w (remaining.image a.label)) ∪ used =
            (remaining.image a.label) ∪ insert w used := by
          ext j
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [himage, hunion]
        exact a.used_card

/-- Sequential greedy assignment for at most `N` remaining diameters,
starting with at most `10N` labels already used in the low band. -/
theorem exists_smallSetAssignment {κ : Type*} [DecidableEq κ]
    (k N : ℕ) (remaining : Finset κ) (used : Finset ℕ) (diameter : κ → ℝ)
    (hk : 10^9 ≤ k) (hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ))
    (hused : used ⊆ lowLabels k) (hused_card : used.card ≤ 10 * N)
    (hremaining : remaining.card ≤ N)
    (hd0 : ∀ i ∈ remaining, 0 ≤ diameter i)
    (hd : ∀ i ∈ remaining, diameter i < 3 * (k : ℝ) / 4) :
    Nonempty (SmallSetAssignment k N remaining used diameter) := by
  apply exists_smallSetAssignment_aux k N remaining used diameter hk hN
  · intro j hj
    exact Finset.mem_range.mpr (mem_lowLabels.mp (hused hj)).1
  · intro j hj
    have hu := (mem_lowLabels.mp (hused hj)).2.2
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    linarith
  · omega
  · exact hd0
  · exact hd

/-- The aggregate rounding loss is at most `30N²`. -/
theorem SmallSetAssignment.total_excess_le {κ : Type*} [DecidableEq κ]
    {k N : ℕ} {remaining : Finset κ} {used : Finset ℕ} {diameter : κ → ℝ}
    (a : SmallSetAssignment k N remaining used diameter)
    (hremaining : remaining.card ≤ N) :
    (∑ i ∈ remaining, (oddWidth (a.label i) - diameter i)) ≤ 30 * (N : ℝ)^2 := by
  have hcard : (remaining.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hremaining
  have hc0 : 0 ≤ (remaining.card : ℝ) := Nat.cast_nonneg _
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  nlinarith [a.loss_sum]

end Burning.SweepLabels
