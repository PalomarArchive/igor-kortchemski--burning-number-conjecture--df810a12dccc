/-
Arithmetic of the unused odd widths in §§5.4–5.5.
The allocation theorem is deliberately independent of trees and walks: walks
are just indices carrying nonnegative real lengths.
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Burning.WalkBudgets

/-- The odd labels `1, 3, ..., 2q - 1`. -/
def oddLabels (q : ℕ) : Finset ℕ := (Finset.range q).image fun r => 2 * r + 1

/-- The real sum of a finite set of natural-number widths. -/
def widthSum (available : Finset ℕ) : ℝ := ∑ w ∈ available, (w : ℝ)

/-- The sum of the lengths indexed by a finite set of remaining walks. -/
def lengthSum {κ : Type*} (remaining : Finset κ) (length : κ → ℝ) : ℝ :=
  ∑ i ∈ remaining, length i

/-- Width assigned to one walk. Each odd label is assigned to at most one walk. -/
def assignedWidth {κ : Type*} [DecidableEq κ] (available : Finset ℕ)
    (assignment : ℕ → Option κ) (i : κ) : ℝ :=
  ∑ w ∈ available, if assignment w = some i then (w : ℝ) else 0

private theorem assignedWidth_update {κ : Type*} [DecidableEq κ]
    (available : Finset ℕ) (assignment : ℕ → Option κ) (M : ℕ) (hM : M ∈ available)
    (i j : κ) :
    assignedWidth available (fun w => if w = M then some i else assignment w) j =
      (if i = j then (M : ℝ) else 0) + assignedWidth (available.erase M) assignment j := by
  classical
  unfold assignedWidth
  rw [← available.sum_erase_add _ hM]
  have hsum :
      (∑ w ∈ available.erase M,
        if (if w = M then some i else assignment w) = some j then (w : ℝ) else 0) =
        ∑ w ∈ available.erase M, if assignment w = some j then (w : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro w hw
    have hwM : w ≠ M := (Finset.mem_erase.mp hw).1
    simp [hwM]
  rw [hsum]
  by_cases hij : i = j <;> simp [hij, add_comm]

private theorem widthSum_erase (available : Finset ℕ) {M : ℕ} (hM : M ∈ available) :
    widthSum (available.erase M) + M = widthSum available := by
  exact available.sum_erase_add _ hM

private theorem lengthSum_erase {κ : Type*} [DecidableEq κ] (remaining : Finset κ)
    (length : κ → ℝ) {i : κ} (hi : i ∈ remaining) :
    lengthSum (remaining.erase i) length + length i = lengthSum remaining length := by
  exact remaining.sum_erase_add _ hi

private theorem lengthSum_update {κ : Type*} [DecidableEq κ] (remaining : Finset κ)
    (length : κ → ℝ) {i : κ} (hi : i ∈ remaining) (x : ℝ) :
    lengthSum remaining (fun j => if j = i then length i - x else length j) + x =
      lengthSum remaining length := by
  unfold lengthSum
  rw [← remaining.sum_erase_add _ hi]
  have hsum :
      (∑ j ∈ remaining.erase i, if j = i then length i - x else length j) =
        ∑ j ∈ remaining.erase i, length j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]
  rw [hsum]
  simp only [ite_true]
  calc
    _ = (∑ j ∈ remaining.erase i, length j) + length i := by ring
    _ = _ := remaining.sum_erase_add (fun j => length j) hi

/-- The sum of the first `q` odd labels is `q^2`. -/
theorem sum_oddLabels (q : ℕ) : widthSum (oddLabels q) = (q : ℝ)^2 := by
  classical
  induction q with
  | zero => simp [widthSum, oddLabels]
  | succ q ih =>
    rw [show oddLabels (q + 1) = insert (2 * q + 1) (oddLabels q) by
      ext w
      simp only [oddLabels, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
        Nat.lt_succ_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩
        by_cases hrq : r = q
        · left; simp [hrq]
        · right; exact ⟨r, by omega, rfl⟩
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact ⟨q, le_rfl, rfl⟩
        · exact ⟨r, Nat.le_of_lt hr, rfl⟩]
    have hnot : 2 * q + 1 ∉ oddLabels q := by
      simp only [oddLabels, Finset.mem_image, Finset.mem_range]
      rintro ⟨r, hr, heq⟩
      omega
    rw [widthSum, Finset.sum_insert hnot]
    change (2 * q + 1 : ℕ) + widthSum (oddLabels q) = ((q + 1 : ℕ) : ℝ)^2
    rw [ih]
    push_cast
    ring

private theorem min_fitting_loss {q h w : ℕ} {available fullUsed : Finset ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hw : w ∈ available)
    (hmin : ∀ u ∈ available, u < w → (u : ℝ) < a)
    (hsubset : available ∪ fullUsed ⊆ oddLabels q)
    (horder : ∀ y ∈ fullUsed, ∀ z ∈ available, z < y)
    (hholes : (oddLabels q \ (available ∪ fullUsed)).card ≤ h) :
    (w : ℝ) - a ≤ 2 * (h : ℝ) + 2 := by
  classical
  have hwU : w ∈ oddLabels q := hsubset (Finset.mem_union_left _ hw)
  obtain ⟨r, hrq, hrw⟩ := Finset.mem_image.mp (show w ∈ (Finset.range q).image
    (fun r => 2 * r + 1) by simpa only [oddLabels] using hwU)
  have hrwcast : (w : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hrw.symm
  by_contra! hloss
  have har : a < (w : ℝ) - (2 * (h : ℝ) + 2) := by linarith
  have hhr : h < r := by
    by_contra! hrl
    have hrl' : (r : ℝ) ≤ (h : ℝ) := by exact_mod_cast hrl
    linarith
  let start := r - (h + 1)
  let g : ℕ → ℕ := fun t => 2 * (start + t) + 1
  let lower : Finset ℕ := (Finset.range (h + 1)).image g
  have hstart : start + (h + 1) = r := by dsimp [start]; omega
  have hrwstart : (w : ℝ) = 2 * ((start : ℝ) + (h : ℝ) + 1) + 1 := by
    have hstartcast : ((r : ℕ) : ℝ) = (start : ℝ) + ((h + 1 : ℕ) : ℝ) := by
      exact_mod_cast hstart.symm
    push_cast at hstartcast
    linarith
  have hginj : Function.Injective g := by
    intro s t hst
    dsimp [g] at hst
    omega
  have hlowercard : lower.card = h + 1 := by
    dsimp [lower]
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range]
  have hlowersub : lower ⊆ oddLabels q \ (available ∪ fullUsed) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htlt : t < h + 1 := Finset.mem_range.mp ht
    have hgtr : start + t < r := by omega
    have hgtw : g t < w := by dsimp [g]; omega
    have hgtU : g t ∈ oddLabels q := by
      apply Finset.mem_image.mpr
      refine ⟨start + t, Finset.mem_range.mpr ?_, rfl⟩
      exact hgtr.trans (Finset.mem_range.mp hrq)
    have hreal : a < (g t : ℝ) := by
      have hge : (w : ℝ) - (2 * (h : ℝ) + 2) ≤ (g t : ℝ) := by
        dsimp [g]
        push_cast
        have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
        rw [hrwstart]
        ring_nf
        linarith
      exact har.trans_le hge
    have hgta : g t ∉ available := by
      intro hgt
      exact (not_lt_of_ge hreal.le) (hmin _ hgt hgtw)
    have hgtfull : g t ∉ fullUsed := by
      intro hgt
      have := horder _ hgt _ hw
      omega
    exact Finset.mem_sdiff.mpr ⟨hgtU, by simp [hgta, hgtfull]⟩
  have := (Finset.card_le_card hlowersub).trans hholes
  rw [hlowercard] at this
  omega


private theorem exists_allocation_aux {κ : Type*} [DecidableEq κ] (q h : ℕ)
    (available fullUsed : Finset ℕ) (remaining : Finset κ) (length : κ → ℝ)
    (hsubset : available ∪ fullUsed ⊆ oddLabels q)
    (hdisjoint : Disjoint available fullUsed)
    (horder : ∀ y ∈ fullUsed, ∀ z ∈ available, z < y)
    (hholes : (oddLabels q \ (available ∪ fullUsed)).card ≤ h)
    (hlength : ∀ i ∈ remaining, 0 ≤ length i)
    (hslack : 2 * (remaining.card : ℝ) * ((h : ℝ) + remaining.card + 1) ≤
      widthSum available - lengthSum remaining length) :
    ∃ assignment : ℕ → Option κ, ∀ i ∈ remaining,
      length i ≤ assignedWidth available assignment i := by
  classical
  induction hn : available.card using Nat.strong_induction_on
    generalizing q h available fullUsed remaining length with
  | _ n ih =>
    by_cases hremaining : remaining.Nonempty
    swap
    · refine ⟨fun _ => none, ?_⟩
      intro i hi
      exact (hremaining ⟨i, hi⟩).elim
    by_cases havailable : available.Nonempty
    swap
    · have hcardpos : 0 < remaining.card := Finset.card_pos.mpr hremaining
      have hcardpos' : (0 : ℝ) < remaining.card := by exact_mod_cast hcardpos
      have hlen : 0 ≤ lengthSum remaining length := by
        apply Finset.sum_nonneg
        intro i hi
        exact hlength i hi
      have hzero : widthSum available = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp havailable]
        simp [widthSum]
      have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      nlinarith
    let M := available.max' havailable
    have hM : M ∈ available := Finset.max'_mem _ _
    have hMfull : M ∉ fullUsed := by
      intro hMf
      exact Finset.disjoint_left.mp hdisjoint hM hMf
    by_cases hfull : ∃ i ∈ remaining, (M : ℝ) ≤ length i
    · obtain ⟨i, hi, hMi⟩ := hfull
      let reduced : κ → ℝ := fun j => if j = i then length i - M else length j
      have hunion : available.erase M ∪ insert M fullUsed = available ∪ fullUsed := by
        ext x
        by_cases hx : x = M <;> simp [hx, hM, hMfull]
      have hsubset' : available.erase M ∪ insert M fullUsed ⊆ oddLabels q := by
        rw [hunion]
        exact hsubset
      have hdisjoint' : Disjoint (available.erase M) (insert M fullUsed) := by
        apply Finset.disjoint_left.mpr
        intro x hxa hxf
        have hxM : x ≠ M := (Finset.mem_erase.mp hxa).1
        rcases Finset.mem_insert.mp hxf with rfl | hxf
        · exact hxM rfl
        · exact Finset.disjoint_left.mp hdisjoint (Finset.mem_of_mem_erase hxa) hxf
      have horder' : ∀ y ∈ insert M fullUsed, ∀ z ∈ available.erase M, z < y := by
        intro y hy z hz
        rcases Finset.mem_insert.mp hy with rfl | hy
        · have hle : z ≤ M := available.le_max' z (Finset.mem_of_mem_erase hz)
          exact lt_of_le_of_ne hle (Finset.mem_erase.mp hz).1
        · exact horder y hy z (Finset.mem_of_mem_erase hz)
      have hholes' : (oddLabels q \ (available.erase M ∪ insert M fullUsed)).card ≤ h := by
        rw [hunion]
        exact hholes
      have hlength' : ∀ j ∈ remaining, 0 ≤ reduced j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          simp only [reduced, ite_true]
          linarith
        · simp only [reduced, hji, ite_false]
          exact hlength j hj
      have hwidth := widthSum_erase available hM
      have hlengthsum := lengthSum_update remaining length hi (M : ℝ)
      have hslack' : 2 * (remaining.card : ℝ) * ((h : ℝ) + remaining.card + 1) ≤
          widthSum (available.erase M) - lengthSum remaining reduced := by
        dsimp only [reduced] at hlengthsum ⊢
        linarith
      have hcardlt : (available.erase M).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hM
      obtain ⟨assignment, hcover⟩ := ih (available.erase M).card hcardlt q h
        (available.erase M) (insert M fullUsed) remaining reduced hsubset' hdisjoint'
        horder' hholes' hlength' hslack' rfl
      let newAssignment : ℕ → Option κ := fun w =>
        if w = M then some i else assignment w
      refine ⟨newAssignment, ?_⟩
      intro j hj
      have hupdate := assignedWidth_update available assignment M hM i j
      dsimp only [newAssignment]
      rw [hupdate]
      by_cases hji : i = j
      · subst j
        simp only [ite_true]
        have hrec := hcover i hi
        dsimp only [reduced] at hrec
        simp only [ite_true] at hrec
        linarith
      · have hji' : j ≠ i := Ne.symm hji
        simp [hji]
        simpa only [reduced, hji', ite_false] using hcover j hj
    · push Not at hfull
      obtain ⟨i, hi⟩ := hremaining
      let fitting : Finset ℕ := available.filter fun w : ℕ => length i ≤ (w : ℝ)
      have hMfit : M ∈ fitting := by
        apply Finset.mem_filter.mpr
        exact ⟨hM, (hfull i hi).le⟩
      have hfitting : fitting.Nonempty := ⟨M, hMfit⟩
      let w := fitting.min' hfitting
      have hwfit : w ∈ fitting := Finset.min'_mem _ _
      have hw : w ∈ available := (Finset.mem_filter.mp hwfit).1
      have hwa : length i ≤ (w : ℝ) := (Finset.mem_filter.mp hwfit).2
      have hwfull : w ∉ fullUsed := by
        intro hwf
        exact Finset.disjoint_left.mp hdisjoint hw hwf
      have hmin : ∀ u ∈ available, u < w → (u : ℝ) < length i := by
        intro u hu huw
        by_contra! hua
        have hufit : u ∈ fitting := Finset.mem_filter.mpr ⟨hu, hua⟩
        have hle : w ≤ u := Finset.min'_le fitting u hufit
        omega
      have hloss : (w : ℝ) - length i ≤ 2 * (h : ℝ) + 2 :=
        min_fitting_loss (w := w) (available := available) (fullUsed := fullUsed)
          (hlength i hi) hw hmin hsubset horder hholes
      have hunion : available.erase w ∪ fullUsed ⊆ available ∪ fullUsed := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxa | hxf
        · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxa)
        · exact Finset.mem_union_right _ hxf
      have hsubset' : available.erase w ∪ fullUsed ⊆ oddLabels q := hunion.trans hsubset
      have hdisjoint' : Disjoint (available.erase w) fullUsed :=
        hdisjoint.mono_left (Finset.erase_subset _ _)
      have horder' : ∀ y ∈ fullUsed, ∀ z ∈ available.erase w, z < y := by
        intro y hy z hz
        exact horder y hy z (Finset.mem_of_mem_erase hz)
      have hwU : w ∈ oddLabels q := hsubset (Finset.mem_union_left _ hw)
      have hmissing : oddLabels q \ (available.erase w ∪ fullUsed) =
          insert w (oddLabels q \ (available ∪ fullUsed)) := by
        ext x
        by_cases hxw : x = w
        · subst x
          simp [hwU, hw, hwfull]
        · simp [hxw]
      have hholes' : (oddLabels q \ (available.erase w ∪ fullUsed)).card ≤ h + 1 := by
        rw [hmissing]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hholes 1)
      have hlength' : ∀ j ∈ remaining.erase i, 0 ≤ length j := by
        intro j hj
        exact hlength j (Finset.mem_of_mem_erase hj)
      have hwidth := widthSum_erase available hw
      have hlengthsum := lengthSum_erase remaining length hi
      have hcardnat : (remaining.erase i).card + 1 = remaining.card := by
        have hc := Finset.card_erase_of_mem hi
        have hp := Finset.card_pos.mpr (show remaining.Nonempty from ⟨i, hi⟩)
        omega
      have hcard : ((remaining.erase i).card : ℝ) + 1 = (remaining.card : ℝ) := by
        exact_mod_cast hcardnat
      have hslack' : 2 * ((remaining.erase i).card : ℝ) *
          (((h + 1 : ℕ) : ℝ) + (remaining.erase i).card + 1) ≤
          widthSum (available.erase w) - lengthSum (remaining.erase i) length := by
        push_cast
        nlinarith
      have hcardlt : (available.erase w).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hw
      obtain ⟨assignment, hcover⟩ := ih (available.erase w).card hcardlt q (h + 1)
        (available.erase w) fullUsed (remaining.erase i) length hsubset' hdisjoint'
        horder' hholes' hlength' hslack' rfl
      let newAssignment : ℕ → Option κ := fun u =>
        if u = w then some i else assignment u
      refine ⟨newAssignment, ?_⟩
      intro j hj
      have hupdate := assignedWidth_update available assignment w hw i j
      change length j ≤ assignedWidth available newAssignment j
      dsimp only [newAssignment]
      rw [hupdate]
      by_cases hji : i = j
      · subst j
        simp only [ite_true]
        have hnonnegative : 0 ≤ assignedWidth (available.erase w) assignment i := by
          apply Finset.sum_nonneg
          intro u hu
          by_cases hui : assignment u = some i <;> simp [hui]
        linarith
      · have hji' : j ≠ i := Ne.symm hji
        simp [hji]
        exact hcover j (Finset.mem_erase.mpr ⟨hji', hj⟩)

/-- Greedy allocation of the unused low widths from §5.5. At most `11n`
initial holes and aggregate slack `30n^2` suffice for `n` nonnegative
remaining lengths. A label is assigned in full to at most one walk. -/
theorem exists_odd_width_allocation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ℕ) (available : Finset ℕ) (length : κ → ℝ)
    (hsubset : available ⊆ oddLabels q)
    (hholes : (oddLabels q \ available).card ≤ 11 * Fintype.card κ)
    (hlength : ∀ i, 0 ≤ length i)
    (hslack : 30 * (Fintype.card κ : ℝ)^2 ≤ widthSum available - lengthSum Finset.univ length) :
    ∃ assignment : ℕ → Option κ, ∀ i, length i ≤ assignedWidth available assignment i := by
  classical
  suffices ∃ assignment : ℕ → Option κ, ∀ i ∈ Finset.univ,
      length i ≤ assignedWidth available assignment i by
    obtain ⟨assignment, hcover⟩ := this
    exact ⟨assignment, fun i => hcover i (Finset.mem_univ i)⟩
  apply exists_allocation_aux q (11 * Fintype.card κ) available ∅ Finset.univ length
  · simpa using hsubset
  · exact Finset.disjoint_empty_right available
  · simp
  · simpa using hholes
  · intro i hi
    exact hlength i
  · have hcard : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    by_cases hzero : Fintype.card κ = 0
    · simp [hzero] at hslack ⊢
      exact hslack
    · have hone : (1 : ℝ) ≤ Fintype.card κ := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
      have hproduct : 0 ≤ (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) :=
        mul_nonneg hcard (sub_nonneg.mpr hone)
      simp only [Finset.card_univ]
      push_cast
      calc
        2 * (Fintype.card κ : ℝ) * (11 * (Fintype.card κ : ℝ) +
            (Fintype.card κ : ℝ) + 1) =
            24 * (Fintype.card κ : ℝ)^2 + 2 * Fintype.card κ := by ring
        _ ≤ 30 * (Fintype.card κ : ℝ)^2 := by nlinarith
        _ ≤ widthSum available - lengthSum Finset.univ length := hslack

end Burning.WalkBudgets
