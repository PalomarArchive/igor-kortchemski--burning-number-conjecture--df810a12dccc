module

public import Burning.Widths
public import Mathlib.Tactic

public section

namespace Burning

open Finset
open scoped BigOperators

/-- The geometric data used by one shallow sweep.  The finite index type can be empty. -/
structure ShallowSweepFamily (ι : Type*) [Fintype ι] (H : ℝ) where
  position : ι → ℝ
  height : ι → ℝ
  height_nonneg : ∀ i, 0 ≤ height i
  height_le : ∀ i, height i ≤ H

namespace ShallowSweepFamily

variable {ι : Type*} [Fintype ι] {H : ℝ}
variable (F : ShallowSweepFamily ι H)

/-- The leftmost point of the graft attached at `i`. -/
@[expose] def leftEndpoint (i : ι) : ℝ := F.position i - F.height i

/-- The rightmost point of the graft attached at `i`. -/
@[expose] def rightEndpoint (i : ι) : ℝ := F.position i + F.height i

/-- The grafts whose right endpoints are not covered by a sweep ending at `u`. -/
noncomputable def missed (s : Finset ι) (u : ℝ) : Finset ι := by
  classical
  exact s.filter fun i => u < F.rightEndpoint i

@[simp] theorem mem_missed {s : Finset ι} {u : ℝ} {i : ι} :
    i ∈ F.missed s u ↔ i ∈ s ∧ u < F.rightEndpoint i := by
  classical
  simp [missed]

theorem missed_subset {s : Finset ι} {u : ℝ} : F.missed s u ⊆ s :=
  Finset.filter_subset _ _

/-- The attachments whose grafts straddle the right end of the proposed ball. -/
noncomputable def straddling (s : Finset ι) (u : ℝ) : Finset ι := by
  classical
  exact s.filter fun i => F.leftEndpoint i < u ∧ u < F.rightEndpoint i

@[simp] theorem mem_straddling {s : Finset ι} {u : ℝ} {i : ι} :
    i ∈ F.straddling s u ↔
      i ∈ s ∧ F.leftEndpoint i < u ∧ u < F.rightEndpoint i := by
  classical
  simp [straddling]

/-- The amount contributed by a straddling attachment to the next overlap. -/
def contribution (i : ι) (u : ℝ) : ℝ := u - F.position i + F.height i

/-- The sum used to choose the next allowed width in §5.2. -/
noncomputable def overlapCost (s : Finset ι) (u : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ F.straddling s u, F.contribution i u

/-- The corrected left endpoint.  If there are no missed attachments, this is `u`. -/
noncomputable def correctedEndpoint (s : Finset ι) (u : ℝ) : ℝ := by
  classical
  exact if hs : (F.missed s u).Nonempty then
    min u ((F.missed s u).inf' hs F.leftEndpoint)
  else
    u

@[simp] theorem correctedEndpoint_empty (u : ℝ) :
    F.correctedEndpoint ∅ u = u := by
  classical
  simp [correctedEndpoint, missed]

theorem correctedEndpoint_le (s : Finset ι) (u : ℝ) :
    F.correctedEndpoint s u ≤ u := by
  classical
  rw [correctedEndpoint]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem correctedEndpoint_le_leftEndpoint {s : Finset ι} {u : ℝ} {i : ι}
    (hi : i ∈ F.missed s u) : F.correctedEndpoint s u ≤ F.leftEndpoint i := by
  classical
  have hs : (F.missed s u).Nonempty := ⟨i, hi⟩
  rw [correctedEndpoint, dite_eq_left hs]
  exact (min_le_right _ _).trans (Finset.inf'_le F.leftEndpoint hi)

theorem le_correctedEndpoint {s : Finset ι} {c u : ℝ} (hcu : c ≤ u)
    (hc : ∀ i ∈ s, c ≤ F.leftEndpoint i) : c ≤ F.correctedEndpoint s u := by
  classical
  rw [correctedEndpoint]
  split_ifs with hs
  · exact le_min hcu (Finset.le_inf' hs F.leftEndpoint fun i hi =>
      hc i (F.missed_subset hi))
  · exact hcu

theorem overlap_nonneg (s : Finset ι) (u : ℝ) :
    0 ≤ u - F.correctedEndpoint s u :=
  sub_nonneg.mpr (F.correctedEndpoint_le s u)

theorem overlap_le_two_mul {s : Finset ι} {u : ℝ} (hH : 0 ≤ H) :
    u - F.correctedEndpoint s u ≤ 2 * H := by
  classical
  rw [correctedEndpoint]
  split_ifs with hs
  · by_cases hu : u ≤ (F.missed s u).inf' hs F.leftEndpoint
    · rw [min_eq_left hu]
      linarith
    · have hmu : (F.missed s u).inf' hs F.leftEndpoint < u := lt_of_not_ge hu
      rw [min_eq_right hmu.le]
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs F.leftEndpoint
      have htip := (F.mem_missed.mp hi).2
      rw [heq]
      have hheight := F.height_le i
      dsimp only [leftEndpoint, rightEndpoint] at htip ⊢
      linarith
  · simp only [sub_self]
    linarith

theorem contribution_pos_of_mem_straddling {s : Finset ι} {u : ℝ} {i : ι}
    (hi : i ∈ F.straddling s u) : 0 < F.contribution i u := by
  have hleft := (F.mem_straddling.mp hi).2.1
  dsimp only [contribution, leftEndpoint] at hleft ⊢
  linarith

theorem contribution_lt_two_mul_height_of_mem_straddling {s : Finset ι} {u : ℝ} {i : ι}
    (hi : i ∈ F.straddling s u) : F.contribution i u < 2 * F.height i := by
  have htip := (F.mem_straddling.mp hi).2.2
  dsimp only [contribution, rightEndpoint] at htip ⊢
  linarith

theorem overlapCost_nonneg (s : Finset ι) (u : ℝ) : 0 ≤ F.overlapCost s u := by
  classical
  exact Finset.sum_nonneg fun i hi => (F.contribution_pos_of_mem_straddling hi).le

/-- The selected nonnegative contributions bound the corrected overlap. -/
theorem overlap_le_overlapCost (s : Finset ι) (u : ℝ) :
    u - F.correctedEndpoint s u ≤ F.overlapCost s u := by
  classical
  rw [correctedEndpoint]
  split_ifs with hs
  · by_cases hu : u ≤ (F.missed s u).inf' hs F.leftEndpoint
    · rw [min_eq_left hu, sub_self]
      exact F.overlapCost_nonneg s u
    · have hmu : (F.missed s u).inf' hs F.leftEndpoint < u := lt_of_not_ge hu
      rw [min_eq_right hmu.le]
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs F.leftEndpoint
      have his : i ∈ F.straddling s u := by
        rw [F.mem_straddling]
        refine ⟨(F.mem_missed.mp hi).1, ?_, (F.mem_missed.mp hi).2⟩
        rw [← heq]
        exact hmu
      rw [heq]
      change u - F.leftEndpoint i ≤ ∑ j ∈ F.straddling s u, F.contribution j u
      have hcontrib : u - F.leftEndpoint i = F.contribution i u := by
        dsimp [leftEndpoint, contribution]
        ring
      rw [hcontrib]
      exact Finset.single_le_sum
        (fun j hj => (F.contribution_pos_of_mem_straddling hj).le) his
  · rw [sub_self]
    exact F.overlapCost_nonneg s u

/-- Width is corrected advance plus overlap. -/
theorem width_eq_advance_add_overlap (s : Finset ι) (c w : ℝ) :
    w = (F.correctedEndpoint s (c + w) - c) +
      (c + w - F.correctedEndpoint s (c + w)) := by
  ring

/-- One step removes precisely the missed set and restores the left-endpoint invariant. -/
theorem sweep_step {s : Finset ι} {c w : ℝ} (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hc : ∀ i ∈ s, c ≤ F.leftEndpoint i) :
    let u := c + w
    let c' := F.correctedEndpoint s u
    let s' := F.missed s u
    c ≤ c' ∧ c' ≤ u ∧
      (∀ i ∈ s', c' ≤ F.leftEndpoint i) ∧
      0 ≤ u - c' ∧ u - c' ≤ 2 * H ∧
      u - c' ≤ F.overlapCost s u ∧
      w = (c' - c) + (u - c') := by
  dsimp only
  have hcu : c ≤ c + w := by linarith
  refine ⟨F.le_correctedEndpoint hcu hc, F.correctedEndpoint_le _ _, ?_, ?_,
    F.overlap_le_two_mul hH, F.overlap_le_overlapCost _ _, ?_⟩
  · intro i hi
    exact F.correctedEndpoint_le_leftEndpoint hi
  · exact F.overlap_nonneg _ _
  · ring

end ShallowSweepFamily

/-- A nonempty finite average has a witness no larger than the claimed bound. -/
theorem exists_cost_le_of_sum_le {κ : Type*} (candidates : Finset κ)
    (hcandidates : candidates.Nonempty) (cost : κ → ℝ) (bound : ℝ)
    (hsum : ∑ w ∈ candidates, cost w ≤ candidates.card • bound) :
    ∃ w ∈ candidates, cost w ≤ bound := by
  apply Finset.exists_le_of_sum_le hcandidates
  simpa using hsum

/-- At least `k/30` candidates turn a total-cost estimate into the §5.2 average bound. -/
theorem exists_cost_le_thirty_div_mul_of_sum_le {κ : Type*} {k h : ℝ}
    (candidates : Finset κ) (hcandidates : candidates.Nonempty) (cost : κ → ℝ)
    (hk : 0 < k) (hh : 0 ≤ h) (hcard : k / 30 ≤ candidates.card)
    (hsum : ∑ w ∈ candidates, cost w ≤ h * (h + 2)) :
    ∃ w ∈ candidates, cost w ≤ 30 * h * (h + 2) / k := by
  apply exists_cost_le_of_sum_le candidates hcandidates cost
  have hbound : 0 ≤ h * (h + 2) := mul_nonneg hh (by linarith)
  have hfactor : 1 ≤ (candidates.card : ℝ) * 30 / k := by
    rw [le_div_iff₀ hk]
    nlinarith
  calc
    (∑ w ∈ candidates, cost w) ≤ h * (h + 2) := hsum
    _ ≤ ((candidates.card : ℝ) * 30 / k) * (h * (h + 2)) := by
      exact le_mul_of_one_le_left hbound hfactor
    _ = candidates.card • (30 * h * (h + 2) / k) := by
      simp only [nsmul_eq_mul]
      field_simp

private theorem two_mul_card_sub_one_lt_of_two_separated
    (s : Finset ℝ) (h a : ℝ) (ha : a ∈ s)
    (hmin : ∀ x ∈ s, a ≤ x) (hupper : ∀ x ∈ s, x < 2 * h)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ |x - y|) :
    2 * ((s.card : ℝ) - 1) < 2 * h - a := by
  classical
  induction s using Finset.strongInduction generalizing a with
  | _ s ih =>
    by_cases ht : (s.erase a).Nonempty
    · obtain ⟨b, hbt, hbmin⟩ := (s.erase a).exists_min_image id ht
      have hbs : b ∈ s := Finset.mem_of_mem_erase hbt
      have hba : b ≠ a := (Finset.mem_erase.mp hbt).1
      have hab : a + 2 ≤ b := by
        have habs := hsep a ha b hbs hba.symm
        have hab' : a ≤ b := hmin b hbs
        rw [abs_of_nonpos (by linarith)] at habs
        linarith
      have hrec := ih (s.erase a) (Finset.erase_ssubset ha) b hbt hbmin
        (fun x hx => hupper x (Finset.mem_of_mem_erase hx))
        (fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx)
          y (Finset.mem_of_mem_erase hy))
      have hcardnat : (s.erase a).card + 1 = s.card := by
        have hc := Finset.card_erase_of_mem ha
        have hpos := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hcard : ((s.card : ℝ) - 1) = (s.erase a).card := by
        have hcast : (((s.erase a).card + 1 : ℕ) : ℝ) = s.card :=
          by exact_mod_cast hcardnat
        push_cast at hcast
        linarith
      rw [hcard]
      nlinarith
    · have hse : s.erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hcard : s.card = 1 := by
        have hc := Finset.card_erase_of_mem ha
        have hz : (s.erase a).card = 0 := Finset.card_eq_zero.mpr hse
        have hpos := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
      have hab : a = b := by simpa [hb] using ha
      subst b
      rw [hb]
      simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero]
      exact sub_pos.mpr (hupper a ha)

private theorem sum_le_mul_add_two_of_two_separated
    (s : Finset ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hpos : ∀ x ∈ s, 0 < x) (hupper : ∀ x ∈ s, x < 2 * h)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ |x - y|) :
    (∑ x ∈ s, x) ≤ h * (h + 2) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s h with
  | _ n ih =>
    by_cases hs : s.Nonempty
    swap
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simpa using mul_nonneg hh (by linarith)
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image id hs
    have hapos : 0 < a := hpos a ha
    have haupper : a < 2 * h := hupper a ha
    let t := s.erase a
    let shifted := t.image fun x => x - a
    have hinj : Function.Injective (fun x : ℝ => x - a) := by
      intro x y hxy
      dsimp at hxy
      linarith
    have hcardshifted : shifted.card = t.card := by
      dsimp only [shifted]
      exact Finset.card_image_of_injective t hinj
    have hcardlt : shifted.card < n := by
      rw [hcardshifted, ← hn]
      exact Finset.card_erase_lt_of_mem ha
    have hh' : 0 ≤ h - a / 2 := by linarith
    have hshiftpos : ∀ x ∈ shifted, 0 < x := by
      intro y hy
      obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hy
      have hxs : x ∈ s := Finset.mem_of_mem_erase hxt
      have hxa : x ≠ a := (Finset.mem_erase.mp hxt).1
      have hax : a < x := (hmin x hxs).lt_of_ne (Ne.symm hxa)
      linarith
    have hshiftupper : ∀ x ∈ shifted, x < 2 * (h - a / 2) := by
      intro y hy
      obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hy
      have hx := hupper x (Finset.mem_of_mem_erase hxt)
      linarith
    have hshiftsep : ∀ x ∈ shifted, ∀ y ∈ shifted, x ≠ y → 2 ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨x', hxt, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hyt, rfl⟩ := Finset.mem_image.mp hy
      have hxy' : x' ≠ y' := by
        intro heq
        subst y'
        exact hxy rfl
      have hrec := hsep x' (Finset.mem_of_mem_erase hxt)
        y' (Finset.mem_of_mem_erase hyt) hxy'
      convert hrec using 1; ring_nf
    have hrec := ih shifted.card hcardlt shifted (h - a / 2) hh'
      hshiftpos hshiftupper hshiftsep rfl
    have hcardbound := two_mul_card_sub_one_lt_of_two_separated
      s h a ha hmin hupper hsep
    have hcardle : (s.card : ℝ) ≤ h - a / 2 + 1 := by
      nlinarith
    have hscale : (s.card : ℝ) * a ≤ (h - a / 2 + 1) * a :=
      mul_le_mul_of_nonneg_right hcardle hapos.le
    have hsumshift : (∑ y ∈ shifted, y) =
        (∑ x ∈ t, x) - (t.card : ℝ) * a := by
      dsimp only [shifted]
      rw [Finset.sum_image hinj.injOn]
      rw [Finset.sum_sub_distrib]
      simp [nsmul_eq_mul]
    have hcardnat : t.card + 1 = s.card := by
      have hc := Finset.card_erase_of_mem ha
      have hspos := Finset.card_pos.mpr ⟨a, ha⟩
      dsimp only [t]
      omega
    have hsum : (∑ x ∈ s, x) =
        (s.card : ℝ) * a + ∑ y ∈ shifted, y := by
      rw [hsumshift]
      have hse : (∑ x ∈ s, x) = a + ∑ x ∈ t, x := by
        dsimp only [t]
        exact (Finset.add_sum_erase s (fun x => x) ha).symm
      rw [hse]
      have hcast : (((t.card + 1 : ℕ) : ℝ)) = s.card := by
        exact_mod_cast hcardnat
      push_cast at hcast
      nlinarith
    rw [hsum]
    calc
      (s.card : ℝ) * a + ∑ y ∈ shifted, y ≤
          (h - a / 2 + 1) * a + (h - a / 2) * (h - a / 2 + 2) :=
        add_le_add hscale hrec
      _ ≤ h * (h + 2) := by nlinarith [sq_nonneg a]

namespace SweepOverlap

/-- The real width associated with label `j` in §5.2. -/
@[expose] def oddWidth (j : ℕ) : ℝ := 2 * (j : ℝ) + 1

theorem two_le_abs_oddWidth_sub {j l : ℕ} (hjl : j ≠ l) :
    2 ≤ |oddWidth j - oddWidth l| := by
  rcases lt_or_gt_of_ne hjl with hlt | hlt
  · have hnat : j + 1 ≤ l := hlt
    have hgap : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hnat
    rw [abs_of_nonpos]
    · dsimp only [oddWidth]
      linarith
    · dsimp only [oddWidth]
      linarith
  · have hnat : l + 1 ≤ j := hlt
    have hgap : (l : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hnat
    rw [abs_of_nonneg]
    · dsimp only [oddWidth]
      linarith
    · dsimp only [oddWidth]
      linarith

/-- One attachment's contribution for a candidate width, zero outside the straddling test. -/
@[expose] noncomputable def candidateContribution (c x h w : ℝ) : ℝ := by
  classical
  exact if x - h < c + w ∧ c + w < x + h then c + w - x + h else 0

/-- The discrete two-spacing estimate for one attachment and candidate odd widths. -/
theorem sum_oddWidth_candidateContribution_le (c x h : ℝ) (labels : Finset ℕ)
    (hh : 0 ≤ h) :
    (∑ j ∈ labels, candidateContribution c x h (oddWidth j)) ≤ h * (h + 2) := by
  classical
  let active := labels.filter fun j => x - h < c + oddWidth j ∧ c + oddWidth j < x + h
  let value (j : ℕ) := c + oddWidth j - x + h
  let values := active.image value
  have hvinj : Function.Injective value := by
    intro j l hjl
    have hodd : oddWidth j = oddWidth l := by
      dsimp only [value] at hjl
      linarith
    have hreal : (j : ℝ) = (l : ℝ) := by
      dsimp only [oddWidth] at hodd
      linarith
    exact_mod_cast hreal
  have hsum : (∑ j ∈ labels, candidateContribution c x h (oddWidth j)) =
      ∑ y ∈ values, y := by
    dsimp only [values]
    rw [Finset.sum_image hvinj.injOn]
    simp only [candidateContribution]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    rfl
  rw [hsum]
  apply sum_le_mul_add_two_of_two_separated values h hh
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjactive := (Finset.mem_filter.mp hj).2
    dsimp only [value]
    linarith
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjactive := (Finset.mem_filter.mp hj).2
    dsimp only [value]
    linarith
  · intro y hy z hz hyz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    have hjl : j ≠ l := by
      intro heq
      subst l
      exact hyz rfl
    have hsep := two_le_abs_oddWidth_sub hjl
    dsimp only [value]
    convert hsep using 1
    ring_nf

/-- The spacing and average inequalities together give a suitable candidate odd width. -/
theorem exists_oddWidth_candidateContribution_le {k h c x : ℝ} (labels : Finset ℕ)
    (hlabels : labels.Nonempty) (hk : 0 < k) (hh : 0 ≤ h)
    (hcard : k / 30 ≤ labels.card) :
    ∃ j ∈ labels, candidateContribution c x h (oddWidth j) ≤ 30 * h * (h + 2) / k := by
  apply exists_cost_le_thirty_div_mul_of_sum_le labels hlabels
    (fun j => candidateContribution c x h (oddWidth j)) hk hh hcard
  exact sum_oddWidth_candidateContribution_le c x h labels hh

end SweepOverlap

namespace ShallowSweepFamily

open SweepOverlap

variable {ι : Type*} [Fintype ι] {H : ℝ} (F : ShallowSweepFamily ι H)

theorem overlapCost_eq_sum_contribution (s : Finset ι) (c : ℝ) (j : ℕ) :
    F.overlapCost s (c + oddWidth j) =
      ∑ i ∈ s, candidateContribution c (F.position i) (F.height i) (oddWidth j) := by
  classical
  unfold overlapCost straddling
  rw [Finset.sum_filter]
  rfl

end ShallowSweepFamily

end Burning
