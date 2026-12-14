module

public import Burning.SweepOverlap

public section

namespace Burning
namespace SweepMultiplicity

open Finset
open scoped BigOperators

/-- An attachment can straddle a step for at least one width in the candidate band. -/
@[expose] def Possible (c x h wMin wMax : ℝ) : Prop :=
  ∃ w : ℝ, wMin ≤ w ∧ w ≤ wMax ∧ x - h < c + w ∧ c + w < x + h

/-- The average-cost allowance for one attachment at one step. -/
@[expose] noncomputable def averageBound (k h : ℝ) : ℝ := 30 * h * (h + 2) / k

/-- Charge the allowance exactly when some candidate in the band can straddle. -/
@[expose] noncomputable def possibleCharge (k c x h wMin wMax : ℝ) : ℝ := by
  classical
  exact if Possible c x h wMin wMax then averageBound k h else 0

theorem averageBound_nonneg {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    0 ≤ averageBound k h := by
  unfold averageBound
  positivity

theorem possibleCharge_nonneg {k c x h wMin wMax : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) : 0 ≤ possibleCharge k c x h wMin wMax := by
  classical
  by_cases hp : Possible c x h wMin wMax
  · simp [possibleCharge, hp, averageBound_nonneg hk hh]
  · simp [possibleCharge, hp]

/-- A selected odd-width contribution that obeys the §5.2 average estimate is
bounded by its possible-step charge. -/
theorem candidateContribution_le_possibleCharge {k c x h w wMin wMax : ℝ}
    (hwMin : wMin ≤ w) (hwMax : w ≤ wMax)
    (haverage : SweepOverlap.candidateContribution c x h w ≤ averageBound k h) :
    SweepOverlap.candidateContribution c x h w ≤ possibleCharge k c x h wMin wMax := by
  classical
  by_cases hp : Possible c x h wMin wMax
  · simpa [possibleCharge, hp] using haverage
  · have hnot : ¬ (x - h < c + w ∧ c + w < x + h) := by
      intro hstraddle
      exact hp ⟨w, hwMin, hwMax, hstraddle⟩
    simp [possibleCharge, hp, SweepOverlap.candidateContribution, hnot]

/-- The recorded steps at which an attachment is possible. -/
noncomputable def active {κ : Type*} (steps : Finset κ) (start : κ → ℝ)
    (x h : ℝ) (wMin wMax : κ → ℝ) : Finset κ := by
  classical
  exact steps.filter fun a => Possible (start a) x h (wMin a) (wMax a)

@[simp] theorem mem_active {κ : Type*} {steps : Finset κ} {start : κ → ℝ}
    {x h : ℝ} {wMin wMax : κ → ℝ} {a : κ} :
    a ∈ active steps start x h wMin wMax ↔
      a ∈ steps ∧ Possible (start a) x h (wMin a) (wMax a) := by
  classical
  simp [active]

/-- The possible starts for one attachment form an interval of width `< band width + 2H`. -/
theorem abs_start_sub_start_lt_of_possible {c₁ c₂ x h H wMin wMax : ℝ}
    (h₁ : Possible c₁ x h wMin wMax) (h₂ : Possible c₂ x h wMin wMax)
    (hh : h ≤ H) :
    |c₁ - c₂| < (wMax - wMin) + 2 * H := by
  obtain ⟨w₁, hw₁lo, hw₁hi, hx₁lo, hx₁hi⟩ := h₁
  obtain ⟨w₂, hw₂lo, hw₂hi, hx₂lo, hx₂hi⟩ := h₂
  rw [abs_lt]
  constructor <;> linarith

private theorem card_le_two_of_separation {κ : Type*}
    (s : Finset κ) (start : κ → ℝ) (gap span : ℝ)
    (hspan : span < 2 * gap)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → gap ≤ |start a - start b|)
    (hdiam : ∀ a ∈ s, ∀ b ∈ s, |start a - start b| ≤ span) :
    s.card ≤ 2 := by
  classical
  by_contra hcard
  have hthree : 2 < s.card := Nat.lt_of_not_ge hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hthree
  have habsep := hsep a ha b hb hab
  have hacsep := hsep a ha c hc hac
  have hbcsep := hsep b hb c hc hbc
  have habdiam := hdiam a ha b hb
  have hacdiam := hdiam a ha c hc
  have hbcdiam := hdiam b hb c hc
  rcases abs_cases (start a - start b) with ⟨hababs, _⟩ | ⟨hababs, _⟩ <;>
    rcases abs_cases (start a - start c) with ⟨hacabs, _⟩ | ⟨hacabs, _⟩ <;>
    rcases abs_cases (start b - start c) with ⟨hbcabs, _⟩ | ⟨hbcabs, _⟩ <;>
    rw [hababs] at habsep habdiam <;>
    rw [hacabs] at hacsep hacdiam <;>
    rw [hbcabs] at hbcsep hbcdiam <;>
    linarith

/-- Starts separated by `k-2H` in an interval of diameter at most `k+2H`
support at most two high-sweep steps. -/
theorem high_active_card_le_two {κ : Type*}
    (steps : Finset κ) (start : κ → ℝ) (k H x h : ℝ)
    (hkH : 6 * H < k) (hh : h ≤ H)
    (hsep : ∀ a ∈ steps, ∀ b ∈ steps, a ≠ b →
      k - 2 * H ≤ |start a - start b|) :
    (active steps start x h (fun _ => k) (fun _ => 2 * k)).card ≤ 2 := by
  classical
  apply card_le_two_of_separation _ _ (k - 2 * H) (k + 2 * H) (by linarith)
  · intro a ha b hb hab
    exact hsep a (mem_active.mp ha).1 b (mem_active.mp hb).1 hab
  · intro a ha b hb
    have hh' := abs_start_sub_start_lt_of_possible (mem_active.mp ha).2 (mem_active.mp hb).2 hh
    linarith

/-- A low-sweep attachment is possible at most once. -/
theorem low_active_card_le_one {κ : Type*}
    (steps : Finset κ) (start : κ → ℝ) (k H x h : ℝ)
    (hh : h ≤ H) (hgap : k / 4 + 2 * H < k / 2 - 2 * H)
    (hsep : ∀ a ∈ steps, ∀ b ∈ steps, a ≠ b →
      k / 2 - 2 * H ≤ |start a - start b|) :
    (active steps start x h (fun _ => k / 2) (fun _ => 3 * k / 4)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have hstartsep := hsep a (mem_active.mp ha).1
    b (mem_active.mp hb).1 hab
  have hpossible := abs_start_sub_start_lt_of_possible
    (mem_active.mp ha).2 (mem_active.mp hb).2 hh
  linarith

private theorem possibleCharge_sum_eq {κ : Type*}
    (steps : Finset κ) (start : κ → ℝ) (wMin wMax : κ → ℝ)
    (k x h : ℝ) :
    (∑ a ∈ steps, possibleCharge k (start a) x h (wMin a) (wMax a)) =
      ((active steps start x h wMin wMax).card : ℝ) *
        averageBound k h := by
  classical
  simp only [possibleCharge]
  rw [← Finset.sum_filter]
  simp [active, nsmul_eq_mul]

private theorem averageBound_le_energy {k h H g : ℝ}
    (hk : 0 < k) (hh0 : 0 ≤ h) (hhH : h ≤ H) (hhg : h ≤ g) :
    averageBound k h ≤ (30 * (H + 2) / k) * g := by
  have hg0 : 0 ≤ g := hh0.trans hhg
  have hmul : h * h ≤ g * H := by
    exact mul_le_mul hhg hhH hh0 hg0
  have hquad : h * (h + 2) ≤ g * (H + 2) := by
    nlinarith
  unfold averageBound
  calc
    30 * h * (h + 2) / k = (30 / k) * (h * (h + 2)) := by ring
    _ ≤ (30 / k) * (g * (H + 2)) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = (30 * (H + 2) / k) * g := by ring

private theorem possibleCharge_sum_le_energy {κ : Type*}
    (steps : Finset κ) (start : κ → ℝ) (wMin wMax : κ → ℝ)
    (k x h H g : ℝ) (m : ℕ)
    (hk : 0 < k) (hh0 : 0 ≤ h) (hhH : h ≤ H) (hhg : h ≤ g)
    (hm : (active steps start x h wMin wMax).card ≤ m) :
    (∑ a ∈ steps, possibleCharge k (start a) x h (wMin a) (wMax a)) ≤
      (m : ℝ) * (30 * (H + 2) / k) * g := by
  classical
  have havg0 : 0 ≤ averageBound k h := averageBound_nonneg hk hh0
  rw [possibleCharge_sum_eq]
  calc
    ((active steps start x h wMin wMax).card : ℝ) *
        averageBound k h ≤ (m : ℝ) * averageBound k h := by
      apply mul_le_mul_of_nonneg_right _ havg0
      exact_mod_cast hm
    _ ≤ (m : ℝ) * ((30 * (H + 2) / k) * g) :=
      mul_le_mul_of_nonneg_left (averageBound_le_energy hk hh0 hhH hhg) (by positivity)
    _ = (m : ℝ) * (30 * (H + 2) / k) * g := by ring

private theorem sum_attachment_bounds_le_energy {ι : Type*} [Fintype ι]
    (cost graftLength : ι → ℝ) (k H E : ℝ) (m : ℕ)
    (hE : E = ∑ i, graftLength i)
    (hcost : ∀ i, cost i ≤ (m : ℝ) * (30 * (H + 2) / k) * graftLength i) :
    (∑ i, cost i) ≤ (m : ℝ) * (30 * (H + 2) / k) * E := by
  calc
    (∑ i, cost i) ≤ ∑ i, (m : ℝ) * (30 * (H + 2) / k) * graftLength i :=
      Finset.sum_le_sum fun i _ => hcost i
    _ = (m : ℝ) * (30 * (H + 2) / k) * E := by
      rw [hE, Finset.mul_sum]

/-- Sum the possible-charge allowances over a recorded sweep and then over attachments. -/
theorem recordedSweep_le_energy {κ ι : Type*} [Fintype ι]
    (steps : Finset κ) (start : κ → ℝ) (wMin wMax : κ → ℝ)
    (position height graftLength : ι → ℝ) (k H E : ℝ) (m : ℕ)
    (hk : 0 < k)
    (hh0 : ∀ i, 0 ≤ height i) (hhH : ∀ i, height i ≤ H)
    (hhg : ∀ i, height i ≤ graftLength i) (hE : E = ∑ i, graftLength i)
    (hm : ∀ i, (active steps start (position i) (height i) wMin wMax).card ≤ m) :
    (∑ a ∈ steps, ∑ i, possibleCharge k (start a) (position i) (height i)
      (wMin a) (wMax a)) ≤ (m : ℝ) * (30 * (H + 2) / k) * E := by
  classical
  rw [Finset.sum_comm]
  apply sum_attachment_bounds_le_energy _ graftLength k H E m hE
  intro i
  exact possibleCharge_sum_le_energy steps start wMin wMax k (position i)
    (height i) H (graftLength i) m hk (hh0 i) (hhH i) (hhg i) (hm i)

/-- The endpoint bounds of §5.3 give more than `2H` separation when `d ≥ 5k`. -/
theorem far_possible_endpoints_separate {L D H k d u v : ℝ}
    (hd : 5 * k ≤ d) (hD : d ≤ D / 3 + 2 * H) (hkH : 6 * H < k)
    (hu : u ≤ L + H + 2 * k) (hv : L + D / 3 - H - 2 * k ≤ v) :
    2 * H < v - u := by
  linarith

/-- Simultaneous left and right high possibilities are excluded by those endpoint bounds. -/
theorem not_high_possible_left_and_right {cL cR x h L D H k d : ℝ}
    (hhH : h ≤ H) (hd : 5 * k ≤ d) (hD : d ≤ D / 3 + 2 * H) (hkH : 6 * H < k)
    (hleft : ∀ w : ℝ, k ≤ w → w ≤ 2 * k → cL + w ≤ L + H + 2 * k)
    (hright : ∀ w : ℝ, k ≤ w → w ≤ 2 * k → L + D / 3 - H - 2 * k ≤ cR + w) :
    ¬ (Possible cL x h k (2 * k) ∧ Possible cR x h k (2 * k)) := by
  rintro ⟨⟨wL, hwLlo, hwLhi, hxLlo, hxLhi⟩,
    ⟨wR, hwRlo, hwRhi, hxRlo, hxRhi⟩⟩
  have hsep := far_possible_endpoints_separate hd hD hkH
    (hleft wL hwLlo hwLhi) (hright wR hwRlo hwRhi)
  linarith

/-- In the far case the two high sweeps together charge an attachment at most twice. -/
theorem far_two_high_sweeps_le_energy {κL κR ι : Type*} [Fintype ι]
    (left : Finset κL) (rightSteps : Finset κR)
    (leftStart : κL → ℝ) (rightStart : κR → ℝ)
    (position height graftLength : ι → ℝ) (L D k H d E : ℝ)
    (hk : 0 < k) (hkH : 6 * H < k)
    (hh0 : ∀ i, 0 ≤ height i) (hhH : ∀ i, height i ≤ H)
    (hhg : ∀ i, height i ≤ graftLength i) (hE : E = ∑ i, graftLength i)
    (hd : 5 * k ≤ d) (hD : d ≤ D / 3 + 2 * H)
    (hleftEndpoint : ∀ a ∈ left, ∀ w : ℝ, k ≤ w → w ≤ 2 * k →
      leftStart a + w ≤ L + H + 2 * k)
    (hrightEndpoint : ∀ b ∈ rightSteps, ∀ w : ℝ, k ≤ w → w ≤ 2 * k →
      L + D / 3 - H - 2 * k ≤ rightStart b + w)
    (hsepL : ∀ a ∈ left, ∀ b ∈ left, a ≠ b →
      k - 2 * H ≤ |leftStart a - leftStart b|)
    (hsepR : ∀ a ∈ rightSteps, ∀ b ∈ rightSteps, a ≠ b →
      k - 2 * H ≤ |rightStart a - rightStart b|) :
    (∑ a ∈ left, ∑ i, possibleCharge k (leftStart a) (position i) (height i) k (2 * k)) +
      (∑ b ∈ rightSteps, ∑ i, possibleCharge k (rightStart b) (position i) (height i)
        k (2 * k)) ≤ (2 : ℝ) * (30 * (H + 2) / k) * E := by
  classical
  have hcommL :
      (∑ a ∈ left, ∑ i, possibleCharge k (leftStart a) (position i) (height i) k (2 * k)) =
        ∑ i, ∑ a ∈ left, possibleCharge k (leftStart a) (position i) (height i) k (2 * k) :=
    Finset.sum_comm
  have hcommR :
      (∑ b ∈ rightSteps, ∑ i, possibleCharge k (rightStart b) (position i) (height i)
        k (2 * k)) = ∑ i, ∑ b ∈ rightSteps,
          possibleCharge k (rightStart b) (position i) (height i) k (2 * k) :=
    Finset.sum_comm
  rw [hcommL, hcommR, ← Finset.sum_add_distrib]
  apply sum_attachment_bounds_le_energy _ graftLength k H E 2 hE
  intro i
  let activeL := left.filter fun a => Possible (leftStart a) (position i) (height i) k (2 * k)
  let activeR := rightSteps.filter fun b =>
    Possible (rightStart b) (position i) (height i) k (2 * k)
  have hLcard : activeL.card ≤ 2 :=
    high_active_card_le_two left leftStart k H (position i) (height i)
      hkH (hhH i) hsepL
  have hRcard : activeR.card ≤ 2 :=
    high_active_card_le_two rightSteps rightStart k H (position i) (height i)
      hkH (hhH i) hsepR
  have hsumcard : activeL.card + activeR.card ≤ 2 := by
    rcases activeL.eq_empty_or_nonempty with hLe | hLe
    · simp [hLe, hRcard]
    rcases activeR.eq_empty_or_nonempty with hRe | hRe
    · simp [hRe, hLcard]
    obtain ⟨a, ha⟩ := hLe
    obtain ⟨b, hb⟩ := hRe
    exfalso
    exact not_high_possible_left_and_right (hhH i) hd hD hkH
      (hleftEndpoint a (Finset.mem_filter.mp ha).1)
      (hrightEndpoint b (Finset.mem_filter.mp hb).1)
      ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  have havg0 : 0 ≤ averageBound k (height i) := averageBound_nonneg hk (hh0 i)
  rw [possibleCharge_sum_eq, possibleCharge_sum_eq]
  calc
    (activeL.card : ℝ) * averageBound k (height i) +
        (activeR.card : ℝ) * averageBound k (height i) =
        ((activeL.card + activeR.card : ℕ) : ℝ) * averageBound k (height i) := by
      push_cast
      ring
    _ ≤ (2 : ℝ) * averageBound k (height i) := by
      apply mul_le_mul_of_nonneg_right _ havg0
      exact_mod_cast hsumcard
    _ ≤ (2 : ℝ) * ((30 * (H + 2) / k) * graftLength i) :=
      mul_le_mul_of_nonneg_left
        (averageBound_le_energy hk (hh0 i) (hhH i) (hhg i)) (by positivity)
    _ = (2 : ℝ) * (30 * (H + 2) / k) * graftLength i := by ring

/-- The numerical high-sweep constant with `H=k/256` and `k ≥ 10^9`. -/
theorem sixty_mul_height_add_two_div_le_one_third {k : ℝ} (hk : (10 : ℝ) ^ 9 ≤ k) :
    60 * (k / 256 + 2) / k ≤ 1 / 3 := by
  have hk0 : 0 < k := by norm_num at hk ⊢; linarith
  rw [div_le_iff₀ hk0]
  nlinarith

/-- The numerical high-plus-low constant with `H=k/256` and `k ≥ 10^9`. -/
theorem oneHundredFifty_mul_height_add_two_div_le_one {k : ℝ} (hk : (10 : ℝ) ^ 9 ≤ k) :
    150 * (k / 256 + 2) / k ≤ 1 := by
  have hk0 : 0 < k := by norm_num at hk ⊢; linarith
  rw [div_le_iff₀ hk0]
  nlinarith

/-- Far high sweeps have total overlap at most `E/3`. -/
theorem far_two_high_sweeps_le_energy_div_three {κL κR ι : Type*} [Fintype ι]
    (left : Finset κL) (rightSteps : Finset κR)
    (leftStart : κL → ℝ) (rightStart : κR → ℝ)
    (position height graftLength : ι → ℝ) (L D k H d E : ℝ)
    (hk : (10 : ℝ) ^ 9 ≤ k) (hH : H = k / 256)
    (hh0 : ∀ i, 0 ≤ height i) (hhH : ∀ i, height i ≤ H)
    (hhg : ∀ i, height i ≤ graftLength i) (hE : E = ∑ i, graftLength i)
    (hd : 5 * k ≤ d) (hD : d ≤ D / 3 + 2 * H)
    (hleftEndpoint : ∀ a ∈ left, ∀ w : ℝ, k ≤ w → w ≤ 2 * k →
      leftStart a + w ≤ L + H + 2 * k)
    (hrightEndpoint : ∀ b ∈ rightSteps, ∀ w : ℝ, k ≤ w → w ≤ 2 * k →
      L + D / 3 - H - 2 * k ≤ rightStart b + w)
    (hsepL : ∀ a ∈ left, ∀ b ∈ left, a ≠ b →
      k - 2 * H ≤ |leftStart a - leftStart b|)
    (hsepR : ∀ a ∈ rightSteps, ∀ b ∈ rightSteps, a ≠ b →
      k - 2 * H ≤ |rightStart a - rightStart b|) :
    (∑ a ∈ left, ∑ i, possibleCharge k (leftStart a) (position i) (height i) k (2 * k)) +
      (∑ b ∈ rightSteps, ∑ i, possibleCharge k (rightStart b) (position i) (height i)
        k (2 * k)) ≤ E / 3 := by
  have hk0 : 0 < k := by norm_num at hk ⊢; linarith
  have hkH : 6 * H < k := by rw [hH]; nlinarith
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg fun i _ => (hh0 i).trans (hhg i)
  have hmain := far_two_high_sweeps_le_energy left rightSteps leftStart rightStart
    position height graftLength L D k H d E hk0 hkH
    hh0 hhH hhg hE hd hD hleftEndpoint hrightEndpoint hsepL hsepR
  have hnum := sixty_mul_height_add_two_div_le_one_third hk
  calc
    _ ≤ (2 : ℝ) * (30 * (H + 2) / k) * E := hmain
    _ = (60 * (H + 2) / k) * E := by ring
    _ ≤ (1 / 3) * E := by
      apply mul_le_mul_of_nonneg_right _ hE0
      rw [← hH] at hnum
      exact hnum
    _ = E / 3 := by ring

/-- Two high sweeps followed by one low sweep have total overlap at most `E`. -/
theorem two_high_low_sweeps_le_energy {κL κR κB ι : Type*} [Fintype ι]
    (left : Finset κL) (rightSteps : Finset κR) (low : Finset κB)
    (leftStart : κL → ℝ) (rightStart : κR → ℝ) (lowStart : κB → ℝ)
    (position height graftLength : ι → ℝ) (k H E : ℝ)
    (hk : (10 : ℝ) ^ 9 ≤ k) (hH : H = k / 256)
    (hh0 : ∀ i, 0 ≤ height i) (hhH : ∀ i, height i ≤ H)
    (hhg : ∀ i, height i ≤ graftLength i) (hE : E = ∑ i, graftLength i)
    (hsepL : ∀ a ∈ left, ∀ b ∈ left, a ≠ b →
      k - 2 * H ≤ |leftStart a - leftStart b|)
    (hsepR : ∀ a ∈ rightSteps, ∀ b ∈ rightSteps, a ≠ b →
      k - 2 * H ≤ |rightStart a - rightStart b|)
    (hsepLow : ∀ a ∈ low, ∀ b ∈ low, a ≠ b →
      k / 2 - 2 * H ≤ |lowStart a - lowStart b|) :
    (∑ a ∈ left, ∑ i, possibleCharge k (leftStart a) (position i) (height i) k (2 * k)) +
      (∑ b ∈ rightSteps, ∑ i, possibleCharge k (rightStart b) (position i) (height i)
        k (2 * k)) +
      (∑ b ∈ low, ∑ i, possibleCharge k (lowStart b) (position i) (height i)
        (k / 2) (3 * k / 4)) ≤ E := by
  have hk0 : 0 < k := by norm_num at hk ⊢; linarith
  have hkH : 6 * H < k := by rw [hH]; nlinarith
  have hlowgap : k / 4 + 2 * H < k / 2 - 2 * H := by rw [hH]; nlinarith
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg fun i _ => (hh0 i).trans (hhg i)
  have hL := recordedSweep_le_energy left leftStart (fun _ => k) (fun _ => 2 * k)
    position height graftLength k H E 2 hk0 hh0 hhH hhg hE
    (fun i => high_active_card_le_two left leftStart k H (position i) (height i)
      hkH (hhH i) hsepL)
  have hR := recordedSweep_le_energy rightSteps rightStart (fun _ => k) (fun _ => 2 * k)
    position height graftLength k H E 2 hk0 hh0 hhH hhg hE
    (fun i => high_active_card_le_two rightSteps rightStart k H (position i) (height i)
      hkH (hhH i) hsepR)
  have hB := recordedSweep_le_energy low lowStart (fun _ => k / 2) (fun _ => 3 * k / 4)
    position height graftLength k H E 1 hk0 hh0 hhH hhg hE
    (fun i => low_active_card_le_one low lowStart k H (position i) (height i)
      (hhH i) hlowgap hsepLow)
  norm_num only [Nat.cast_one] at hB
  have hnum := oneHundredFifty_mul_height_add_two_div_le_one hk
  rw [← hH] at hnum
  calc
    _ ≤ (2 : ℝ) * (30 * (H + 2) / k) * E +
        (2 : ℝ) * (30 * (H + 2) / k) * E +
        (1 : ℝ) * (30 * (H + 2) / k) * E := add_le_add (add_le_add hL hR) hB
    _ = (150 * (H + 2) / k) * E := by ring
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right hnum hE0
    _ = E := one_mul E

private theorem telescope_start_gap (start : ℕ → ℝ) (gap : ℝ) (n : ℕ)
    (hsep : ∀ i < n, gap ≤ start (i + 1) - start i) :
    start 0 + (n : ℝ) * gap ≤ start n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprev : start 0 + (n : ℝ) * gap ≤ start n := by
        apply ih
        intro i hi
        exact hsep i (Nat.lt_succ_of_lt hi)
      have hlast := hsep n (Nat.lt_add_one n)
      push_cast
      linarith

/-- A continuing low sweep has at most ten executed steps.  Before step `i`, the
remaining diameter is `initialDiameter - (start i - start 0)`, and the stop
threshold is `3k/4`. -/
theorem low_sweep_card_le_ten {initialDiameter k H : ℝ}
    (hk : (10 : ℝ) ^ 9 ≤ k) (hH : H = k / 256) (hd : initialDiameter < 5 * k)
    (n : ℕ) (start : ℕ → ℝ)
    (hsep : ∀ i < n, k / 2 - 2 * H ≤ start (i + 1) - start i)
    (hcontinuing : ∀ i < n,
      3 * k / 4 ≤ initialDiameter - (start i - start 0)) :
    n ≤ 10 := by
  have hk0 : 0 < k := by norm_num at hk ⊢; linarith
  by_contra hn
  have hn10 : 10 ≤ n := Nat.le_of_not_ge hn
  have hn0 : 0 < n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0)
  have hm : start 0 + (m : ℝ) * (k / 2 - 2 * H) ≤ start m := by
    apply telescope_start_gap
    intro i hi
    exact hsep i (Nat.lt_succ_of_lt hi)
  have hstop := hcontinuing m (Nat.lt_add_one m)
  have hm9 : 9 ≤ m := by omega
  have hm9real : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
  rw [hH] at hm
  nlinarith

end SweepMultiplicity
end Burning
