/-
The analytic price arguments used in the rigidity argument of §3.3.
All integration parameters range over open intervals; consequently no covering
or price hypothesis is needed at an endpoint.
-/
module

public import Burning.PriceCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.RigidityPrice

open MeasureTheory Set
open scoped Interval

/-- Monotonicity and the square lower bound for the primitive give the pointwise
linear bound on the price. -/
theorem mass_le_one_add (M : ℝ → ℝ) (hmono : MonotoneOn M (Icc 0 1))
    (hint : IntervalIntegrable M volume 0 1)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ PriceCalculus.primitive M r)
    (hFone : PriceCalculus.primitive M 1 = 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    M r ≤ 1 + r := by
  have hr1 : IntervalIntegrable M volume r 1 := by
    apply hint.mono_set
    rw [uIcc_of_le hr.2.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hr.1.le le_rfl
  have h0r : IntervalIntegrable M volume 0 r := by
    apply hint.mono_set
    rw [uIcc_of_le hr.1.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hr.2.le
  have htail : (1 - r) * M r ≤ ∫ s in r..1, M s := by
    calc
      (1 - r) * M r = ∫ _s in r..1, M r := by simp
      _ ≤ ∫ s in r..1, M s := by
        apply intervalIntegral.integral_mono_on hr.2.le intervalIntegrable_const hr1
        intro s hs
        exact hmono ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hs.1, hs.2⟩ hs.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0r hr1
  have htail_value : (∫ s in r..1, M s) =
      PriceCalculus.primitive M 1 - PriceCalculus.primitive M r := by
    dsimp only [PriceCalculus.primitive] at hsplit ⊢
    linarith
  rw [htail_value, hFone] at htail
  have hsquare := hF r ⟨hr.1.le, hr.2.le⟩
  have hbound : (1 - r) * M r ≤ 1 - r ^ 2 := by linarith
  calc
    M r ≤ (1 - r ^ 2) / (1 - r) := (le_div_iff₀ (sub_pos.mpr hr.2)).2 (by nlinarith [hbound])
    _ = 1 + r := by field_simp [sub_ne_zero.mpr hr.2.ne']; ring

/-- Evaluation of the integral of the two normalized radii in the tight-split
argument. Here `c = A + B - 1`, so the second radius decreases from `A` to `c`. -/
theorem integral_normalized_two_radii (M : ℝ → ℝ) {A B c : ℝ}
    (hA : A < 1) (hB : B < 1) (hc : c = A + B - 1)
    (h0A : IntervalIntegrable M volume 0 A)
    (hA1 : IntervalIntegrable M volume A 1)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A) :
    (∫ t in (0 : ℝ)..1,
      (M (A + t * (1 - A)) + M (A - t * (1 - B)))) =
      (PriceCalculus.primitive M 1 - PriceCalculus.primitive M A) / (1 - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (1 - B) := by
  have hA0 : 1 - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have hB0 : 1 - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (1 - A))) volume 0 1 := by
    have h := (hA1.comp_add_left A).comp_mul_left (c := 1 - A)
    simp only [sub_self, zero_div, div_self hA0] at h
    simpa only [mul_comm] using h
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (1 - B))) volume 0 1 := by
    have h := ((hcA.comp_sub_left A).comp_mul_left (c := 1 - B)).symm
    have hAc : A - c = 1 - B := by rw [hc]; ring
    simp only [sub_self, zero_div, hAc, div_self hB0] at h
    simpa only [mul_comm] using h
  rw [intervalIntegral.integral_add hleft hright]
  have hsplitA := intervalIntegral.integral_add_adjacent_intervals h0A hA1
  have hsplitc := intervalIntegral.integral_add_adjacent_intervals h0c hcA
  have hleft_eval : (∫ t in (0 : ℝ)..1, M (A + t * (1 - A))) =
      (PriceCalculus.primitive M 1 - PriceCalculus.primitive M A) / (1 - A) := by
    rw [show (fun t ↦ M (A + t * (1 - A))) =
        (fun t ↦ M (A + (1 - A) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_add_mul _ hA0]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in A..(A + (1 - A)), M s) =
        PriceCalculus.primitive M 1 - PriceCalculus.primitive M A := by
      rw [show A + (1 - A) = 1 by ring]
      dsimp only [PriceCalculus.primitive] at hsplitA ⊢
      linarith
    rw [hvalue]
    ring
  have hright_eval : (∫ t in (0 : ℝ)..1, M (A - t * (1 - B))) =
      (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (1 - B) := by
    rw [show (fun t ↦ M (A - t * (1 - B))) =
        (fun t ↦ M (A - (1 - B) * t)) by funext t; ring_nf]
    rw [intervalIntegral.integral_comp_sub_mul _ hB0]
    simp only [mul_zero, sub_zero, mul_one, smul_eq_mul]
    have hvalue : (∫ s in (A - (1 - B))..A, M s) =
        PriceCalculus.primitive M A - PriceCalculus.primitive M c := by
      rw [show A - (1 - B) = c by rw [hc]; ring]
      dsimp only [PriceCalculus.primitive] at hsplitc ⊢
      linarith
    rw [hvalue]
    ring
  rw [hleft_eval, hright_eval]

/-- The exact algebra identity (3.4). -/
theorem tight_split_deficit_identity (F : ℝ → ℝ) {A B c l : ℝ}
    (hA : A < 1) (hB : B < 1) (hl : l = 3 * A + B) (hc : c = A + B - 1)
    (hFone : F 1 = 1) :
    l - ((F 1 - F A) / (1 - A) + (F A - F c) / (1 - B)) =
      (A - B) / ((1 - A) * (1 - B)) * (F A - A ^ 2) +
        (F c - c ^ 2) / (1 - B) := by
  have hA0 : 1 - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have hB0 : 1 - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  rw [hl, hc, hFone]
  field_simp
  ring


/-- A pointwise two-ball cost bound averages to the normalized price expression. -/
theorem mass_le_normalized_two_radii_average {m A B c : ℝ} (M : ℝ → ℝ)
    (hA : A < 1) (hB : B < 1) (hc : c = A + B - 1)
    (h0A : IntervalIntegrable M volume 0 A)
    (hA1 : IntervalIntegrable M volume A 1)
    (h0c : IntervalIntegrable M volume 0 c)
    (hcA : IntervalIntegrable M volume c A)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      m ≤ M (A + t * (1 - A)) + M (A - t * (1 - B))) :
    m ≤ (PriceCalculus.primitive M 1 - PriceCalculus.primitive M A) / (1 - A) +
      (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (1 - B) := by
  have hA0 : 1 - A ≠ 0 := sub_ne_zero.mpr hA.ne'
  have hB0 : 1 - B ≠ 0 := sub_ne_zero.mpr hB.ne'
  have hleft : IntervalIntegrable (fun t ↦ M (A + t * (1 - A))) volume 0 1 := by
    have h := (hA1.comp_add_left A).comp_mul_left (c := 1 - A)
    simp only [sub_self, zero_div, div_self hA0] at h
    simpa only [mul_comm] using h
  have hright : IntervalIntegrable (fun t ↦ M (A - t * (1 - B))) volume 0 1 := by
    have h := ((hcA.comp_sub_left A).comp_mul_left (c := 1 - B)).symm
    have hAc : A - c = 1 - B := by rw [hc]; ring
    simp only [sub_self, zero_div, hAc, div_self hB0] at h
    simpa only [mul_comm] using h
  calc
    m = ∫ _t in (0 : ℝ)..1, m := by simp
    _ ≤ ∫ t in (0 : ℝ)..1,
        (M (A + t * (1 - A)) + M (A - t * (1 - B))) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
        (hleft.add hright) hm
    _ = (PriceCalculus.primitive M 1 - PriceCalculus.primitive M A) / (1 - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (1 - B) :=
      integral_normalized_two_radii M hA hB hc h0A hA1 h0c hcA

/-- A tight split is impossible when the primitive is strictly above the square
throughout `(0,1)`. The cover witnesses are required only for the two normalized
radii at interior parameters. -/
theorem no_tight_split_of_square_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {S : Set X} {M : ℝ → ℝ} {A B c l : ℝ}
    (hBnonneg : 0 ≤ B) (hBA : B ≤ A) (hA : A < 1) (hlen : 2 < l)
    (hl : l = 3 * A + B) (hc : c = A + B - 1) (hcnonneg : 0 ≤ c)
    (hint : IntervalIntegrable M volume 0 1)
    (hFone : PriceCalculus.primitive M 1 = 1)
    (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hcover : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x y : X,
      S ⊆ Metric.closedBall x (A + t * (1 - A)) ∪
        Metric.closedBall y (A - t * (1 - B)))
    (htight : (σ S).toReal = l)
    (hstrict : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 2 < PriceCalculus.primitive M r) : False := by
  have hB : B < 1 := hBA.trans_lt hA
  have hAnonneg : 0 ≤ A := hBnonneg.trans hBA
  have hcA_order : c ≤ A := by rw [hc]; nlinarith
  have hc1 : c < 1 := hcA_order.trans_lt hA
  have hApos : 0 < A := by rw [hc] at hcnonneg; nlinarith
  have h0A : IntervalIntegrable M volume 0 A := by
    apply hint.mono_set
    rw [uIcc_of_le hAnonneg, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hA.le
  have hA1 : IntervalIntegrable M volume A 1 := by
    apply hint.mono_set
    rw [uIcc_of_le hA.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hAnonneg le_rfl
  have h0c : IntervalIntegrable M volume 0 c := by
    apply hint.mono_set
    rw [uIcc_of_le hcnonneg, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hc1.le
  have hcA : IntervalIntegrable M volume c A := by
    apply hint.mono_set
    rw [uIcc_of_le hcA_order, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hcnonneg hA.le
  have hradii : ∀ t ∈ Ioo (0 : ℝ) 1,
      A + t * (1 - A) ∈ Ioo (0 : ℝ) 1 ∧ A - t * (1 - B) ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have htA : 0 < t * (1 - A) := mul_pos ht.1 (sub_pos.mpr hA)
    have htB : 0 < t * (1 - B) := mul_pos ht.1 (sub_pos.mpr hB)
    have hut : 0 < (1 - t) * (1 - A) := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hA)
    have hvt : 0 < (1 - t) * (1 - B) := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hB)
    have hclt : c < A - t * (1 - B) := by rw [hc]; nlinarith
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨hcnonneg.trans_lt hclt, by nlinarith⟩⟩
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, (σ S).toReal ≤
      M (A + t * (1 - A)) + M (A - t * (1 - B)) := by
    intro t ht
    obtain ⟨x, y, hxy⟩ := hcover t ht
    obtain ⟨hleft, hright⟩ := hradii t ht
    calc
      (σ S).toReal ≤ (σ (Metric.closedBall x (A + t * (1 - A))) +
          σ (Metric.closedBall y (A - t * (1 - B)))).toReal :=
        ENNReal.toReal_mono (by finiteness)
          ((measure_mono hxy).trans (measure_union_le _ _))
      _ = (σ (Metric.closedBall x (A + t * (1 - A)))).toReal +
          (σ (Metric.closedBall y (A - t * (1 - B)))).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      _ ≤ M (A + t * (1 - A)) + M (A - t * (1 - B)) :=
        add_le_add (hprice x _ hleft) (hprice y _ hright)
  have haverage : l ≤
      (PriceCalculus.primitive M 1 - PriceCalculus.primitive M A) / (1 - A) +
        (PriceCalculus.primitive M A - PriceCalculus.primitive M c) / (1 - B) := by
    rw [← htight]
    exact mass_le_normalized_two_radii_average M hA hB hc h0A hA1 h0c hcA hm
  have hAdef : 0 ≤ PriceCalculus.primitive M A - A ^ 2 :=
    (sub_pos.mpr (hstrict A ⟨hApos, hA⟩)).le
  have hcdef : 0 ≤ PriceCalculus.primitive M c - c ^ 2 := by
    rcases hcnonneg.eq_or_lt with hc0 | hcpos
    · rw [← hc0]
      simp [PriceCalculus.primitive]
    · exact (sub_pos.mpr (hstrict c ⟨hcpos, hc1⟩)).le
  have hden : 0 < (1 - A) * (1 - B) := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
  have hcoef : 0 ≤ (A - B) / ((1 - A) * (1 - B)) :=
    div_nonneg (sub_nonneg.mpr hBA) hden.le
  have hfirst : 0 ≤ (A - B) / ((1 - A) * (1 - B)) *
      (PriceCalculus.primitive M A - A ^ 2) := mul_nonneg hcoef hAdef
  have hsecond : 0 ≤ (PriceCalculus.primitive M c - c ^ 2) / (1 - B) :=
    div_nonneg hcdef (sub_pos.mpr hB).le
  have hdeficit : 0 < (A - B) / ((1 - A) * (1 - B)) *
      (PriceCalculus.primitive M A - A ^ 2) +
        (PriceCalculus.primitive M c - c ^ 2) / (1 - B) := by
    by_cases hAB : A = B
    · have hcpos : 0 < c := by
        by_contra! hnot
        have hc0 : c = 0 := le_antisymm hnot hcnonneg
        rw [hc0] at hc
        rw [hAB] at hl
        nlinarith
      have hsecondpos : 0 < (PriceCalculus.primitive M c - c ^ 2) / (1 - B) :=
        div_pos (sub_pos.mpr (hstrict c ⟨hcpos, hc1⟩)) (sub_pos.mpr hB)
      exact add_pos_of_nonneg_of_pos hfirst hsecondpos
    · have hAlt : B < A := lt_of_le_of_ne hBA (Ne.symm hAB)
      have hfirstpos : 0 < (A - B) / ((1 - A) * (1 - B)) *
          (PriceCalculus.primitive M A - A ^ 2) :=
        mul_pos (div_pos (sub_pos.mpr hAlt) hden) (sub_pos.mpr (hstrict A ⟨hApos, hA⟩))
      exact add_pos_of_pos_of_nonneg hfirstpos hsecond
  rw [← tight_split_deficit_identity (PriceCalculus.primitive M) hA hB hl hc hFone] at hdeficit
  linarith

end Burning.RigidityPrice
