/-
Integral calculus for the two-affine-radii covering family in §3.
The parameter range is open, so no price or covering hypothesis is needed at
its endpoints.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Burning.PriceCalculus

open MeasureTheory Set
open scoped Interval

/-- The primitive used in the mass bound, with the integral oriented from zero. -/
noncomputable def primitive (M : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, M s

/-- Integrating the costs of the radii `A + t` and `B - t` over `0 ≤ t ≤ B`. -/
theorem integral_affine_radii (M : ℝ → ℝ) (A B : ℝ)
    (hA : IntervalIntegrable M volume 0 A)
    (hB : IntervalIntegrable M volume 0 B)
    (hAB : IntervalIntegrable M volume A (A + B)) :
    (∫ t in (0 : ℝ)..B, (M (A + t) + M (B - t))) =
      primitive M (A + B) - primitive M A + primitive M B := by
  have hleft : IntervalIntegrable (fun t ↦ M (A + t)) volume 0 B := by
    convert hAB.comp_add_left A using 1 <;> ring
  have hright : IntervalIntegrable (fun t ↦ M (B - t)) volume 0 B := by
    simpa only [sub_zero, sub_self] using (hB.comp_sub_left B).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hA hAB
  rw [intervalIntegral.integral_add hleft hright]
  have hleft_eval : (∫ t in (0 : ℝ)..B, M (A + t)) =
      primitive M (A + B) - primitive M A := by
    rw [show (∫ t in (0 : ℝ)..B, M (A + t)) = ∫ s in A..(A + B), M s by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left M (a := 0) (b := B) A]
    dsimp only [primitive]
    linarith
  have hright_eval : (∫ t in (0 : ℝ)..B, M (B - t)) = primitive M B := by
    simpa only [sub_zero, sub_self, primitive] using
      (intervalIntegral.integral_comp_sub_left M (a := 0) (b := B) B)
  rw [hleft_eval, hright_eval]

/-- The averaged pointwise cost bound for any real mass `m`. -/
theorem mass_mul_le_integral_affine_radii {m A B : ℝ} (M : ℝ → ℝ) (hBpos : 0 < B)
    (hA : IntervalIntegrable M volume 0 A)
    (hB : IntervalIntegrable M volume 0 B)
    (hAB : IntervalIntegrable M volume A (A + B))
    (hm : ∀ t ∈ Ioo 0 B, m ≤ M (A + t) + M (B - t)) :
    B * m ≤ primitive M (A + B) - primitive M A + primitive M B := by
  have hleft : IntervalIntegrable (fun t ↦ M (A + t)) volume 0 B := by
    convert hAB.comp_add_left A using 1 <;> ring
  have hright : IntervalIntegrable (fun t ↦ M (B - t)) volume 0 B := by
    simpa only [sub_zero, sub_self] using (hB.comp_sub_left B).symm
  calc
    B * m = ∫ _t in (0 : ℝ)..B, m := by simp
    _ ≤ ∫ t in (0 : ℝ)..B, (M (A + t) + M (B - t)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hBpos.le intervalIntegrable_const
        (hleft.add hright) hm
    _ = primitive M (A + B) - primitive M A + primitive M B :=
      integral_affine_radii M A B hA hB hAB

/-- Equality in the averaged mass bound forces the two-cover cost to equal the mass
almost everywhere on the parameter interval. -/
theorem affine_radii_cost_eq_of_mass_eq {m A B : ℝ} (M : ℝ → ℝ) (hBpos : 0 < B)
    (hA : IntervalIntegrable M volume 0 A)
    (hB : IntervalIntegrable M volume 0 B)
    (hAB : IntervalIntegrable M volume A (A + B))
    (hm : ∀ t ∈ Ioo 0 B, m ≤ M (A + t) + M (B - t))
    (heq : B * m = primitive M (A + B) - primitive M A + primitive M B) :
    (fun t ↦ M (A + t) + M (B - t)) =ᵐ[volume.restrict (Ioc 0 B)] fun _ ↦ m := by
  have hleft : IntervalIntegrable (fun t ↦ M (A + t)) volume 0 B := by
    convert hAB.comp_add_left A using 1 <;> ring
  have hright : IntervalIntegrable (fun t ↦ M (B - t)) volume 0 B := by
    simpa only [sub_zero, sub_self] using (hB.comp_sub_left B).symm
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 B)]
      fun t ↦ M (A + t) + M (B - t) - m := by
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun t ht ↦ sub_nonneg.2 (hm t ht)
  have hint : IntervalIntegrable (fun t ↦ M (A + t) + M (B - t) - m) volume 0 B :=
    (hleft.add hright).sub intervalIntegrable_const
  have hzero : (∫ t in (0 : ℝ)..B, (M (A + t) + M (B - t) - m)) = 0 := by
    rw [intervalIntegral.integral_sub (hleft.add hright) intervalIntegrable_const,
      integral_affine_radii M A B hA hB hAB]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  have hcost := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
    hBpos.le hnonneg hint).1 hzero
  filter_upwards [hcost] with t ht
  change M (A + t) + M (B - t) - m = 0 at ht
  linarith

/-- The averaged two-ball cost bound, normalized by the parameter length. -/
theorem mass_le_affine_radii_average {m A B : ℝ} (M : ℝ → ℝ) (hBpos : 0 < B)
    (hA : IntervalIntegrable M volume 0 A)
    (hB : IntervalIntegrable M volume 0 B)
    (hAB : IntervalIntegrable M volume A (A + B))
    (hm : ∀ t ∈ Ioo 0 B, m ≤ M (A + t) + M (B - t)) :
    m ≤ (primitive M (A + B) - primitive M A + primitive M B) / B := by
  have h := mass_mul_le_integral_affine_radii M hBpos hA hB hAB hm
  exact (le_div_iff₀ hBpos).2 (by nlinarith [h])

/-- A real-valued price bound on closed metric balls, restricted to radii in `(0,1)`. -/
def ClosedBallPrice {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  ∀ x r, r ∈ Ioo (0 : ℝ) 1 → (σ (Metric.closedBall x r)).toReal ≤ M r

/-- Finite-measure form of the mass bound, directly from two-ball covering witnesses. -/
theorem closedBallCover_mass_le_affine_radii_average
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {S : Set X} {M : ℝ → ℝ} {A B : ℝ}
    (hBpos : 0 < B)
    (hA : IntervalIntegrable M volume 0 A)
    (hB : IntervalIntegrable M volume 0 B)
    (hAB : IntervalIntegrable M volume A (A + B))
    (hprice : ClosedBallPrice σ M)
    (hradii : ∀ t ∈ Ioo 0 B, A + t ∈ Ioo (0 : ℝ) 1 ∧ B - t ∈ Ioo (0 : ℝ) 1)
    (hcover : ∀ t ∈ Ioo 0 B, ∃ x y : X,
      S ⊆ Metric.closedBall x (A + t) ∪ Metric.closedBall y (B - t)) :
    (σ S).toReal ≤ (primitive M (A + B) - primitive M A + primitive M B) / B := by
  apply mass_le_affine_radii_average M hBpos hA hB hAB
  intro t ht
  obtain ⟨x, y, hxy⟩ := hcover t ht
  obtain ⟨hleft, hright⟩ := hradii t ht
  calc
    (σ S).toReal ≤ (σ (Metric.closedBall x (A + t)) +
        σ (Metric.closedBall y (B - t))).toReal :=
      ENNReal.toReal_mono (by finiteness)
        ((measure_mono hxy).trans (measure_union_le _ _))
    _ = (σ (Metric.closedBall x (A + t))).toReal +
        (σ (Metric.closedBall y (B - t))).toReal :=
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ M (A + t) + M (B - t) :=
      add_le_add (hprice x (A + t) hleft) (hprice y (B - t) hright)

end Burning.PriceCalculus
