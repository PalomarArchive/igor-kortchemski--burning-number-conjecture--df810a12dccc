module

public import Burning.StrictContactInputs
public import Burning.RigidityScaling
public import Burning.TwoBallTree
public import Burning.FirstContact
public import Burning.FiniteAtomicMass

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus CompactMassBound
open RealTree (segment mem_segment_iff)
open scoped ENNReal Interval

universe u

variable {X : Type u} [metric : MetricSpace X] [cpt : CompactSpace X]
variable [mbl : MeasurableSpace X] [borel : BorelSpace X] [ne : Nonempty X]

/-- The unit-star conclusion, with its finite geometry, all tip masses, and the price. -/
def UnitStarConclusion (σ : Measure X) (M : ℝ → ℝ) : Prop :=
  ∃ (x : X) (tips : Finset X), tips.Nonempty ∧ σ {x} = 0 ∧
    (∀ p ∈ tips, dist x p = 1) ∧ (tips : Set X).Pairwise (fun p q => dist p q = 2) ∧
    (⋃ p ∈ tips, segment x p) = univ ∧ (∀ p ∈ tips, σ {p} = 1) ∧
    σ ((tips : Set X)ᶜ) = 0 ∧ RealTree.lengthMeasure X univ = tips.card ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, M r = 1)

/-- The normalized classification, with the finite atomic estimate as the remaining input. -/
theorem strict_contact_unit_star_of_finite_estimate (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r^2 ≤ primitive M r)
    (hFone : primitive M 1 = 1)
    (hstrict : ∀ r ∈ Ioo (0 : ℝ) 1, r^2 < primitive M r)
    (hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], TreeMetric Y → FiniteAtomicEstimate (X := Y))
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ) :
    UnitStarConclusion σ M :=
  strict_contact_unit_star h σ hprice hmono hint hFlower hFone hstrict
    (hasMassBoundAboveTwo_of_finiteAtomic h σ hprice hint hFone hfinite hfin)
    (hasForbiddenTightSplit_of_compact_two_balls h σ hprice
      (fun r hr => RigidityPrice.mass_le_one_add M hmono hint hFlower hFone (r := r) hr)
      hint hFone hstrict (fun {_} _ _ _ _ => finite_span_two_ball_of_split) hfin)
    hfin hL htotal

/-- After division by the first positive contact radius, the strict-contact classification
gives a unit star. Its whole-tree cover has the original radius `a`, so `a < 1` is impossible. -/
theorem positive_contact_unit_star (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 ≤ 1)
    (hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], TreeMetric Y → FiniteAtomicEstimate (X := Y))
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hcontact : primitive M a = a^2)
    (hbelow : ∀ r ∈ Ioo (0 : ℝ) a, r^2 < primitive M r) :
    a = 1 ∧ UnitStarConclusion σ M := by
  let μ := RealTree.lengthMeasure X univ
  have hLreal : (8 : ℝ) ≤ μ.toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hL
  obtain ⟨hFlower, hone⟩ := square_lower_and_contact_of_finiteAtomic h σ hprice hint hFone
    (hfinite h) hfin (by linarith) htotal
  have hupper (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : M r ≤ 1+r :=
    RigidityPrice.mass_le_one_add M hmono hint hFlower hone hr
  have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
  let c : ℝ := 1 / a
  let σ₁ := ENNReal.ofReal c • σ
  let M₁ (r : ℝ) := M (a*r) / a
  have hμnew := @scaledSkeletalMeasure_univ X metric mbl borel cpt ne h hfin c ha_inv
  have hσ₁ (S : Set X) : σ₁ S = ENNReal.ofReal c * σ S := by
    rw [Measure.smul_apply, smul_eq_mul]
  have hfin₁ : scaledSkeletalMeasure (X := X) c ha_inv univ ≠ ∞ := by
    rw [hμnew]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htot₁ : σ₁ univ = scaledSkeletalMeasure (X := X) c ha_inv univ := by
    rw [hσ₁, htotal, hμnew]
  have hL₁ : ENNReal.ofReal 8 ≤ scaledSkeletalMeasure (X := X) c ha_inv univ := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin₁).mpr
    rw [hμnew, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_inv.le]
    change 8 ≤ 1/a * μ.toReal
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ ha).mpr ((by linarith : 8*a ≤ 8).trans hLreal)
  have hcpt := compactSpace_scaled (X := X) c ha_inv
  have htree₁ := (treeMetric_scaled_iff c ha_inv).mpr h
  have hnormalized :
      ∃ (x : X) (t : Finset X), (∀ p ∈ t, @dist X (scaledMetric c ha_inv).toDist x p = 1) ∧
        (⋃ p ∈ t, @RealTree.segment X (scaledMetric c ha_inv) x p) = univ := by
    have hσfin₁ : IsFiniteMeasure σ₁ := ⟨htot₁.trans_lt hfin₁.lt_top⟩
    have hp₁ : @ClosedBallPrice X (scaledMetric c ha_inv) _ σ₁ M₁ :=
      closedBallPrice_dividedMetric σ hprice ha ha1
    have hmono₁ : MonotoneOn M₁ (Icc 0 1) := monotoneOn_dividedMetric hmono ha ha1
    have hint₁ : IntervalIntegrable M₁ volume 0 1 := intervalIntegrable_dividedMetric hint ha ha1
    have hone₁ : primitive M₁ 1 = 1 := by
      rw [show M₁ = (fun r => M (a*r) / a) from rfl, primitive_dividedMetric M ha,
        mul_one, hcontact, div_self (pow_ne_zero _ ha.ne')]
    have hFlower₁ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r^2 ≤ primitive M₁ r := by
      have har : a*r ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ha.le hr.1, (mul_le_of_le_one_right ha.le hr.2).trans ha1⟩
      rw [show M₁ = (fun r => M (a*r) / a) from rfl, primitive_dividedMetric M ha]
      apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
      exact (show r^2*a^2 = (a*r)^2 by ring).trans_le (hFlower _ har)
    have hstrict₁ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : r^2 < primitive M₁ r := by
      have har : a*r ∈ Ioo (0 : ℝ) a :=
        ⟨mul_pos ha hr.1, by simpa only [mul_one] using (mul_lt_mul_iff_right₀ ha).mpr hr.2⟩
      rw [show M₁ = (fun r => M (a*r) / a) from rfl, primitive_dividedMetric M ha]
      apply (lt_div_iff₀ (sq_pos_of_pos ha)).mpr
      exact (show r^2*a^2 = (a*r)^2 by ring).trans_lt (hbelow _ har)
    obtain ⟨x, t, _, _, hdist, _, hcov, _, _, _, _⟩ :=
      @strict_contact_unit_star_of_finite_estimate X (scaledMetric c ha_inv) hcpt mbl borel ne
        htree₁ σ₁ hσfin₁ M₁ hp₁ hmono₁ hint₁ hFlower₁ hone₁ hstrict₁
        hfinite hfin₁ hL₁ htot₁
    exact ⟨x, t, hdist, hcov⟩
  have haeq : a = 1 := by
    apply le_antisymm ha1
    apply le_of_not_gt
    intro ha_lt
    obtain ⟨x, tips, hdist, hcov⟩ := hnormalized
    have hball : (univ : Set X) ⊆ closedBall x a := by
      intro y hy
      obtain ⟨p, hp, hpseg⟩ := mem_iUnion₂.mp (hcov.symm ▸ hy)
      change y ∈ @RealTree.segment X (scaledMetric c ha_inv) x p at hpseg
      rw [segment_scaled] at hpseg
      have hdp := hdist p hp
      change @dist X (scaledMetric (1/a) ha_inv).toDist x p = 1 at hdp
      rw [dist_scaled, one_div_mul_eq_div] at hdp
      have hp_len : dist x p = a := by simpa only [one_mul] using (div_eq_iff ha.ne').mp hdp
      have hseg := mem_segment_iff.mp hpseg
      rw [mem_closedBall, dist_comm y x]
      linarith [dist_nonneg (x := y) (y := p)]
    have hσball := ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hball)
    have hM := (hσball.trans (hprice x a ⟨ha, ha_lt⟩)).trans (hupper a ⟨ha, ha_lt⟩)
    rw [htotal] at hM
    change μ.toReal ≤ 1+a at hM
    linarith
  refine ⟨haeq, strict_contact_unit_star_of_finite_estimate h σ hprice hmono hint hFlower hone
    ?_ hfinite hfin hL htotal⟩
  simpa only [haeq] using hbelow

/-- Positive first contact forces the unit-star alternative in the original metric. -/
theorem positive_firstContact_unit_star (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : primitive M 1 ≤ 1) (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ) (hpos : 0 < firstContact M) :
    firstContact M = 1 ∧ UnitStarConclusion σ M := by
  have hLreal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hL
  obtain ⟨hFlower, hone⟩ := square_lower_and_contact_of_finiteAtomic h σ hprice hint hFone
    (finiteAtomicEstimate h) hfin (by linarith) htotal
  obtain ⟨ha1, hcontact, hbelow⟩ := firstContact_spec hint hone hFlower
  exact positive_contact_unit_star h σ hprice hmono hint hFone
    (fun {_} _ _ _ _ => finiteAtomicEstimate) hfin hL htotal hpos ha1 hcontact hbelow

end Burning
