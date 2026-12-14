module

public import Burning.RigidityTips

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal Interval

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A unit atom forces a normalized monotone price of integral one to be one
at every interior radius. -/
theorem price_eq_one_of_unit_atom (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFone : PriceCalculus.primitive M 1 = 1) {p : X} (hp : σ {p} = 1) :
    ∀ r ∈ Ioo (0 : ℝ) 1, M r = 1 := by
  have hlo (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 1 ≤ M r := by
    have hsub : ({p} : Set X) ⊆ closedBall p r := by
      intro q hq
      have he : q = p := hq
      subst q
      exact mem_closedBall_self hr.1.le
    have he := ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono (μ := σ) hsub)
    rw [hp, ENNReal.toReal_one] at he
    exact he.trans (hprice p r hr)
  intro r hr
  apply le_antisymm ?_ (hlo r hr)
  have h0r : IntervalIntegrable M volume 0 r := by
    apply hint.mono_set
    rw [uIcc_of_le hr.1.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hr.2.le
  have hr1 : IntervalIntegrable M volume r 1 := by
    apply hint.mono_set
    rw [uIcc_of_le hr.2.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hr.1.le le_rfl
  have hhead : r ≤ ∫ s in (0 : ℝ)..r, M s := by
    calc
      r = ∫ _s in (0 : ℝ)..r, (1 : ℝ) := by simp
      _ ≤ ∫ s in (0 : ℝ)..r, M s :=
        intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le intervalIntegrable_const h0r
          (fun s hs => hlo s ⟨hs.1, hs.2.trans hr.2⟩)
  have htail : (1-r) * M r ≤ ∫ s in r..1, M s := by
    calc
      (1-r) * M r = ∫ _s in r..1, M r := by simp
      _ ≤ ∫ s in r..1, M s :=
        intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le intervalIntegrable_const hr1
          (fun s hs => hmono ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hs.1.le, hs.2.le⟩ hs.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0r hr1
  change _ = PriceCalculus.primitive M 1 at hsplit
  rw [hFone] at hsplit
  by_contra! hgt
  have hpos := mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hgt)
  linarith

variable [CompactSpace X] [BorelSpace X]

/-- In the normalized positive first-contact regime, the strict square lower bound
forces a finite unit star with all mass at its tips. The mass estimate on subtrees
and the forbidden tight split are the two geometric inputs to this classification. -/
theorem strict_contact_unit_star [Nonempty X] (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hmono : MonotoneOn M (Icc 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hFlower : ∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ PriceCalculus.primitive M r)
    (hFone : PriceCalculus.primitive M 1 = 1)
    (hstrict : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 2 < PriceCalculus.primitive M r)
    (hmass : HasMassBoundAboveTwo σ) (hforbid : HasForbiddenTightSplit σ)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    (htotal : σ univ = RealTree.lengthMeasure X univ) :
    ∃ (x : X) (tips : Finset X), tips.Nonempty ∧ σ {x} = 0 ∧
      (∀ p ∈ tips, dist x p = 1) ∧ (tips : Set X).Pairwise (fun p q => dist p q = 2) ∧
      (⋃ p ∈ tips, segment x p) = univ ∧ (∀ p ∈ tips, σ {p} = 1) ∧
      σ ((tips : Set X)ᶜ) = 0 ∧ RealTree.lengthMeasure X univ = tips.card ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, M r = 1) := by
  have hupper (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : M r ≤ 1 + r :=
    RigidityPrice.mass_le_one_add M hmono hint hFlower hFone hr
  have hprice' (c : X) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      σ (closedBall c r) ≤ ENNReal.ofReal (1 + r) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ (closedBall c r))
      (by linarith)).mpr ((hprice c r ⟨hr, hr'⟩).trans (hupper r ⟨hr, hr'⟩))
  obtain ⟨x, hhub⟩ := exists_rigidity_hub h σ hmass hforbid hprice' hfin htotal
    ((ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 8)).trans hL)
  obtain ⟨hxσ, htight⟩ := tight_rigidity_branches h σ hmass hfin htotal hL hhub
  have htight' (z : X) : σ (closedTreeBranch x z) =
      RealTree.lengthMeasure X (closedTreeBranch x z) := by
    rw [closedTreeBranch_eq_insert]
    exact htight z
  have htwo := rigidity_branch_length_lt_two h σ hprice hupper hint hFone hstrict hforbid hL
    hhub hxσ htight'
  have hone := rigidity_branch_length_le_one h σ hprice hupper hforbid hfin hL hxσ htwo htotal htight'
  have hunit := rigidity_unit_branch_tips h σ hprice hupper hint hFone hL hxσ hone htight'
  obtain ⟨tips, hne, hdist, hsep, hcov, hatom, hσ0, hcount⟩ :=
    finite_tip_star_of_unit_branches h σ ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 8)).trans_le hL)
      hunit
  obtain ⟨p, hp⟩ := hne
  exact ⟨x, tips, ⟨p, hp⟩, hxσ, hdist, hsep, hcov, hatom, hσ0, hcount,
    price_eq_one_of_unit_atom σ hprice hmono hint hFone (hatom p hp)⟩

end Burning
