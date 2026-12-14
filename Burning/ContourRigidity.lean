module

public import Burning.ContourTransfer
public import Burning.Rigidity
public import Burning.TreeNet

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus
open scoped ENNReal Interval Topology

/-- The upper price estimate uses monotonicity only at interior radii. -/
theorem price_le_one_add_of_monotoneOn_open {M : ℝ → ℝ}
    (hmono : MonotoneOn M (Ioo 0 1)) (hint : IntervalIntegrable M volume 0 1)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, r^2 ≤ primitive M r) (hone : primitive M 1 ≤ 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : M r ≤ 1+r := by
  have h0r : IntervalIntegrable M volume 0 r := hint.mono_set (by
    rw [uIcc_of_le hr.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hr.2.le)
  have hr1 : IntervalIntegrable M volume r 1 := hint.mono_set (by
    rw [uIcc_of_le hr.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hr.1.le le_rfl)
  have htail : (1-r) * M r ≤ ∫ s in r..1, M s := by
    calc
      (1-r) * M r = ∫ _s in r..1, M r := by simp
      _ ≤ ∫ s in r..1, M s := intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le
        intervalIntegrable_const hr1 (fun s hs => hmono hr ⟨hr.1.trans hs.1, hs.2⟩ hs.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0r hr1
  change primitive M r + _ = primitive M 1 at hsplit
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hr.2)).mp
  nlinarith [hF r ⟨hr.1.le, hr.2.le⟩]

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- Any finite measure with a monotone interior price of integral at most one
has its total mass bounded by radius-half packing. -/
theorem mass_le_half_radius_packing (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) (hmono : MonotoneOn M (Ioo 0 1))
    (hint : IntervalIntegrable M volume 0 1) (hone : primitive M 1 ≤ 1)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞) :
    (σ univ).toReal ≤ 2 * max 1 (4 * (RealTree.lengthMeasure X univ).toReal) := by
  let r : ℝ := 1/2
  have hr : r ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [r]
  have h0r : IntervalIntegrable M volume 0 r := hint.mono_set (by
    rw [uIcc_of_le hr.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hr.2.le)
  have hr1 : IntervalIntegrable M volume r 1 := hint.mono_set (by
    rw [uIcc_of_le hr.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hr.1.le le_rfl)
  have hhead : 0 ≤ ∫ s in (0 : ℝ)..r, M s := by
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le
      (intervalIntegrable_const (c := (0 : ℝ))) h0r
      (fun s hs => ENNReal.toReal_nonneg.trans
        (hprice (Classical.choice ‹Nonempty X›) s ⟨hs.1, hs.2.trans hr.2⟩))
    simpa only [intervalIntegral.integral_zero] using hb
  have htail : (1-r) * M r ≤ ∫ s in r..1, M s := by
    calc
      (1-r) * M r = ∫ _s in r..1, M r := by simp
      _ ≤ ∫ s in r..1, M s := intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le
        intervalIntegrable_const hr1 (fun s hs => hmono hr ⟨hr.1.trans hs.1, hs.2⟩ hs.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0r hr1
  change _ = primitive M 1 at hsplit
  have hhalf : M r ≤ 2 := by norm_num [r] at htail; linarith
  let L := (RealTree.lengthMeasure X univ).toReal
  obtain ⟨t, _, hcover, hcard⟩ := exists_finset_subtree_net_card_le h
    (S := univ) (u := r) isCompact_univ univ_nonempty (fun _ _ _ _ => subset_univ _) hr.1
    (show RealTree.lengthMeasure X univ ≤ ENNReal.ofReal L by rw [ENNReal.ofReal_toReal hfin])
  have hcov : (univ : Set X) ⊆ ⋃ c : ↥t, closedBall (c : X) r := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, mem_closedBall.mpr (dist_comm x c ▸ hcx)⟩
  have hsum : σ univ ≤ ∑ c : ↥t, σ (closedBall (c : X) r) :=
    (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
  have hsumfin : (∑ c : ↥t, σ (closedBall (c : X) r)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top σ _)
  have hmass := ENNReal.toReal_mono hsumfin hsum
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top σ _)] at hmass
  have hreal : (∑ c : ↥t, (σ (closedBall (c : X) r)).toReal) ≤ 2 * (t.card : ℝ) := by
    calc
      _ ≤ ∑ _c : ↥t, (2 : ℝ) := Finset.sum_le_sum (fun c _ => (hprice c r hr).trans hhalf)
      _ = 2 * (t.card : ℝ) := by simp [mul_comm]
  refine hmass.trans (hreal.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  convert hcard using 2
  norm_num [r]
  ring

/-- The limiting mass equals the limiting length. The common price determines
whether the compact limit is an interval or a unit star. -/
theorem mass_length_and_rigidity_of_price (h : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) (hmono : MonotoneOn M (Ioo 0 1))
    (hint : IntervalIntegrable M volume 0 1) (hone : primitive M 1 ≤ 1)
    {B L : ℝ} (hB : 16 < B) (hBL : B ≤ L) (hLength : LengthLE (univ : Set X) L)
    (hTotal : (σ univ).toReal = L) :
    RealTree.lengthMeasure X univ = ENNReal.ofReal L ∧ primitive M 1 = 1 ∧
      (IntervalConclusion σ M ∨ UnitStarConclusion σ M) := by
  let μ := RealTree.lengthMeasure X univ
  have hL0 : 0 ≤ L := by linarith
  have hμ : μ ≤ ENNReal.ofReal L := (lengthLE_univ_iff_lengthMeasure h hL0).mp hLength
  have hfin : μ ≠ ∞ := (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  have hpack := mass_le_half_radius_packing h σ hprice hmono hint hone hfin
  rw [hTotal] at hpack
  have hbig := two_lt_length_of_mass_packing hB hBL hpack
  have hmass := mass_bound_of_finiteAtomic h σ hprice
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
    (finiteAtomicEstimate h) hfin (r := 1) zero_lt_one le_rfl (by simpa using hbig.le)
  rw [hTotal] at hmass
  have hmass' : L ≤ μ.toReal * primitive M 1 := by simpa using hmass
  have hle : μ.toReal ≤ L := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq
    (ENNReal.toReal_ofReal hL0)
  obtain ⟨hEq, _, hIntegral⟩ := mass_length_squeeze hB hBL hpack hmass' hone hle
  have hEq' : μ = ENNReal.ofReal L := (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal hEq)
  have htotal' : σ univ = μ := by
    rw [hEq', ← hTotal, ENNReal.ofReal_toReal (measure_ne_top σ _)]
  have hL8 : ENNReal.ofReal 8 ≤ μ := hEq' ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hFlower := (square_lower_and_contact_of_finiteAtomic h σ hprice hint hone
    (finiteAtomicEstimate h) hfin (by exact hbig.le) htotal').1
  have hb (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : M r ≤ 2 :=
    (price_le_one_add_of_monotoneOn_open hmono hint hFlower hone hr).trans (by linarith [hr.2])
  have hnonneg (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ M r :=
    ENNReal.toReal_nonneg.trans (hprice (Classical.choice ‹Nonempty X›) r hr)
  let M' (r : ℝ) := if r ∈ Ioo (0 : ℝ) 1 then M r else if r = 1 then 2 else 0
  have hMeq : EqOn M' M (Ioo (0 : ℝ) 1) := fun r hr => ite_eq_left hr
  have hM0 : M' 0 = 0 := by norm_num [M']
  have hM1 : M' 1 = 2 := by norm_num [M']
  have hMmono : MonotoneOn M' (Icc 0 1) := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with hzero | hxpos
    · rw [← hzero, hM0]
      rcases hy.2.eq_or_lt with hy1 | hy1
      · rw [hy1, hM1]; norm_num
      · by_cases hy0 : y = 0
        · rw [hy0, hM0]
        · have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy1⟩
          exact (hMeq hy').symm ▸ hnonneg y hy'
    · rcases hy.2.eq_or_lt with hy1 | hy1
      · subst y
        rw [hM1]
        rcases hx.2.eq_or_lt with hx1 | hx1
        · rw [hx1, hM1]
        · exact (hMeq ⟨hxpos, hx1⟩).symm ▸ hb x ⟨hxpos, hx1⟩
      · rw [hMeq ⟨hxpos, hxy.trans_lt hy1⟩, hMeq ⟨hxpos.trans_le hxy, hy1⟩]
        exact hmono ⟨hxpos, hxy.trans_lt hy1⟩ ⟨hxpos.trans_le hxy, hy1⟩ hxy
  have hae : M' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] M := by
    change ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), M' r = M r
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun _ hr => hMeq hr
  have hae' : M' =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] M :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc hae
  have hint' : IntervalIntegrable M' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr hae'.symm)
  have hF' : primitive M' 1 = primitive M 1 := by
    simp only [primitive, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae hae'
  have hp' : ClosedBallPrice σ M' := fun x r hr => (hprice x r hr).trans_eq (hMeq hr).symm
  refine ⟨hEq', hIntegral, ?_⟩
  rcases (compact_tree_rigidity h σ hp' hMmono hint' (hF'.trans_le hone) hfin hL8 htotal').2.1 with
    ⟨huv, hm, hM⟩ | ⟨x, t, ht, hx, ht1, hsep, hcov, hatom, hout, hcard, hM⟩
  · exact Or.inl ⟨huv, hm, fun r hr => (hMeq hr).symm.trans (hM r hr)⟩
  · exact Or.inr ⟨x, t, ht, hx, ht1, hsep, hcov, hatom, hout, hcard,
      fun r hr => (hMeq hr).symm.trans (hM r hr)⟩

end Burning
