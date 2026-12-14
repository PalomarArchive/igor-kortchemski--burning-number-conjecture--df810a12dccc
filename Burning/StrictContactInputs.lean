module

public import Burning.StrictContact
public import Burning.CompactTwoBalls
public import Burning.MassLengthBridge

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus CompactMassBound
open RealTree (segment)
open scoped ENNReal Interval

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The compact mass estimate at radius one bounds every subtree of length at least two. -/
theorem hasMassBoundAboveTwo_of_finiteAtomic (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hint : IntervalIntegrable M volume 0 1) (hFone : primitive M 1 = 1)
    (hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], TreeMetric Y → FiniteAtomicEstimate (X := Y))
    (hfin : RealTree.lengthMeasure X univ ≠ ∞) : HasMassBoundAboveTwo σ := by
  intro S hS hlo
  have hSfin : RealTree.lengthMeasure X S ≠ ∞ :=
    ((measure_mono (subset_univ S)).trans_lt hfin.lt_top).ne
  have hne : S.Nonempty :=
    nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hlo).ne'
  have htwo : 2 * 1 ≤ (RealTree.lengthMeasure X S).toReal := by
    simpa only [mul_one] using (ENNReal.ofReal_le_iff_le_toReal hSfin).mp hlo
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.compact
  have hb := mass_bound_subtree_of_finiteAtomic h hS.compact hne hS.convex σ
    (fun c _ r hr => hprice c r hr)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
    (hfinite (treeMetric_subtype h hS.convex)) hSfin
    (r := 1) zero_lt_one le_rfl htwo
  simp only [hFone, one_pow, mul_one] at hb
  exact (ENNReal.toReal_le_toReal (measure_ne_top σ S) hSfin).mp hb

/-- Under strict contact, the compact two-ball split theorem forbids a tight split
into two subtrees of lengths strictly less than two. -/
theorem hasForbiddenTightSplit_of_compact_two_balls (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hint : IntervalIntegrable M volume 0 1) (hFone : primitive M 1 = 1)
    (hstrict : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 2 < primitive M r)
    (hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], FiniteSpanTwoBallSplit Y)
    (hfin : RealTree.lengthMeasure X univ ≠ ∞) : HasForbiddenTightSplit σ := by
  intro S x P Q hs hσ hSlo hPsmall hQsmall
  let μ := RealTree.lengthMeasure X
  let L := (μ S).toReal
  let v := max (μ P).toReal (μ Q).toReal
  have hfin' (A : Set X) : μ A ≠ ∞ := ((measure_mono (subset_univ A)).trans_lt hfin.lt_top).ne
  have hL : 2 < L := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (hfin' S)).mp hSlo
  have hv : v < 2 := max_lt (ENNReal.toReal_lt_of_lt_ofReal hPsmall)
    (ENNReal.toReal_lt_of_lt_ofReal hQsmall)
  have hv₀ : 0 ≤ v := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hx : x ∈ P ∩ Q := by rw [hs.inter_eq]; exact mem_singleton _
  have hSc : CompactSubtree S := hs.union_eq ▸
    hs.left_subtree.union_of_mem hs.right_subtree h.1 hx.1 hx.2
  obtain ⟨A, B, hB, hBA, hsum, hA, _, ⟨o, _, hball⟩, hballs⟩ :=
    CompactTwoBalls.compact_two_ball_of_split hfinite h hSc.compact hs.left_subtree.compact hs.right_subtree.compact
      hs.union_eq.symm hSc.convex hs.left_subtree.convex hs.right_subtree.convex hx.1 hx.2
      (show 0 < L by linarith) (ENNReal.ofReal_toReal (hfin' S)).symm hv₀
      ((ENNReal.ofReal_toReal (hfin' P)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((ENNReal.ofReal_toReal (hfin' Q)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have htight : (σ S).toReal = L := congrArg ENNReal.toReal hσ
  have hA' : A < 1 := by linarith
  have hAB : 1 ≤ A + B := by
    apply le_of_not_gt
    intro hlt
    let r := (A+B+1)/2
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hh := ENNReal.toReal_mono (measure_ne_top σ (Metric.closedBall o r))
      (measure_mono (hball.trans (Metric.closedBall_subset_closedBall (by dsimp [r]; linarith))))
    have hrbound := (hh.trans (hprice o r hr)).trans (hupper r hr)
    rw [htight] at hrbound
    linarith [hr.2]
  refine RigidityPrice.no_tight_split_of_square_lt σ hB hBA hA' hL hsum.symm rfl
    (by linarith) hint hFone hprice ?_ htight hstrict
  intro t ht
  have ht' : 0 ≤ t * (1-A) := mul_nonneg ht.1.le (sub_nonneg.mpr hA'.le)
  have htB : t * (1-A) ≤ B :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hA'.le) ht.2.le).trans (by linarith)
  obtain ⟨p, _, q, _, hcov⟩ := hballs (t * (1-A)) ht' htB
  refine ⟨p, q, hcov.trans (union_subset_union_right _ (Metric.closedBall_subset_closedBall ?_))⟩
  have hn := mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr ht.2.le)
  nlinarith only [hn]

/-- The compact mass estimate and equality of total mass and length force the square
lower bound and equality at one. -/
theorem square_lower_and_contact_of_finiteAtomic [Nonempty X] (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M)
    (hint : IntervalIntegrable M volume 0 1) (hFone : primitive M 1 ≤ 1)
    (hfinite : FiniteAtomicEstimate (X := X)) (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : (2 : ℝ) ≤ (RealTree.lengthMeasure X univ).toReal)
    (htotal : σ univ = RealTree.lengthMeasure X univ) :
    (∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ primitive M r) ∧ primitive M 1 = 1 := by
  have hlower (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r ^ 2 ≤ primitive M r := by
    rcases hr.1.eq_or_lt with he | hpos
    · rw [← he]
      simp [primitive]
    have hlen : 2 * r ≤ (RealTree.lengthMeasure X univ).toReal := by linarith [hr.2]
    have hh := mass_bound_of_finiteAtomic h σ hprice
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint) hfinite hfin
      hpos hr.2 hlen
    rw [htotal] at hh
    exact (mul_le_mul_iff_right₀ (lt_of_lt_of_le (by norm_num) hL)).mp hh
  exact ⟨hlower, le_antisymm hFone (by simpa using hlower 1 (by simp))⟩

end Burning
