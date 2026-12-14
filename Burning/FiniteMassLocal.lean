module

public import Burning.AtomicMassStep
public import Burning.TwoBallTree

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open PriceCalculus AtomicMassStep

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- At scales above half the maximum split-side length, the actual one- and
two-ball families extend the mass estimate from the lower scales. -/
theorem finite_span_mass_bound_of_small_split (h : TreeMetric X)
    {n : ℕ} (x : Fin (n + 1) → X) (ν : Measure X) [IsFiniteMeasure ν] (M : ℝ → ℝ)
    {P Q : Set X} (hunion : span x = P ∪ Q)
    (hP : ∀ a ∈ P, ∀ b ∈ P, RealTree.segment a b ⊆ P)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, RealTree.segment a b ⊆ Q)
    {split r : ℝ} (hsplit : 0 ≤ split) (hr : 0 < r) (hrL : 2 * r ≤ spanLength x)
    (hsmall : split < 2 * r)
    (hplen : RealTree.lengthMeasure X P ≤ ENNReal.ofReal split)
    (hqlen : RealTree.lengthMeasure X Q ≤ ENNReal.ofReal split)
    (hint : IntervalIntegrable M volume 0 r)
    (hprice : ∀ y ∈ span x, ∀ s ∈ Ioo 0 r, (ν (Metric.closedBall y s)).toReal ≤ M s)
    (hlower : ∀ s, 0 < s → s ≤ split / 2 →
      (ν (span x)).toReal * s ^ 2 ≤ spanLength x * primitive M s) :
    (ν (span x)).toReal * r ^ 2 ≤ spanLength x * primitive M r := by
  obtain ⟨A, B, hB, hBA, hsum, hsplitA, hAB, ⟨o, ho, hone⟩, htwo⟩ :=
    finite_span_two_ball_of_split h x hunion hP hQ hsplit hplen hqlen
  have hA : 0 ≤ A := hB.trans hBA
  have hAr : A < r := by linarith
  have hL : 0 < spanLength x := by linarith
  have interval (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
      IntervalIntegrable M volume a b := hint.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hr.le]
        exact Icc_subset_Icc ha hb)
  refine local_replacement_of_averages M ENNReal.toReal_nonneg hL hB hBA hsplitA hsmall
    hsum.symm hlower ?_ ?_ ?_
  · intro q hAq hqAB hqr
    let C := A + B - q
    have hC : 0 ≤ C := by dsimp [C]; linarith
    have hCA : C ≤ A := by dsimp [C]; linarith
    have hrq : B < q := hBA.trans_lt hAq
    refine mass_le_two_radii_average M hAq hrq rfl
      (interval 0 A le_rfl hA hAr.le) (interval A q hA hAq.le hqr)
      (interval 0 C le_rfl hC (hCA.trans hAr.le)) (interval C A hC hCA hAr.le) ?_
    intro t ht
    let u := A + t * (q - A)
    let v := A - t * (q - B)
    let s := t * (q - A)
    have hs : 0 ≤ s := mul_nonneg ht.1.le (sub_nonneg.mpr hAq.le)
    have hsB : s ≤ B := by
      dsimp [s]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hAq.le)]
    obtain ⟨c, hc, d, hd, hcovers⟩ := htwo s hs hsB
    have hvBig : B - s ≤ v := by
      dsimp [s, v]
      nlinarith [mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr ht.2.le)]
    have hu : u ∈ Ioo 0 r := by
      constructor
      · exact add_pos_of_nonneg_of_pos hA (mul_pos ht.1 (sub_pos.mpr hAq))
      · dsimp [u]
        nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hAq)]
    have hv : v ∈ Ioo 0 r := by
      constructor
      · dsimp [v]
        nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hrq)]
      · dsimp [v]
        nlinarith [mul_pos ht.1 (sub_pos.mpr hrq)]
    have hcov : span x ⊆ Metric.closedBall c u ∪ Metric.closedBall d v :=
      fun z hz => (hcovers hz).imp id
        (fun hz => Metric.closedBall_subset_closedBall hvBig hz)
    change (ν (span x)).toReal ≤ M u + M v
    calc
      _ ≤ (ν (Metric.closedBall c u ∪ Metric.closedBall d v)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcov)
      _ ≤ (ν (Metric.closedBall c u)).toReal + (ν (Metric.closedBall d v)).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le _ _)
      _ ≤ _ := add_le_add (hprice c hc u hu) (hprice d hd v hv)
  · intro _
    linarith
  · intro hs
    have hab : 0 ≤ A + B := add_nonneg hA hB
    refine mass_le_single_radius_average M hs (interval 0 (A + B) le_rfl hab hs.le)
      (interval (A + B) r hab hs.le le_rfl) ?_
    intro t ht
    let R := A + B + t * (r - (A + B))
    have hR : R ∈ Ioo 0 r := by
      constructor
      · exact add_pos_of_nonneg_of_pos hab (mul_pos ht.1 (sub_pos.mpr hs))
      · dsimp [R]
        nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hs)]
    have hmono : A + B ≤ R := le_add_of_nonneg_right (mul_nonneg ht.1.le (sub_nonneg.mpr hs.le))
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (hone.trans (Metric.closedBall_subset_closedBall hmono)))).trans
        (hprice o ho R hR)

end Burning
