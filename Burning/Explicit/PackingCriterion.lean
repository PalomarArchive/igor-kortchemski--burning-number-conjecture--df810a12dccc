module

public import Burning.Explicit.PackingRegular
public import Burning.Explicit.PackingZeroDefect
public import Burning.Explicit.PackingCoverFinish

public section

namespace Burning.Explicit

open MeasureTheory BGW.ContinuumTrees PackingRaised
open scoped Classical

attribute [local instance] PendantExtension.metricSpace PackingRaised.space_compact

universe u

/-- Proposition 1.4. A piece with the prescribed near-extremal packing admits
a cover by the prescribed radii. -/
theorem covers_of_many12 {X : Type u} [MetricSpace X] [CompactSpace X]
    (tree : TreeMetric X) {T : Set X} {k : ℕ} (hT : Piece T k) (hmany : Many12 T k) :
    Covers T k := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨I⟩ := PackingExtremal.exists_input tree hT hmany
  obtain ⟨P⟩ := I.exists_extremalPackings
  let s := I.thresholds
  let Y := Space s P.recent P.appendSet
  let : Nonempty ↥P.recent := recent_nonempty P
  let : Nontrivial ↥P.recent := recent_nontrivial P
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨A⟩ := exists_augmented_setup P tree hT
  have hCard : Fintype.card ↥P.recent = s.q (6000 * s.H) :=
    (Fintype.card_coe P.recent).trans P.recent_card
  by_cases hRegular : (7 / 10000 : ℝ) * s.H ≤ s.A ∨ 1000 < s.H ∨ 0 < s.M
  · obtain ⟨E, hE, p, initialDemand, exceptionalDemand, hInit, hDiam, hExDiam, hSmall, hCentral⟩ :=
      PackingRegular.exists_demands P A tree hT hRegular
    simpa only [I.rank_eq] using A.covers_of_allocation hT.1 hCard hE p
      initialDemand exceptionalDemand hInit hDiam hExDiam hSmall hCentral
  · have hAupper := lt_of_not_ge (fun h => hRegular (Or.inl h))
    have hH := le_of_not_gt (fun h => hRegular (Or.inr (Or.inl h)))
    have hM : s.M = 0 := Nat.eq_zero_of_not_pos (fun h => hRegular (Or.inr (Or.inr h)))
    have hPositive : s.r * s.RStar < (s.k : ℝ)^2 + s.slack := by
      obtain ⟨i, j, hij⟩ := exists_pair_ne ↥P.recent
      have hHull := ThresholdMarkBudget.card_mul_lt_hullLength A.tree
        (marks s P.recent P.appendSet) s.RStar_pos A.mark_separated hij
      change _ < (RealTree.lengthMeasure Y (indexedTreeSpan (marks s P.recent P.appendSet))).toReal at hHull
      have hU := ENNReal.toReal_mono A.length_ne_top (measure_mono A.mark_subset)
      simpa only [PackingThresholds.Input.r, hCard] using hHull.trans_le (hU.trans A.length_bound)
    have hA := PackingCases.caseThree_A_eq_zero s hH hAupper hPositive
    exact PackingZeroDefect.covers_zero_defect P A tree hT hM hA hH

end Burning.Explicit
