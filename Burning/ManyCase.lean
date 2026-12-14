module

public import Burning.ManyRegularFinish
public import Burning.ManyZeroDefectFinish

public section

namespace Burning

open MeasureTheory ManyAugmentation
open scoped Classical

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

universe u

/-- Proposition 1.6. A finite piece with the indicated near-extremal packing
admits a cover with the prescribed half-integer radii. -/
theorem many_case : ManyCase.{u} := by
  intro k X _ _ tree T hT hMany
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨I⟩ := exists_manyRankInput tree hT hMany
  obtain ⟨P⟩ := I.exists_extremalPackings
  let s := I.thresholds
  let Y := Space s P.recent P.appendSet
  let : Nonempty ↥P.recent := recent_nonempty I P
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨A⟩ := P.exists_augmented_setup tree hT
  by_cases hRegular : (s.H : ℝ) / 10000 ≤ s.A ∨ 1000 < s.H ∨ 0 < s.M
  · exact A.covers_regular_of_packing I P tree hT hRegular
  · have hAupper := lt_of_not_ge (fun h => hRegular (Or.inl h))
    have hH := le_of_not_gt (fun h => hRegular (Or.inr (Or.inl h)))
    have hM : s.M = 0 := Nat.eq_zero_of_not_pos (fun h => hRegular (Or.inr (Or.inr h)))
    have hCard : Fintype.card ↥P.recent = s.q (6000 * s.H) :=
      (Fintype.card_coe P.recent).trans P.recent_card
    have hThree : 3 ≤ Fintype.card ↥P.recent := by
      rw [Fintype.card_coe]
      exact recent_card_at_least_three I P
    let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
    have hPositive := (A.packing_length_strict hCard).trans_le A.length_bound
    have hA := LargeLabelGroups.caseThree_A_eq_zero s hH (s.neg_inv_pow_six_H_le_A hPositive) hAupper
    exact A.covers_zero_defect I P tree hT hM hA hH

end Burning
