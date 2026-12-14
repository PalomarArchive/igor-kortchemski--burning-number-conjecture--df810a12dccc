module

public import Burning.Geometry.FewCertificate

public section

namespace Burning.FewCutPreparation

open Set MeasureTheory BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} (P : FewCutPreparation T k)

/-- The diameters of the final pieces sum to at most the initial length budget. -/
theorem sum_final_diameters_le (A : ∀ i : Fin P.finalCount, FewFinalDiameter (P.pieces (.inr i)) k) :
    (∑ i, (A i).diameter) ≤ (k : ℝ)^2 := by
  have hdiam (i : Fin P.finalCount) : (A i).diameter ≤ (RealTree.lengthMeasure X (P.pieces (.inr i))).toReal := by
    rw [(A i).budget.total_length]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      ((A i).geometry.height_nonneg j).trans ((A i).budget.height_le_length j))
  have hcut : (0 : ℝ) ≤ ∑ i, P.cutWidth i := Finset.sum_nonneg fun i _ ↦ P.cutWidth_nonneg i
  have hgain : (0 : ℝ) ≤ (if P.cutCount = 0 then 0 else (k : ℝ) * (P.cutCount + P.finalCount : ℕ) / 1024) := by
    split <;> positivity
  calc
    _ ≤ ∑ i, (RealTree.lengthMeasure X (P.pieces (.inr i))).toReal := Finset.sum_le_sum fun i _ ↦ hdiam i
    _ ≤ _ := by linarith [P.budget]

end Burning.FewCutPreparation
