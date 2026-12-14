module

public import Burning.Geometry.PendantChargedHull

public section

namespace Burning.CappedTerminalSites

open Finset Set Metric MeasureTheory BGW.ContinuumTrees

attribute [local instance] PendantExtension.metricSpace

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [Fintype I] [DecidableEq I] [Nonempty I]
variable [MeasurableSpace X] [BorelSpace X]
variable {mark : I → X} {R : ℝ} (D : CappedTerminalSites mark R)

/-- The extra length of a private tree outside its terminal stem. -/
@[expose] noncomputable def charge (h : TreeMetric X) (U : Set X) (i : I) :=
  (RealTree.lengthMeasure X (D.privateTree h U i)).toReal - D.stemLength i

/-- A private tree contains its stem, so its charge is nonnegative. -/
theorem charge_nonneg (h : TreeMetric X) {U : Set X} (hF : indexedTreeSpan mark ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤) (i : I) : 0 ≤ D.charge h U i := by
  unfold charge
  rw [← D.privateTree_off_length h hF hfin i]
  exact ENNReal.toReal_nonneg

/-- A charged tip hull fits in the total length budget of the augmented tree. -/
theorem charged_tip_hull_length_le [Nontrivial I]
    (h : TreeMetric X) {U : Set X} (hU : IsCompact U) (hF : indexedTreeSpan mark ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hCharge : TreeMetric (PendantExtension.Carrier mark (D.charge h U)))
    [CompactSpace (PendantExtension.Carrier mark (D.charge h U))]
    [MeasurableSpace (PendantExtension.Carrier mark (D.charge h U))]
    [BorelSpace (PendantExtension.Carrier mark (D.charge h U))] :
    RealTree.lengthMeasure _ (indexedTreeSpan (PendantExtension.endpoint mark (D.charge h U))) ≤
      RealTree.lengthMeasure X U := by
  have hlen := PendantExtension.chargedHull_length_le mark (D.charge h U) h hCharge
    (D.charge_nonneg h hF hfin)
  have hcost := D.sum_privateTree_off_length_le h hU hF hfin hsep
  apply hlen.trans
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  change ∑ i, D.charge h U i ≤ _ at hcost
  linarith

/-- The connector and the detours at any chosen set of sites use at most
twice the residual length budget. -/
theorem connector_length_add_twice_charges_le [Nontrivial I]
    (h : TreeMetric X) {U : Set X} (hU : IsCompact U) (hF : indexedTreeSpan mark ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j)) {Δ : ℝ}
    (hbudget : (RealTree.lengthMeasure X U).toReal ≤ (Fintype.card I : ℝ) * R + Δ)
    (chosen : Finset I) :
    (RealTree.lengthMeasure X D.connector).toReal + ∑ i ∈ chosen, 2 * D.charge h U i ≤ 2 * Δ := by
  have htotal := D.sum_privateTree_off_length_le h hU hF hfin hsep
  change ∑ i, D.charge h U i ≤ _ at htotal
  have hcost : (∑ i ∈ chosen, D.charge h U i) ≤ ∑ i, D.charge h U i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => D.charge_nonneg h hF hfin i)
  have hK := (D.terminal_sites_length_budget h hF hfin hsep hbudget).2.2.2
  rw [← Finset.mul_sum]
  linarith

end Burning.CappedTerminalSites
