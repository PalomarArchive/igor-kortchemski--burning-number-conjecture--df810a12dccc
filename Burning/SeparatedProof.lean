module

public import Burning.Geometry.ChargedBranchSplit
public import Burning.Geometry.ChargedGateBranches

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Every saturated separated marked hull of leaves has a permissible
split for the charged odd-width induction. -/
theorem chargedBranchSplitAtSaturation (tree : TreeMetric X) : ChargedBranchSplitAtSaturation X := by
  classical
  intro q hq mark R b hR hLeaf hSep _ hExcess
  cases q with
  | zero => omega
  | succ n =>
    obtain ⟨o, ho⟩ := ChargedBranchSplit.exists_markedCentroid tree mark
    have hInjective : Function.Injective mark := by
      intro i j h
      by_contra hne
      have := hSep i j hne
      rw [h, dist_self] at this
      linarith
    have hCentroid : o ∈ span mark ∧ ∀ a : X, 2 * (directionMarkFinset mark o a).card ≤ n + 1 := by
      unfold IsMarkedCentroid at ho
      exact ho
    exact charged_branchSplit_of_centroid tree hq mark R b
      ((indexedTreeSpan_eq_span mark).symm ▸ hCentroid.1) hCentroid.2 hLeaf hInjective hExcess

/-- The odd-width assignment of §6.2 in a compact real tree. -/
theorem chargedOddWidthAssignment (tree : TreeMetric X) : ChargedOddWidthAssignment X :=
  chargedOddWidthAssignment_of_split tree (chargedBranchSplitAtSaturation tree)

/-- The strictly separated leaf case of §6.3. A finite metric tree of
length at most (k^2) with (k) leaves separated by more than (2k-1)
admits the prescribed (k) balls. -/
theorem covers_span_of_separated_leaves (tree : TreeMetric X)
    {n k : ℕ} (hk : 3 ≤ k) (sample : Fin (n + 1) → X)
    (hLength : spanLength sample ≤ (k : ℝ)^2)
    (mark : Fin k → X) (hLeaf : ∀ i, mark i ∈ leaves (span sample))
    (hSep : ∀ i j, i ≠ j → 2 * ((k : ℝ) - 1 / 2) < dist (mark i) (mark j)) :
    Covers (span sample) k :=
  covers_span_of_separated_leaves_and_split tree (chargedBranchSplitAtSaturation tree)
    hk sample hLength mark hLeaf hSep

end Burning
