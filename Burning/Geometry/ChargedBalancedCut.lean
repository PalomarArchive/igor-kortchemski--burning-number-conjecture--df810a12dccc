module

public import Burning.ChargedWidths

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Move a cut towards the side with surplus until both rooted sides have
weighted excess (m/2). The cut stays between every pair of opposite marks.
The unrooted budget ensures that the cut stops by the gate of the surplus side. -/
theorem exists_balanced_charged_cut (tree : TreeMetric X) {q m : ℕ} (hm : 2 ≤ m)
    (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ)
    (e : Fin m ⊕ Fin m ≃ Fin q) (o : X)
    (hCross : ∀ i j, dist (mark (e (.inl i))) (mark (e (.inr j))) =
      dist (mark (e (.inl i))) o + dist o (mark (e (.inr j))))
    (hTotal : chargedRootedExcess (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i))) o +
      chargedRootedExcess (fun i => mark (e (.inr i))) R (fun i => b (e (.inr i))) o = m)
    (hSurplus : (m : ℝ) / 2 ≤
      chargedRootedExcess (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i))) o)
    (hAtGate : chargedHullExcess (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i))) ≤ m / 2) :
    ChargedBranchSplit mark R b := by
  let L (i : Fin m) := mark (e (.inl i))
  let M (i : Fin m) := mark (e (.inr i))
  let bL (i : Fin m) := b (e (.inl i))
  let bM (i : Fin m) := b (e (.inr i))
  let i₀ : Fin m := ⟨0, by omega⟩
  let δ := chargedRootedExcess L R bL o - (m : ℝ) / 2
  obtain ⟨p, ⟨hp, hpGate⟩, _⟩ := exists_unique_gate tree (indexedTreeSpan_isCompact tree L)
    ⟨L i₀, indexedTreeSpan_mark_mem L i₀⟩ (indexedTreeSpan_convex tree L) o
  obtain ⟨r, ⟨hr, hrGate⟩, _⟩ := exists_unique_gate tree (indexedTreeSpan_isCompact tree M)
    ⟨M i₀, indexedTreeSpan_mark_mem M i₀⟩ (indexedTreeSpan_convex tree M) o
  have hpLen := chargedRootedExcess_eq_add_gate_distance tree L R bL hp hpGate
  have hrLen := chargedRootedExcess_eq_add_gate_distance tree M R bM hr hrGate
  have hδ₀ : 0 ≤ δ := sub_nonneg.mpr hSurplus
  have hδp : δ ≤ dist o p := by
    change chargedHullExcess L R bL ≤ (m : ℝ) / 2 at hAtGate
    dsimp only [δ]
    linarith only [hAtGate, hpLen]
  obtain ⟨z, _, hoz, hzp⟩ := exists_point_on_segment_at_dist tree hδ₀ hδp
  have hpGate' (x : X) (hx : x ∈ indexedTreeSpan L) : dist z x = dist z p + dist p x := by
    apply le_antisymm (dist_triangle _ _ _)
    linarith only [hpGate x hx, dist_triangle o z x, hoz, hzp]
  have hLeft (i : Fin m) : dist (L i) z = dist (L i) o - δ := by
    linarith only [hpGate' _ (indexedTreeSpan_mark_mem L i), hpGate _ (indexedTreeSpan_mark_mem L i),
      hzp, dist_comm (L i) z, dist_comm (L i) o]
  have hRight (j : Fin m) : dist z (M j) = δ + dist o (M j) := by
    have hc : dist (L i₀) (M j) = dist (L i₀) o + dist o (M j) := hCross i₀ j
    apply le_antisymm
    · linarith only [dist_triangle z o (M j), dist_comm z o, hoz]
    · linarith only [dist_triangle (L i₀) z (M j), hLeft i₀, hc]
  have hzR : dist z r = δ + dist o r := by
    apply le_antisymm
    · linarith only [dist_triangle z o r, dist_comm z o, hoz]
    · linarith only [dist_triangle z r (M i₀), hRight i₀, hrGate _ (indexedTreeSpan_mark_mem M i₀)]
  have hrGate' := CappedTerminalSites.indexedTreeSpan_gate_of_marks tree M hr
    (x := z) (fun j => by linarith only [hRight j, hzR, hrGate _ (indexedTreeSpan_mark_mem M j)])
  have hLeftLen := chargedRootedExcess_eq_add_gate_distance tree L R bL hp hpGate'
  have hRightLen := chargedRootedExcess_eq_add_gate_distance tree M R bM hr hrGate'
  have hTotal : chargedRootedExcess L R bL o + chargedRootedExcess M R bM o = m := hTotal
  refine ChargedBranchSplit.balanced hm e z (fun i j => ?_) (show chargedRootedExcess L R bL z ≤ m / 2 from ?_)
    (show chargedRootedExcess M R bM z ≤ m / 2 from ?_)
  · change dist (L i) (M j) = dist (L i) z + dist z (M j)
    have hc : dist (L i) (M j) = dist (L i) o + dist o (M j) := hCross i j
    linarith only [hc, hLeft i, hRight j]
  · dsimp only [δ] at hzp
    linarith only [hLeftLen, hpLen, hzp]
  · dsimp only [δ] at hzR
    linarith only [hRightLen, hrLen, hzR, hTotal]

end Burning
