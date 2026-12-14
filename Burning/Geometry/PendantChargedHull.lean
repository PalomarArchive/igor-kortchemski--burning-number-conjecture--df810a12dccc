module

public import Burning.Geometry.PendantLength
public import Burning.ManyExtremalMarks

public section

namespace Burning.PendantExtension

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

attribute [local instance] metricSpace

variable {X I : Type*} [MetricSpace X] [Fintype I] (mark : I → X) (charge : I → ℝ)

omit [Fintype I] in
/-- A nonnegative charge is the exact added distance from an old point to
another mark's charged endpoint, including a zero charge. -/
theorem dist_old_endpoint (x : X) (i : I) (hi : 0 ≤ charge i) :
    dist (old mark charge x) (endpoint mark charge i) = dist x (mark i) + charge i := by
  unfold endpoint
  split
  · exact dist_old_tip mark charge x i _
  · rename_i hnot
    have he := le_antisymm (le_of_not_gt hnot) hi
    rw [(isometry_old mark charge).dist_eq, he, add_zero]

omit [Fintype I] in
/-- Two distinct charged tips have their original distance and the charges
of both attached segments. -/
theorem dist_endpoints_ne {i j : I} (hij : i ≠ j) (hi : 0 ≤ charge i) (hj : 0 ≤ charge j) :
    dist (endpoint mark charge i) (endpoint mark charge j) = dist (mark i) (mark j) + charge i + charge j := by
  by_cases hp : 0 < charge i <;> by_cases hq : 0 < charge j
  · rw [endpoint, endpoint, dite_eq_left hp, dite_eq_left hq]
    exact dist_tip_ne mark charge hij hp hq
  · have he : charge j = 0 := le_antisymm (le_of_not_gt hq) hj
    rw [endpoint, endpoint, dite_eq_left hp, dite_eq_right hq, dist_tip_old, he, add_zero]
  · have he : charge i = 0 := le_antisymm (le_of_not_gt hp) hi
    rw [endpoint, endpoint, dite_eq_right hp, dite_eq_left hq, dist_old_tip, he, add_zero]
  · have h₁ : charge i = 0 := le_antisymm (le_of_not_gt hp) hi
    have h₂ : charge j = 0 := le_antisymm (le_of_not_gt hq) hj
    rw [endpoint, endpoint, dite_eq_right hp, dite_eq_right hq, (isometry_old mark charge).dist_eq,
      h₁, h₂, add_zero, add_zero]

variable [CompactSpace X] [CompactSpace (Carrier mark charge)]

/-- The hull of charged tips retains the entire original marked hull, since
each old mark is on a path between two charged tips. -/
theorem chargedHull_eq_enlargement [Nontrivial I]
    (hX : TreeMetric X) (hY : TreeMetric (Carrier mark charge)) (hc : ∀ i, 0 ≤ charge i) :
    indexedTreeSpan (endpoint mark charge) =
      (old mark charge '' indexedTreeSpan mark) ∪ ⋃ i, arm mark charge i := by
  classical
  have hcard : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e : Fin (n + 1) ≃ I := (finCongr hn.symm).trans (Fintype.equivFin I).symm
  let sample := mark ∘ e
  have heq : span sample = indexedTreeSpan mark := by
    have hs : span sample = indexedTreeSpan sample := by
      ext x
      rw [mem_indexedTreeSpan_iff]
      exact mem_iUnion₂
    rw [hs]
    apply indexedTreeSpan_eq_of_range_eq
    apply Set.Subset.antisymm
    · rintro z ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro z ⟨j, rfl⟩
      exact ⟨e.symm j, by simp [sample]⟩
  have hbase (i : I) : mark i ∈ span sample := by rw [heq]; exact indexedTreeSpan_mark_mem mark i
  have hbig := enlarged_eq_indexedTreeSpan mark charge hX hY sample hbase hc
  rw [← heq, hbig]
  let U := indexedTreeSpan (endpoint mark charge)
  have huv := indexedTreeSpan_convex hY (endpoint mark charge)
  have hsites (i : I) : old mark charge (mark i) ∈ U := by
    obtain ⟨j, hji⟩ := exists_ne i
    apply huv _ (indexedTreeSpan_mark_mem _ i) _ (indexedTreeSpan_mark_mem _ j)
    rw [mem_segment_iff, dist_comm (endpoint mark charge i) (old mark charge (mark i)),
      dist_attachment_endpoint mark charge i (hc i), dist_old_endpoint mark charge (mark i) j (hc j),
      dist_endpoints_ne mark charge hji.symm (hc i) (hc j)]
    ring
  refine le_antisymm ?_ ?_
  · apply indexedTreeSpan_mono
    rintro z ⟨i, rfl⟩
    exact ⟨.inr i, rfl⟩
  · have hh (j : Fin (n + 1) ⊕ I) : Sum.elim (old mark charge ∘ sample) (endpoint mark charge) j ∈ U := by
      rcases j with j | j
      · exact hsites (e j)
      · exact indexedTreeSpan_mark_mem _ j
    intro z hz
    obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff _ _).mp hz
    exact huv _ (hh i) _ (hh j) hz

/-- Charging the tips increases the finite hull length by at most the sum
of the charges. -/
theorem chargedHull_length_le [Nontrivial I]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Carrier mark charge)] [BorelSpace (Carrier mark charge)]
    (hX : TreeMetric X) (hY : TreeMetric (Carrier mark charge)) (hc : ∀ i, 0 ≤ charge i) :
    RealTree.lengthMeasure (Carrier mark charge) (indexedTreeSpan (endpoint mark charge)) ≤
      ENNReal.ofReal ((RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal + ∑ i, charge i) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : Fin (n + 1) ≃ I := (finCongr hn.symm).trans (Fintype.equivFin I).symm
  let sample := mark ∘ e
  have heq : span sample = indexedTreeSpan mark := by
    have hs : span sample = indexedTreeSpan sample := by
      ext x
      rw [mem_indexedTreeSpan_iff]
      exact mem_iUnion₂
    rw [hs]
    apply indexedTreeSpan_eq_of_range_eq
    apply Set.Subset.antisymm
    · rintro z ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro z ⟨j, rfl⟩
      exact ⟨e.symm j, by simp [sample]⟩
  have hnonneg : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  rw [chargedHull_eq_enlargement mark charge hX hY hc, ← heq, length_span hX,
    ENNReal.toReal_ofReal hnonneg]
  exact embedded_span_arm_length_le mark charge hX hY sample hc

end Burning.PendantExtension
