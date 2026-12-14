module

public import Burning.Geometry.TerminalBranches
public import Burning.Geometry.RestoredPartition

public section

namespace Burning.CappedTerminalSites

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [Fintype I] [DecidableEq I]
variable {mark : I → X} {ρ : ℝ} (T : CappedTerminalSites mark ρ)

omit [CompactSpace X] in
private theorem sites_ordered (h : TreeMetric X) {i j : I} (hij : i ≠ j)
    (hsep : 2 * ρ < dist (mark i) (mark j)) :
    T.site i ∈ segment (mark i) (T.site j) ∧
      T.site j ∈ segment (T.site i) (mark j) := by
  have hleft := T.site_mem_segment_mark h hij
  have hright := T.site_mem_segment_mark h (Ne.symm (show i ≠ j from hij))
  rw [segment_comm] at hright
  have hlen : dist (mark i) (T.site i) ≤ dist (mark i) (T.site j) := by
    have hj := mem_segment_iff.mp hright
    linarith [T.stemLength_le i, T.stemLength_le j,
      show dist (mark i) (T.site i) = T.stemLength i from rfl,
      show dist (T.site j) (mark j) = T.stemLength j by rw [dist_comm]; rfl]
  have h1 := mem_prefix_segment h.1 hleft hright hlen
  refine ⟨h1, mem_segment_iff.mpr ?_⟩
  linarith [mem_segment_iff.mp h1, mem_segment_iff.mp hleft, mem_segment_iff.mp hright]

omit [CompactSpace X] in
private theorem shadow_segment_closed (h : TreeMetric X) (p a : X) :
    ∀ x ∈ {y | a ∈ segment p y}, ∀ y ∈ {y | a ∈ segment p y},
      segment x y ⊆ {y | a ∈ segment p y} := by
  intro x hx y hy z hz
  have h1 := segment_subset_union_segments h.1 x y a hz
  rcases h1 with hzx | hzy
  · rw [segment_comm] at hzx
    have hh := mem_segment_iff.mp hx
    have hza := mem_segment_iff.mp hzx
    apply mem_segment_iff.mpr
    exact le_antisymm (by linarith [dist_triangle p z x]) (dist_triangle p a z)
  · have hh := mem_segment_iff.mp hy
    have hza := mem_segment_iff.mp hzy
    apply mem_segment_iff.mpr
    exact le_antisymm (by linarith [dist_triangle p z y]) (dist_triangle p a z)

/-- Move the unmatched marks to the ends of their capped stems. -/
@[expose] def trimmedMark (unmatched : Finset I) (i : I) :=
  if i ∈ unmatched then T.site i else mark i

@[expose] noncomputable def trimmedHull (unmatched : Finset I) : Set X :=
  indexedTreeSpan (T.trimmedMark unmatched)

variable {T}

/-- The selected stems can be pruned even when marks outside the selected
family are too close to each other for that cap. -/
theorem trimmedHull_union_stems (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j)) :
    indexedTreeSpan mark = T.trimmedHull unmatched ∪ ⋃ i ∈ unmatched, T.stem i := by
  classical
  have hm (i : I) : T.trimmedMark unmatched i ∈ indexedTreeSpan mark := by
    unfold trimmedMark
    split
    · exact T.site_mem h _
    · exact indexedTreeSpan_mark_mem mark _
  have hn (i : I) (hi : i ∉ unmatched) : mark i ∈ T.trimmedHull unmatched := by
    simpa only [trimmedHull, trimmedMark, ite_eq_right hi] using indexedTreeSpan_mark_mem (T.trimmedMark unmatched) i
  have hsub : T.trimmedHull unmatched ⊆ indexedTreeSpan mark := by
    intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    exact indexedTreeSpan_convex h mark _ (hm i) _ (hm j) hx
  refine Subset.antisymm ?_ (union_subset hsub (iUnion₂_subset fun i _ => T.stem_subset h i))
  intro x hx
  obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
  by_cases hij : i = j
  · subst j
    rw [segment_self_eq_singleton, mem_singleton_iff] at hx
    subst x
    by_cases hi : i ∈ unmatched
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, RealTree.left_mem_segment _ _⟩)
    · exact Or.inl (hn i hi)
  have hfirst : T.trimmedMark unmatched i ∈ segment (mark i) (mark j) := by
    unfold trimmedMark
    split
    · exact T.site_mem_segment_mark h hij
    · exact RealTree.left_mem_segment _ _
  have hlast : T.trimmedMark unmatched j ∈ segment (T.trimmedMark unmatched i) (mark j) := by
    by_cases hi : i ∈ unmatched <;> by_cases hj : j ∈ unmatched
    · simp only [trimmedMark, ite_eq_left hi, ite_eq_left hj]
      exact (sites_ordered T h hij (hsep hi hj hij)).2
    · simp only [trimmedMark, ite_eq_right hj]
      exact RealTree.right_mem_segment _ _
    · simp only [trimmedMark, ite_eq_right hi, ite_eq_left hj, segment_comm (mark i) (mark j)]
      exact T.site_mem_segment_mark h (Ne.symm (show i ≠ j from hij))
    · simp only [trimmedMark, ite_eq_right hj]
      exact RealTree.right_mem_segment _ _
  rw [segment_eq_union_of_mem h.1 hfirst, segment_eq_union_of_mem h.1 hlast] at hx
  rcases hx with hx | hx | hx
  · by_cases hi : i ∈ unmatched
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, by simpa only [stem, trimmedMark, ite_eq_left hi] using hx⟩)
    · rw [trimmedMark, ite_eq_right hi, segment_self_eq_singleton, mem_singleton_iff] at hx
      exact Or.inl (hx.symm ▸ hn i hi)
  · exact Or.inl ((mem_indexedTreeSpan_iff _ _).mpr ⟨i, j, hx⟩)
  · by_cases hj : j ∈ unmatched
    · apply Or.inr (mem_iUnion₂.mpr ⟨j, hj, ?_⟩)
      change x ∈ segment (mark j) (T.site j)
      rwa [trimmedMark, ite_eq_left hj, segment_comm] at hx
    · rw [trimmedMark, ite_eq_right hj, segment_self_eq_singleton, mem_singleton_iff] at hx
      exact Or.inl (hx.symm ▸ hn j hj)

omit [CompactSpace X] in
/-- A retained point of a removed stem can only be its site. -/
theorem trimmedHull_inter_stem_subset (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    {i : I} (hi : i ∈ unmatched) : T.trimmedHull unmatched ∩ T.stem i ⊆ {T.site i} := by
  intro x hx
  have all (j : I) : T.site i ∈ segment (mark i) (T.trimmedMark unmatched j) := by
    by_cases he : j = i
    · subst j
      rw [trimmedMark, ite_eq_left hi]
      exact RealTree.right_mem_segment _ _
    · by_cases hj : j ∈ unmatched
      · rw [trimmedMark, ite_eq_left hj]
        exact (sites_ordered T h (Ne.symm (show j ≠ i from he)) (hsep hi hj (Ne.symm (show j ≠ i from he)))).1
      · rw [trimmedMark, ite_eq_right hj]
        exact T.site_mem_segment_mark h (Ne.symm (show j ≠ i from he))
  obtain ⟨j, l, hx'⟩ := (mem_indexedTreeSpan_iff _ _).mp hx.1
  have hsite := shadow_segment_closed h (mark i) (T.site i) _ (all j) _ (all l) hx'
  have hstem := mem_segment_iff.mp hx.2
  change T.site i ∈ segment (mark i) x at hsite
  exact Set.mem_singleton_iff.mpr (dist_le_zero.mp (by
    linarith [mem_segment_iff.mp hsite, dist_comm (T.site i) x]))

variable [MeasurableSpace X] [BorelSpace X]

/-- No length is lost beyond the explicitly removed stems. -/
theorem trimmedHull_length_add_stems (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j)) :
    (RealTree.lengthMeasure X (T.trimmedHull unmatched)).toReal +
      ∑ i ∈ unmatched, T.stemLength i =
        (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal := by
  classical
  let μ := RealTree.lengthMeasure X
  let K := T.trimmedHull unmatched
  let A := ⋃ i ∈ unmatched, T.stem i
  have hu : indexedTreeSpan mark = K ∪ A := trimmedHull_union_stems h unmatched hsep
  have hAmeas : MeasurableSet A := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    RealTree.measurableSet_segment _ _
  have hcap : (K ∩ A).Finite := by
    apply (unmatched.image T.site).finite_toSet.subset
    rintro x ⟨hx, hxA⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
    have he := Set.mem_singleton_iff.mp (trimmedHull_inter_stem_subset h unmatched hsep hi ⟨hx, hxi⟩)
    exact Finset.mem_image.mpr ⟨i, hi, he.symm⟩
  have hcapNull : μ (K ∩ A) = 0 := finiteSet_lengthMeasure_zero hcap
  have hA : μ (indexedTreeSpan mark) = μ K + μ A := by
    simpa only [hcapNull, add_zero, ← hu] using (measure_union_add_inter (μ := μ) K hAmeas)
  have hfAll : μ (indexedTreeSpan mark) ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top h mark
  have hKfin : μ K ≠ ⊤ := ne_top_of_le_ne_top hfAll (measure_mono (hu ▸ subset_union_left))
  have hAfin : μ A ≠ ⊤ := ne_top_of_le_ne_top hfAll (measure_mono (hu ▸ subset_union_right))
  have hp : (unmatched : Set I).PairwiseDisjoint T.stem := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have he₁ := mem_segment_iff.mp hxi
    have he₂ := mem_segment_iff.mp hxj
    linarith [hsep hi hj hij, T.stemLength_le i, T.stemLength_le j,
      show dist (mark i) (T.site i) = T.stemLength i from rfl,
      show dist (mark j) (T.site j) = T.stemLength j from rfl,
      dist_triangle (mark i) x (mark j), dist_comm (mark j) x,
      dist_nonneg (x := x) (y := T.site i), dist_nonneg (x := x) (y := T.site j)]
  have hsum : μ A = ENNReal.ofReal (∑ i ∈ unmatched, T.stemLength i) := by
    have hnonneg : ∀ i ∈ unmatched, 0 ≤ T.stemLength i := fun _ _ => dist_nonneg
    rw [measure_biUnion_finset hp (fun _ _ => RealTree.measurableSet_segment _ _),
      ENNReal.ofReal_sum_of_nonneg hnonneg]
    exact Finset.sum_congr rfl fun i _ =>
      RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) _ _).1
  have he := congrArg ENNReal.toReal hA
  have hnonneg : 0 ≤ ∑ i ∈ unmatched, T.stemLength i := Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [ENNReal.toReal_add hKfin hAfin, hsum, ENNReal.toReal_ofReal hnonneg] at he
  exact he.symm

/-- The ball at an unmatched tip pays for its cap and the stem deficit.
If the stem ends early, two directions in the other hull supply the deficit. -/
theorem ball_length_ge_cap_add_deficit (h : TreeMetric X) {i : I}
    (hfar : ∀ j, j ≠ i → ρ < dist (mark i) (mark j)) :
    ENNReal.ofReal (ρ + (ρ - T.stemLength i)) ≤
      RealTree.lengthMeasure X (closedBall (mark i) ρ ∩ indexedTreeSpan mark) := by
  let μ := RealTree.lengthMeasure X
  let C := closedBall (mark i) ρ ∩ indexedTreeSpan mark
  have hstem : T.stem i ⊆ C := by
    intro x hx
    have he : dist (mark i) x + dist x (T.site i) = T.stemLength i := mem_segment_iff.mp hx
    have hb : dist x (mark i) ≤ ρ := by
      linarith [T.stemLength_le i, dist_nonneg (x := x) (y := T.site i), dist_comm (mark i) x]
    exact ⟨mem_closedBall.mpr hb, T.stem_subset h i hx⟩
  have hstemLen : μ (T.stem i) = ENNReal.ofReal (T.stemLength i) :=
    RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) _ _).1
  by_cases hs : ρ ≤ T.stemLength i
  · have he := le_antisymm (T.stemLength_le i) hs
    have hm := measure_mono (μ := μ) hstem
    rw [hstemLen, he] at hm
    simpa only [he, sub_self, add_zero] using hm
  have hh : T.stemLength i < ρ := lt_of_not_ge hs
  have hgateEq := T.site_eq_gate_of_short i hh
  let other (j : {j : I // j ≠ i}) := mark j.val
  let z := ρ - T.stemLength i
  have hz : 0 ≤ z := sub_nonneg.mpr (T.stemLength_le i)
  let U := closedBall (T.gate i) z ∩ otherTreeSpan mark i
  obtain ⟨j, l, hjl⟩ := (mem_indexedTreeSpan_iff other (T.gate i)).mp (T.gate_mem i)
  have hdist (j : {j : I // j ≠ i}) : z ≤ dist (T.gate i) (other j) := by
    have he := T.gate_dist i (other j) (indexedTreeSpan_mark_mem other j)
    have he' : dist (mark i) (T.gate i) = T.stemLength i := congrArg (dist (mark i)) hgateEq.symm
    have hf := hfar j.val j.property
    change ρ < dist (mark i) (other j) at hf
    dsimp only [z]
    linarith
  have hUlen : ENNReal.ofReal (2 * z) ≤ μ U :=
    lengthMeasure_ball_inter_ge_of_two_sides h (indexedTreeSpan_convex h other)
      (indexedTreeSpan_mark_mem other j) (indexedTreeSpan_mark_mem other l) (T.gate_mem i)
      hjl hz (hdist j) (hdist l)
  have hU : U ⊆ C := by
    rintro x ⟨hx, hxO⟩
    have he := T.gate_dist i x hxO
    have he' : dist (mark i) (T.gate i) = T.stemLength i := congrArg (dist (mark i)) hgateEq.symm
    have hd := mem_closedBall.mp hx
    dsimp only [z] at hd
    exact ⟨mem_closedBall.mpr (by linarith [dist_comm x (mark i), dist_comm x (T.gate i)]),
      otherTreeSpan_subset mark i hxO⟩
  have hnull : μ (T.stem i ∩ U) = 0 := by
    apply finiteSet_lengthMeasure_zero
    refine (Set.finite_singleton (T.gate i)).subset ?_
    rintro x ⟨hx, hxU⟩
    have hd := mem_segment_iff.mp hx
    have hgate := T.gate_dist i x hxU.2
    rw [hgateEq] at hd
    exact Set.mem_singleton_iff.mpr (dist_le_zero.mp (by linarith [dist_comm (T.gate i) x]))
  have hMeas : MeasurableSet U := isClosed_closedBall.measurableSet.inter
    (indexedTreeSpan_isCompact h other).isClosed.measurableSet
  have hUnion : μ (T.stem i ∪ U) = μ (T.stem i) + μ U := by
    simpa only [hnull, add_zero] using measure_union_add_inter (μ := μ) (T.stem i) hMeas
  calc
    ENNReal.ofReal (ρ + (ρ - T.stemLength i)) =
        ENNReal.ofReal (T.stemLength i) + ENNReal.ofReal (2 * z) := by
      rw [← ENNReal.ofReal_add (show 0 ≤ T.stemLength i from dist_nonneg)
        (show 0 ≤ 2 * z by positivity)]
      congr 1
      dsimp only [z]
      ring
    _ ≤ μ (T.stem i) + μ U := add_le_add (le_of_eq hstemLen.symm) hUlen
    _ = _ := hUnion.symm
    _ ≤ _ := measure_mono (union_subset hstem hU)

end Burning.CappedTerminalSites
