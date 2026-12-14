module

public import Burning.Geometry.UnmatchedStems
public import Burning.Geometry.SiteNetAvoidance

public section

namespace Burning.CappedTerminalSites

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype I] [DecidableEq I]
variable {mark : I → X} {ρ : ℝ} (T : CappedTerminalSites mark ρ)

/-- The mutually disjoint unmatched-tip balls and their isolated complement
jointly charge at least one cap and one deficit per unmatched tip. -/
theorem separated_tip_length_budget (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    (hall : ∀ i ∈ unmatched, ∀ j, j ≠ i → ρ < dist (mark i) (mark j))
    {Q : Set X} (hQ : Q ⊆ indexedTreeSpan mark)
    (hfar : ∀ i ∈ unmatched, ∀ x ∈ Q, ρ < dist (mark i) x) :
    (RealTree.lengthMeasure X Q).toReal + ∑ i ∈ unmatched, (ρ + (ρ - T.stemLength i)) ≤
      (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal := by
  let μ := RealTree.lengthMeasure X
  let U := indexedTreeSpan mark
  let B (i : I) := closedBall (mark i) ρ ∩ U
  let ballUnion := ⋃ i ∈ unmatched, B i
  have hlim : μ U ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top h mark
  have hBallMeas (i : I) : MeasurableSet (B i) := isClosed_closedBall.measurableSet.inter
    (indexedTreeSpan_isCompact h mark).isClosed.measurableSet
  have hBallDis : (unmatched : Set I).PairwiseDisjoint B := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hni := (mem_closedBall.mp hxi.1)
    have hnj := (mem_closedBall.mp hxj.1)
    linarith [hsep hi hj hij, dist_triangle (mark i) x (mark j), dist_comm x (mark i)]
  have hBallQDis : Disjoint Q ballUnion := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
    exact (not_le_of_gt (hfar i hi x hx)) (by rw [dist_comm]; exact mem_closedBall.mp hxi.1)
  have hunion : Q ∪ ballUnion ⊆ U := union_subset hQ (iUnion₂_subset fun _ _ _ hx => hx.2)
  have hQf : μ Q ≠ ⊤ := ne_top_of_le_ne_top hlim (measure_mono hQ)
  have hmain : μ Q + ∑ i ∈ unmatched, μ (B i) ≤ μ U := by
    rw [← measure_biUnion_finset hBallDis (fun i _ => hBallMeas i),
      ← measure_union hBallQDis (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hBallMeas i)]
    exact measure_mono hunion
  have hcoef (i : I) : 0 ≤ ρ + (ρ - T.stemLength i) := by
    have hl := T.stemLength_le i
    have hn : 0 ≤ T.stemLength i := dist_nonneg
    linarith
  have hbound : μ Q + ENNReal.ofReal (∑ i ∈ unmatched, (ρ + (ρ - T.stemLength i))) ≤ μ U := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hcoef i]
    exact (add_le_add_right (Finset.sum_le_sum fun i hi =>
      T.ball_length_ge_cap_add_deficit h (hall i hi)) _).trans hmain
  have := ENNReal.toReal_mono hlim hbound
  rw [ENNReal.toReal_add hQf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hcoef i)] at this
  exact this

/-- The exposed part of the pruned tree has a small length budget and the
unmatched sites stay far enough from the isolated regions for a net argument. -/
theorem trimmed_exposed_site_budget (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    (hall : ∀ i ∈ unmatched, ∀ j, j ≠ i → ρ < dist (mark i) (mark j))
    {Q : Set X} (hQ : Q ⊆ indexedTreeSpan mark) (hQmeas : MeasurableSet Q)
    {a E : ℝ} (ha : 0 < a)
    (hfar : ∀ i ∈ unmatched, ∀ x ∈ Q, ρ + a < dist (mark i) x)
    (hbudget : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (RealTree.lengthMeasure X Q).toReal - (unmatched.card : ℝ) * ρ ≤ E) :
    Q ⊆ T.trimmedHull unmatched ∧
      (∀ i ∈ unmatched, ∀ x ∈ Q, a < dist (T.site i) x) ∧
      (∑ i ∈ unmatched, (ρ - T.stemLength i)) ≤ E ∧
      (RealTree.lengthMeasure X (T.trimmedHull unmatched \ Q)).toReal ≤ 2 * E := by
  let μ := RealTree.lengthMeasure X
  let U := indexedTreeSpan mark
  let K := T.trimmedHull unmatched
  have hfar' (i : I) (hi : i ∈ unmatched) (x : X) (hx : x ∈ Q) : ρ < dist (mark i) x := by
    linarith [hfar i hi x hx]
  have hQu : Q ⊆ K := by
    intro x hx
    have hm : x ∈ indexedTreeSpan mark := hQ hx
    rw [trimmedHull_union_stems h unmatched hsep] at hm
    rcases hm with hm | hm
    · exact hm
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hm
      have hd : dist (mark i) x + dist x (T.site i) = T.stemLength i := mem_segment_iff.mp hxi
      linarith [hfar' i hi x hx, T.stemLength_le i, dist_nonneg (x := x) (y := T.site i)]
  have hK : K ⊆ U := by
    intro x hx
    change x ∈ indexedTreeSpan mark
    rw [trimmedHull_union_stems h unmatched hsep]
    exact Or.inl hx
  have hKf : μ K ≠ ⊤ := ne_top_of_le_ne_top (indexedTreeSpan_lengthMeasure_ne_top h mark) (measure_mono hK)
  have hQd (i : I) (hi : i ∈ unmatched) (x : X) (hx : x ∈ Q) : a < dist (T.site i) x := by
    have ht := dist_triangle (mark i) (T.site i) x
    change dist (mark i) x ≤ T.stemLength i + dist (T.site i) x at ht
    linarith [hfar i hi x hx, T.stemLength_le i]
  have hb := T.separated_tip_length_budget h unmatched hsep hall hQ hfar'
  have hlen := trimmedHull_length_add_stems h unmatched hsep (T := T)
  have hsum : ∑ i ∈ unmatched, (ρ - T.stemLength i) =
      (unmatched.card : ℝ) * ρ - ∑ i ∈ unmatched, T.stemLength i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdelta : ∑ i ∈ unmatched, (ρ - T.stemLength i) ≤ E := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb
    linarith
  refine ⟨hQu, hQd, hdelta, ?_⟩
  rw [measureReal_diff_eq_sub_of_subset hQu hQmeas hKf]
  change (μ K).toReal + ∑ i ∈ unmatched, T.stemLength i = (μ U).toReal at hlen
  linarith

/-- The exposed region provides a covering net for unmatched sites. In the
absence of compact triples, each net ball can account for at most two sites. -/
theorem unmatched_card_le_of_isolated_regions (sites : CappedTerminalSites mark ρ) (h : TreeMetric X) (unmatched : Finset I)
    (hsep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    (hall : ∀ i ∈ unmatched, ∀ j, j ≠ i → ρ < dist (mark i) (mark j))
    {Q : Set X} (hQ : Q ⊆ indexedTreeSpan mark) (hQmeas : MeasurableSet Q)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    (hfar : ∀ i ∈ unmatched, ∀ x ∈ Q, ρ + a < dist (mark i) x)
    (hbudget : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (RealTree.lengthMeasure X Q).toReal - (unmatched.card : ℝ) * ρ ≤ E)
    (hfree : ∀ g : Finset I, g ⊆ unmatched → g.card = 3 →
      ¬ (↑g : Set I).Pairwise fun i j => dist (mark i) (mark j) ≤ 2 * ρ + 2 * a) :
    (unmatched.card : ℝ) ≤ 2 + 8 * E / a := by
  obtain ⟨hQu, hQd, _, hlen⟩ := sites.trimmed_exposed_site_budget h unmatched hsep hall hQ hQmeas
    ha hfar hbudget
  let K := sites.trimmedHull unmatched
  let μ := RealTree.lengthMeasure X
  have hf : μ (K \ Q) ≠ ⊤ := ne_top_of_le_ne_top
    (indexedTreeSpan_lengthMeasure_ne_top h (sites.trimmedMark unmatched)) (measure_mono Set.sdiff_subset)
  have hf' : μ (K \ Q) ≤ ENNReal.ofReal (2 * E) := by
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hlen
  have hsite (i : I) (hi : i ∈ unmatched) : sites.site i ∈ K := by
    change sites.site i ∈ indexedTreeSpan (sites.trimmedMark unmatched)
    simpa only [trimmedMark, ite_eq_left hi] using indexedTreeSpan_mark_mem (sites.trimmedMark unmatched) i
  have hcount := residual_sites_card_le_of_no_compact_triple h hQu
    (indexedTreeSpan_convex h (sites.trimmedMark unmatched)) unmatched sites.site mark hsite ha
    (by positivity : 0 ≤ 2 * E) hQd hf' (fun i _ => sites.stemLength_le i) hfree
  convert hcount using 1
  ring

end Burning.CappedTerminalSites
