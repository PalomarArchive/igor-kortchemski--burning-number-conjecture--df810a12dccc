module

public import Burning.ManyCoverTools
public import Burning.SeparatedCase

public section

namespace Burning.CappedTerminalSites

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] [Nonempty I]
variable {tip : I → X} {R : ℝ} (d : CappedTerminalSites tip R)

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- From a point on the marked hull outside a terminal stem, the entire stem
lies in the path to its terminal tip. -/
theorem stem_subset_path_of_hull_notMem_stem (h : TreeMetric X) {U : Set X}
    (hF : indexedTreeSpan tip ⊆ U)
    (hsep : ∀ i j, i ≠ j → 2*R < dist (tip i) (tip j))
    {x : X} (hx : x ∈ indexedTreeSpan tip) (i : I) (hxi : x ∉ d.stem i) :
    d.stem i ⊆ segment x (tip i) := by
  have hsite : d.site i ∈ segment x (tip i) := by
    rw [d.span_eq_connector_union_stems h hsep] at hx
    rcases hx with hx | hx
    · have he := d.connector_gate h hsep i x hx
      rw [segment_comm]
      exact mem_segment_iff.mpr he.symm
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have hji : j ≠ i := fun e => hxi (e ▸ hj)
      have hxP := d.stem_subset_privateTree h hF j hj
      have hyP := d.stem_subset_privateTree h hF i (RealTree.left_mem_segment _ _)
      have hsP := d.stem_subset_privateTree h hF i (RealTree.right_mem_segment _ _)
      have hdist := d.dist_between_privateTrees h hsep hji hxP hyP
      have hs := d.dist_between_privateTrees h hsep hji hxP hsP
      rw [dist_self, add_zero] at hs
      exact mem_segment_iff.mpr (by linarith)
  intro z hz
  change z ∈ segment (tip i) (d.site i) at hz
  exact segment_subset_of_endpoints_in_segment h (RealTree.right_mem_segment _ _) hsite hz

omit [Nonempty X] in
/-- A point of a private tree is within the off-stem length of its attachment. -/
theorem dist_markedProjection_le_arm_charge (h : TreeMetric X) {U : Set X}
    (hF : indexedTreeSpan tip ⊆ U)
    (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (i : I) {z : X} (hz : z ∈ d.privateTree h U i) {b : ℝ} (hb : 0 ≤ b)
    (hOff : RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal b) :
    dist z (markedTreeProjection h tip z) ≤ b := by
  let P := d.stem i
  have hPc : IsCompact P := compact_metricSegment h (tip i) (d.site i)
  have hPn : P.Nonempty := ⟨tip i, RealTree.left_mem_segment _ _⟩
  have hPv : ∀ a ∈ P, ∀ c ∈ P, segment a c ⊆ P :=
    fun _ ha _ hc => segment_subset_of_endpoints_in_segment h ha hc
  let π := treeProjection h hPc hPn hPv
  have hπ : π z = markedTreeProjection h tip z :=
    (exists_unique_gate h hPc hPn hPv z).unique
      ⟨treeProjection_mem h hPc hPn hPv z,
        fun _ hq => dist_eq_dist_treeProjection_add_dist h hPc hPn hPv hq⟩
      ⟨hz.2.1, fun q hq => markedTreeProjection_dist h tip z (d.stem_subset h i hq)⟩
  rw [← hπ]
  exact projection_distance_le_off_length h (d.stem_subset_privateTree h hF i)
    (d.privateTree_convex h hU i) hPc hPn hPv hz hb hOff

omit [Nonempty X] in
/-- If the projections of the residual stay forward of the large-ball centre,
then every finite span in the residual has the required two-charge bound. -/
theorem arm_residual_lengthLE_of_forward_projection (h : TreeMetric X) {U : Set X}
    (hF : indexedTreeSpan tip ⊆ U) (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    {x : X} (hx : x ∈ indexedTreeSpan tip) (i : I) {r b : ℝ} (hb : 0 ≤ b)
    (hOff : RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal b)
    (hforward : ∀ z ∈ d.privateTree h U i, r < dist x z →
      markedTreeProjection h tip z ∈ segment x (tip i)) :
    LengthLE {z ∈ d.privateTree h U i | r < dist x z} (dist x (tip i) - r + 2*b) := by
  intro n a ha
  let π := markedTreeProjection h tip
  let L := dist x (tip i) - r + b
  have hNear (j : Fin (n+1)) : dist (π (a j)) (tip i) ≤ L := by
    have hπ := hforward (a j) (ha j).1 (ha j).2
    have hsplit := mem_segment_iff.mp hπ
    have hgate := markedTreeProjection_dist h tip (a j) hx
    have hoff := d.dist_markedProjection_le_arm_charge h hF hU i (ha j).1 hb hOff
    change dist (a j) (π (a j)) ≤ b at hoff
    change dist x (π (a j)) + dist (π (a j)) (tip i) = dist x (tip i) at hsplit
    change dist (a j) x = dist (a j) (π (a j)) + dist (π (a j)) x at hgate
    dsimp only [L]
    linarith [dist_comm (a j) x, dist_comm (π (a j)) x, (ha j).2]
  have hL : 0 ≤ L := dist_nonneg.trans (hNear 0)
  let t := min L (dist (tip i) (d.site i))
  obtain ⟨q, hq, hqD, hqS⟩ := exists_point_on_segment_at_dist h
    (a := tip i) (b := d.site i) (t := t) (le_min hL dist_nonneg) (min_le_right _ _)
  have hNearPath (j : Fin (n+1)) : π (a j) ∈ segment q (tip i) := by
    have hp : π (a j) ∈ segment (tip i) (d.site i) := (ha j).1.2.1
    have htotal := mem_segment_iff.mp hp
    have hπ : dist (tip i) (π (a j)) ≤ t := le_min (by rw [dist_comm]; exact hNear j)
      (by linarith [dist_nonneg (x := π (a j)) (y := d.site i)])
    have he : dist (d.site i) q ≤ dist (d.site i) (π (a j)) := by
      linarith [dist_comm (d.site i) q, dist_comm (d.site i) (π (a j))]
    have hq' : q ∈ segment (d.site i) (tip i) := by rwa [segment_comm]
    have hp' : π (a j) ∈ segment (d.site i) (tip i) := by rwa [segment_comm]
    exact mem_segment_of_dist_le h.1 hq' hp' he
  have hsub : span a ⊆ segment q (tip i) ∪ (d.privateTree h U i \ d.stem i) := by
    intro z hz
    obtain ⟨j, l, hjl⟩ := mem_iUnion₂.mp hz
    have hzP := d.privateTree_convex h hU i _ (ha j).1 _ (ha l).1 hjl
    by_cases hzS : z ∈ d.stem i
    · have hπ := treeProjection_segment_mem h (indexedTreeSpan_isCompact h tip)
        (indexedTreeSpan_nonempty tip) (indexedTreeSpan_convex h tip) hjl
      change π z ∈ segment (π (a j)) (π (a l)) at hπ
      have hv : π z ∈ segment q (tip i) :=
        segment_subset_of_endpoints_in_segment h (hNearPath j) (hNearPath l) hπ
      have hfix : π z = z := markedTreeProjection_eq_of_mem h tip (d.stem_subset h i hzS)
      exact Or.inl (hfix ▸ hv)
    · exact Or.inr ⟨hzP, hzS⟩
  have hmeasure : RealTree.lengthMeasure X (span a) ≤ ENNReal.ofReal (L+b) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h q (tip i)).1,
      dist_comm q (tip i), hqD, ENNReal.ofReal_add hL hb]
    exact add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hOff
  rw [length_span h] at hmeasure
  exact ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hL hb)).mp hmeasure).trans (by dsimp only [L]; linarith)

/-- The charge criterion for any three selected tips of a global terminal
system, with the actual private trees and any position of the large centre. -/
theorem exists_retained_triple_cover (h : TreeMetric X) {U : Set X}
    (hF : indexedTreeSpan tip ⊆ U) (hU : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hsep : ∀ i j, i ≠ j → 2*R < dist (tip i) (tip j))
    (select : Fin 3 ↪ I) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hO : ∀ i, RealTree.lengthMeasure X (d.privateTree h U i \ d.stem i) ≤ ENNReal.ofReal (b i))
    (hHeight : ∀ i z, z ∈ d.privateTree h U i → dist (d.site i) z ≤ d.stemLength i)
    {s W : ℝ} (hs : 0 ≤ s) (hW : 0 ≤ W)
    (hSize : ∀ i, W + b (select i) ≤ R-s ∧ 2*b (select i) ≤ R-s)
    (w : Fin 3 → Option ℝ) (hw : ∀ i a, w i = some a → 0 ≤ a ∧ a ≤ W)
    (hCriterion : ∀ i j, i ≠ j → dist (tip (select i)) (tip (select j)) + b (select i) + b (select j) ≤
      2*R + TripleRadii.armCharge s (b (select i)) (w i) + TripleRadii.armCharge s (b (select j)) (w j)) :
    ∃ c : X, (∀ i, w i = none → d.privateTree h U (select i) ⊆ closedBall c (R-s)) ∧
      ∀ i a, w i = some a → LengthLE {z ∈ d.privateTree h U (select i) | R-s < dist c z} a := by
  let tip' (j : Fin 3) := tip (select j)
  let r (j : Fin 3) := TripleRadii.armRadius R s (b (select j)) (w j)
  have hr (j : Fin 3) : 0 ≤ r j := by
    dsimp only [r]
    cases he : w j with
    | none =>
      rw [TripleRadii.armRadius_none]
      linarith [(hSize j).2, hb (select j)]
    | some a =>
      rw [TripleRadii.armRadius_some]
      linarith [(hSize j).2, (hw j a he).1]
  have hPair (i j : Fin 3) : dist (tip' i) (tip' j) ≤ r i + r j := by
    by_cases he : i = j
    · subst j; simpa only [dist_self] using add_nonneg (hr i) (hr i)
    · have h := TripleRadii.dist_sub_stems_le_armRadius_add (hCriterion i j he)
      change dist (tip' i) (tip' j) + b (select i) + b (select j) - b (select i) - b (select j) ≤
        r i + r j at h
      linarith
  obtain ⟨x, hx⟩ := finite_closedBall_helly h tip' r hr hPair
  let c := treeProjection h (indexedTreeSpan_isCompact h tip') (indexedTreeSpan_nonempty tip')
    (indexedTreeSpan_convex h tip') x
  have hc : c ∈ indexedTreeSpan tip :=
    (indexedTreeSpan_mono (p := tip') (q := tip) (by rintro _ ⟨j, rfl⟩; exact ⟨select j, rfl⟩))
      (treeProjection_mem h (indexedTreeSpan_isCompact h tip') (indexedTreeSpan_nonempty tip')
        (indexedTreeSpan_convex h tip') x)
  have hreach (j : Fin 3) : dist c (tip' j) ≤ r j := by
    have he := dist_eq_dist_treeProjection_add_dist h (indexedTreeSpan_isCompact h tip')
      (indexedTreeSpan_nonempty tip') (indexedTreeSpan_convex h tip') (z := x)
      (indexedTreeSpan_mark_mem tip' j)
    have hd := mem_closedBall.mp (hx j)
    change dist x (tip' j) = dist x c + dist c (tip' j) at he
    linarith [dist_nonneg (x := x) (y := c)]
  have hreachW (j : Fin 3) : dist c (tip' j) ≤ R+W := by
    refine (hreach j).trans ?_
    dsimp only [r]
    cases he : w j with
    | none => rw [TripleRadii.armRadius_none]; linarith
    | some a => rw [TripleRadii.armRadius_some]; linarith [(hw j a he).2, hb (select j)]
  have hforward (i : Fin 3) (z : X) (hz : z ∈ d.privateTree h U (select i))
      (hbig : R-s < dist c z) : markedTreeProjection h tip z ∈ segment c (tip' i) := by
    let π := markedTreeProjection h tip z
    by_cases hin : c ∈ d.stem (select i)
    · obtain ⟨j, hj⟩ := exists_ne i
      have hsep' := hsep (select i) (select j) (fun he => hj (select.injective he).symm)
      have hcap := d.stemLength_le (select i)
      have hpath := mem_segment_iff.mp hin
      change dist (tip' i) c + dist c (d.site (select i)) = d.stemLength (select i) at hpath
      have hdist : dist c (d.site (select i)) < W := by
        change 2*R < dist (tip' i) (tip' j) at hsep'
        linarith [dist_triangle (tip' i) c (tip' j), hreachW j]
      have hp : π ∈ segment (tip' i) (d.site (select i)) := hz.2.1
      rw [segment_eq_union_of_mem h.1 hin] at hp
      rcases hp with hp | hp
      · rwa [segment_comm]
      · have hb' := d.dist_markedProjection_le_arm_charge h hF hU (select i) hz (hb _) (hO _)
        have hg := markedTreeProjection_dist h tip z hc
        have hs := mem_segment_iff.mp hp
        have hsz := (hSize i).1
        change dist z π ≤ _ at hb'
        change dist z c = dist z π + dist π c at hg
        have hπsite : 0 ≤ dist π (d.site (select i)) := dist_nonneg
        have hcd : dist c z ≤ R-s := by linarith [dist_comm c z, dist_comm π c]
        exact (hbig.not_ge hcd).elim
    · exact d.stem_subset_path_of_hull_notMem_stem h hF hsep hc (select i) hin hz.2.1
  refine ⟨c, ?_, ?_⟩
  · intro i hi z hz
    apply mem_closedBall.mpr
    rw [dist_comm z c]
    by_contra! hbig
    have hp := mem_segment_iff.mp (hforward i z hz hbig)
    have hm := mem_segment_iff.mp hz.2.1
    change dist (tip' i) (markedTreeProjection h tip z) +
      dist (markedTreeProjection h tip z) (d.site (select i)) = d.stemLength (select i) at hm
    have hg := markedTreeProjection_dist h tip z hc
    have hs := markedTreeProjection_dist h tip z (d.site_mem h (select i))
    have hr' := hreach i
    dsimp only [r] at hr'
    rw [hi, TripleRadii.armRadius_none] at hr'
    have hh := hHeight (select i) z hz
    linarith [dist_comm (tip' i) (markedTreeProjection h tip z), dist_comm c z,
      dist_comm (markedTreeProjection h tip z) c, dist_comm (d.site (select i)) z]
  · intro i a hi n v hv
    have hh := d.arm_residual_lengthLE_of_forward_projection h hF hU hc (select i) (hb _)
      (hO _) (hforward i) n v hv
    have hr' := hreach i
    dsimp only [r] at hr'
    rw [hi, TripleRadii.armRadius_some] at hr'
    exact hh.trans (by linarith)

end Burning.CappedTerminalSites
