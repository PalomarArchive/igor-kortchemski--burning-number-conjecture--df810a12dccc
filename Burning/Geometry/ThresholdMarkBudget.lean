/-
The global comparison of the two extremal mark families in §7.2.

This module removes the geometric hypotheses left in `ThresholdMarkExchange`:
a singleton private-tree exchange cannot decrease the hull, and the new marks
are charged either to multiply occupied private trees or to an actual finite
hull in the central connector with its grafts.
-/
module

public import Burning.Geometry.ThresholdMarkExchange
public import Burning.Geometry.Tour
public import Burning.SeparationThresholds

@[expose] public section

namespace Burning.ThresholdMarkBudget

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal Classical

universe u v w

variable {X : Type u} {ι : Type v} {κ : Type w} [MetricSpace X]

open ThresholdMarkExchange

/-- Distances from a private tree to an ambient point outside it have a
common residual after the initial distance to the terminal site. -/
theorem CappedTerminalSites.exists_dist_privateTree_residual
    [CompactSpace X] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {oldMark : ι → X} {oldCap : ℝ} (d : CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * oldCap < dist (oldMark i) (oldMark j))
    {i : ι} {x : X} (hx : x ∈ d.privateTree tree ambient i)
    {q : X} (hq : q ∈ ambient) (hnot : q ∉ d.privateTree tree ambient i) :
    ∃ c : ℝ, dist x q = dist x (d.site i) + c ∧
      (∀ y ∈ d.privateTree tree ambient i, dist y q = dist y (d.site i) + c) ∧
      dist (d.site i) q ≤ c := by
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees (ambient := ambient) tree hsep] at hq
  rcases hq with hq | hq
  · refine ⟨dist (d.site i) q, d.dist_privateTree_to_connectorWithGrafts tree hsep hx hq, ?_⟩
    exact ⟨fun y hy => d.dist_privateTree_to_connectorWithGrafts tree hsep hy hq, le_rfl⟩
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hq
    have hli : i ≠ l := by
      intro he
      subst l
      exact hnot hl
    refine ⟨dist (d.site i) (d.site l) + dist (d.site l) q,
      by simpa only [add_assoc] using d.dist_between_privateTrees tree hsep hli hx hl, ?_⟩
    exact ⟨fun y hy => by simpa only [add_assoc] using
      d.dist_between_privateTrees tree hsep hli hy hl, dist_triangle _ _ _⟩

/-- In particular, the distance to an outside point is bounded below by
the broken path through the terminal site. -/
theorem CappedTerminalSites.dist_privateTree_of_not_mem_ge
    [CompactSpace X] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {oldMark : ι → X} {oldCap : ℝ} (d : CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * oldCap < dist (oldMark i) (oldMark j))
    {i : ι} {x : X} (hx : x ∈ d.privateTree tree ambient i)
    {q : X} (hq : q ∈ ambient) (hnot : q ∉ d.privateTree tree ambient i) :
    dist x (d.site i) + dist (d.site i) q ≤ dist x q := by
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees (ambient := ambient) tree hsep] at hq
  rcases hq with hq | hq
  · rw [d.dist_privateTree_to_connectorWithGrafts tree hsep hx hq]
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hq
    have hli : i ≠ l := by
      intro he
      subst l
      exact hnot hl
    rw [d.dist_between_privateTrees tree hsep hli hx hl]
    linarith [dist_triangle (d.site i) (d.site l) q]

/-- The other-mark hull meets a private tree containing none of its marks
only at the terminal site. -/
theorem CappedTerminalSites.mem_otherTreeSpan_privateTree_eq_site
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {oldMark : ι → X} {oldCap : ℝ} (d : CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X}
    (hsep : ∀ i j, i ≠ j → 2 * oldCap < dist (oldMark i) (oldMark j))
    (hmark : ∀ k, mark k ∈ ambient) {i : ι} {j : κ}
    (_hj : mark j ∈ d.privateTree tree ambient i)
    (hsingle : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i)
    {q : X} (hqother : q ∈ otherTreeSpan mark j)
    (hqprivate : q ∈ d.privateTree tree ambient i) : q = d.site i := by
  obtain ⟨a, b, hq⟩ := (mem_indexedTreeSpan_iff _ _).mp hqother
  have ha : a.val ≠ j := a.property
  have hb : b.val ≠ j := b.property
  obtain ⟨ca, hqa, _, hca⟩ := CappedTerminalSites.exists_dist_privateTree_residual d tree hsep
    hqprivate (hmark a.val) (hsingle a.val ha)
  obtain ⟨cb, hqb, _, hcb⟩ := CappedTerminalSites.exists_dist_privateTree_residual d tree hsep
    hqprivate (hmark b.val) (hsingle b.val hb)
  have hdist : dist q (d.site i) = 0 := by
    have hsegment := mem_segment_iff.mp hq
    have htri := dist_triangle (mark a.val) (d.site i) (mark b.val)
    rw [dist_comm (mark a.val) q] at hsegment
    rw [dist_comm (mark a.val) (d.site i)] at htri
    linarith [dist_nonneg (x := q) (y := d.site i)]
  exact dist_eq_zero.mp hdist

private theorem indexedTreeSpan_update_eq [CompactSpace X] [Fintype κ] [DecidableEq κ] (tree : TreeMetric X) (mark : κ → X)
    (i : κ) {x p : X}
    (hp : p ∈ otherTreeSpan mark i)
    (hgate : ∀ q ∈ otherTreeSpan mark i, dist x q = dist x p + dist p q) :
    indexedTreeSpan (Function.update mark i x) = otherTreeSpan mark i ∪ segment p x := by
  let upd := Function.update mark i x
  let left := otherTreeSpan mark i
  let others (j : {j : κ // j ≠ i}) := mark j.val
  have hsub : left ⊆ indexedTreeSpan upd := by
    apply indexedTreeSpan_mono (p := others)
    rintro _ ⟨j, rfl⟩
    exact ⟨j.val, Function.update_of_ne j.property _ _⟩
  have hp' : p ∈ indexedTreeSpan upd := hsub hp
  have hx' : x ∈ indexedTreeSpan upd := by
    simpa only [upd, Function.update_self] using indexedTreeSpan_mark_mem upd i
  have hcross (j : κ) (hj : j ≠ i) : segment x (mark j) ⊆ left ∪ segment p x := by
    have hmem : mark j ∈ left := otherTreeSpan_mem_mark mark hj
    rw [segment_eq_union_of_mem tree.1 (mem_segment_iff.mpr (hgate _ hmem).symm)]
    rw [RealTree.segment_comm x p]
    exact union_subset subset_union_right
      ((indexedTreeSpan_convex tree others p hp (mark j) hmem).trans subset_union_left)
  change indexedTreeSpan upd = left ∪ _
  refine Subset.antisymm (fun y hy => ?_) (union_subset hsub (indexedTreeSpan_convex tree upd p hp' x hx'))
  obtain ⟨j, k, hy⟩ := (mem_indexedTreeSpan_iff _ _).mp hy
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp only [upd, Function.update_self, segment_self_eq_singleton, mem_singleton_iff] at hy
      rw [hy]
      exact Or.inr (RealTree.right_mem_segment _ _)
    · simp only [upd, Function.update_self, Function.update_of_ne hk] at hy
      exact hcross _ hk hy
  · by_cases hk : k = i
    · subst k
      simp only [upd, Function.update_self, Function.update_of_ne hj] at hy
      rw [RealTree.segment_comm] at hy
      exact hcross _ hj hy
    · simp only [upd, Function.update_of_ne hj, Function.update_of_ne hk] at hy
      exact Or.inl ((mem_indexedTreeSpan_iff _ _).mpr ⟨⟨j, hj⟩, ⟨k, hk⟩, hy⟩)

theorem indexedTreeSpan_update_length [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Fintype κ] [DecidableEq κ] (tree : TreeMetric X) (mark : κ → X)
    (i : κ) {x p : X} (hp : p ∈ otherTreeSpan mark i)
    (hgate : ∀ q ∈ otherTreeSpan mark i, dist x q = dist x p + dist p q) :
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update mark i x))).toReal =
      (RealTree.lengthMeasure X (otherTreeSpan mark i)).toReal + dist p x := by
  let left := otherTreeSpan mark i
  let μ := RealTree.lengthMeasure X
  have hinter : left ∩ segment p x = {p} := by
    apply Subset.antisymm
    · rintro y ⟨hy, hseg⟩
      have h := mem_segment_iff.mp hseg
      have he := hgate y hy
      exact mem_singleton_iff.mpr (dist_le_zero.mp (by
        linarith [dist_comm y x, dist_comm p x, dist_comm y p]))
    · rintro _ rfl
      exact ⟨hp, RealTree.left_mem_segment _ _⟩
  have h := measure_union_add_inter (μ := μ) left (RealTree.measurableSet_segment p x)
  rw [hinter, skeletal_length_singleton tree, add_zero,
    RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree p x).1)] at h
  have hpF : μ left ≠ ⊤ :=
    indexedTreeSpan_lengthMeasure_ne_top tree (fun j : {j : κ // j ≠ i} => mark j.val)
  rw [indexedTreeSpan_update_eq tree mark i hp hgate, h, ENNReal.toReal_add hpF ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal dist_nonneg]


namespace CappedTerminalSites

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype κ] [DecidableEq κ] [Nontrivial κ]
variable {oldMark : ι → X} {oldCap : ℝ}
variable (d : CappedTerminalSites oldMark oldCap)

/-- Replacing the only new mark in an old private tree by the old mark cannot
decrease the finite spanning-hull length. -/
theorem hullLength_le_update_oldMark
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X}
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hsepOld : Separated (2 * oldCap) oldMark) (hmark : ∀ k, mark k ∈ ambient)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    {j : κ} {i : ι} (hj : mark j ∈ d.privateTree tree ambient i)
    (hheight : dist (mark j) (d.site i) ≤ d.stemLength i)
    (hsingle : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i) :
    hullLength mark ≤ hullLength (Function.update mark j (oldMark i)) := by
  classical
  let others := fun k : {k : κ // k ≠ j} => mark k.val
  obtain ⟨k, hk⟩ := exists_ne j
  obtain ⟨p, ⟨hp, hgate⟩, _⟩ := exists_unique_gate tree
    (indexedTreeSpan_isCompact tree others) ⟨mark k, otherTreeSpan_mem_mark mark hk⟩
    (indexedTreeSpan_convex tree others) (mark j)
  have hmemAmbient {q : X} (hq : q ∈ otherTreeSpan mark j) : q ∈ ambient := by
    obtain ⟨a, b, hab⟩ := (mem_indexedTreeSpan_iff _ _).mp hq
    exact hconv (mark a.val) (hmark a.val) (mark b.val) (hmark b.val) hab
  have hold : oldMark i ∈ d.privateTree tree ambient i :=
    d.stem_subset_privateTree tree hF i (RealTree.left_mem_segment _ _)
  have hdiff (q : X) (hq : q ∈ otherTreeSpan mark j) :
      ∃ c : ℝ, dist (mark j) q = dist (mark j) (d.site i) + c ∧
        dist (oldMark i) q = dist (oldMark i) (d.site i) + c := by
    by_cases hqP : q ∈ d.privateTree tree ambient i
    · have heq := CappedTerminalSites.mem_otherTreeSpan_privateTree_eq_site d tree hsepOld hmark hj
        hsingle hq hqP
      subst q
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨c, hc, hall, _⟩ := CappedTerminalSites.exists_dist_privateTree_residual d tree hsepOld hj (hmemAmbient hq) hqP
      exact ⟨c, hc, hall _ hold⟩
  have hgateOld (q : X) (hq : q ∈ otherTreeSpan mark j) :
      dist (oldMark i) q = dist (oldMark i) p + dist p q := by
    obtain ⟨c, hc, ho⟩ := hdiff q hq
    obtain ⟨e, he, hep⟩ := hdiff p hp
    have hg := hgate q hq
    linarith
  have hdepth : dist p (mark j) ≤ dist p (oldMark i) := by
    obtain ⟨c, hc, ho⟩ := hdiff p hp
    change dist (mark j) (d.site i) ≤ dist (oldMark i) (d.site i) at hheight
    linarith [dist_comm (mark j) p, dist_comm (oldMark i) p]
  have hnew := indexedTreeSpan_update_length tree mark j (x := mark j) hp hgate
  have hupdate := indexedTreeSpan_update_length tree mark j (x := oldMark i) hp hgateOld
  simp only [Function.update_eq_self] at hnew
  change (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal ≤
    (RealTree.lengthMeasure X (indexedTreeSpan (Function.update mark j (oldMark i)))).toReal
  rw [hnew, hupdate]
  exact add_le_add_right hdepth _

end CappedTerminalSites

end Burning.ThresholdMarkBudget

namespace Burning.ThresholdMarkBudget

universe u w

open ThresholdMarkExchange
open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type u} {κ : Type w} [MetricSpace X]

private theorem indexedTreeSpan_eq_span_fin [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (mark : Fin (n + 1) → X) : indexedTreeSpan mark = span mark := by
  ext q
  rw [mem_indexedTreeSpan_iff]
  change (∃ i j, q ∈ RealTree.segment (mark i) (mark j)) ↔ q ∈ RealTree.span mark
  simp only [RealTree.span, mem_iUnion]

private theorem hullLength_eq_spanLength [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (tree : TreeMetric X) {n : ℕ} (mark : Fin (n + 1) → X) :
    hullLength mark = spanLength mark := by
  rw [hullLength, indexedTreeSpan_eq_span_fin, length_span tree]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)

/-- The actual finite spanning hull packs a separated family. -/
theorem card_mul_lt_hullLength [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Fintype κ] [Nonempty κ] (tree : TreeMetric X) (mark : κ → X)
    {inner : ℝ} (hinner : 0 < inner)
    (hsep : ∀ a b, a ≠ b → 2 * inner < dist (mark a) (mark b))
    {a b : κ} (hab : a ≠ b) :
    (Fintype.card κ : ℝ) * inner < hullLength mark := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n + 1 := ⟨Fintype.card κ - 1, by
    have := Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
    omega⟩
  let e := Fintype.equivFinOfCardEq hn
  let sample : Fin (n + 1) → X := fun i => mark (e.symm i)
  have hspan : indexedTreeSpan mark = span sample := by
    rw [← indexedTreeSpan_eq_span_fin sample]
    apply Subset.antisymm
    · apply indexedTreeSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, by simp only [sample, Equiv.symm_apply_apply]⟩
    · apply indexedTreeSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
  have htour := span_tour_prescribed_pair_gap_bound tree sample sample
    (fun i => RealTree.sample_mem_span sample i) (gap := 2 * inner) (by positivity)
    (fun i j hij => (hsep (e.symm i) (e.symm j) fun h => hij (e.symm.injective h)).le)
    (i := e a) (j := e b) (fun h => hab (e.injective h))
  have hcard : Fintype.card (Fin (n + 1)) = Fintype.card κ := by simp [hn]
  rw [hcard] at htour
  have hslen : spanLength sample = hullLength mark := by
    rw [← hullLength_eq_spanLength tree sample]
    simp only [hullLength]
    rw [indexedTreeSpan_eq_span_fin, ← hspan]
  rw [hslen] at htour
  have hd := hsep a b hab
  simp only [sample, Equiv.symm_apply_apply] at htour
  nlinarith

/-- A rooted tour gives the slightly weaker bound also valid for a
singleton family. -/
theorem card_sub_one_mul_le_hullLength [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Fintype κ] [Nonempty κ] (tree : TreeMetric X) (mark : κ → X) (first : κ)
    {inner : ℝ} (hinner : 0 < inner)
    (hsep : ∀ a b, a ≠ b → 2 * inner < dist (mark a) (mark b)) :
    ((Fintype.card κ : ℝ) - 1) * inner ≤ hullLength mark := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n + 1 := ⟨Fintype.card κ - 1, by
    have := Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
    omega⟩
  let e := Fintype.equivFinOfCardEq hn
  let sample : Fin (n + 1) → X := fun i => mark (e.symm i)
  have hspan : indexedTreeSpan mark = span sample := by
    rw [← indexedTreeSpan_eq_span_fin sample]
    apply Subset.antisymm
    · apply indexedTreeSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, by simp only [sample, Equiv.symm_apply_apply]⟩
    · apply indexedTreeSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
  obtain ⟨last, _, htour⟩ := span_tour_rooted_gap_bound tree sample sample
    (fun i => RealTree.sample_mem_span sample i) (RealTree.sample_mem_span sample (e first))
    (root := sample (e first)) (e first) (gap := 2 * inner) (by positivity)
    (fun i j hij => (hsep (e.symm i) (e.symm j) fun h => hij (e.symm.injective h)).le)
  have hcard : Fintype.card (Fin (n + 1)) = Fintype.card κ := by simp [hn]
  rw [hcard] at htour
  have hslen : spanLength sample = hullLength mark := by
    rw [← hullLength_eq_spanLength tree sample]
    simp only [hullLength]
    rw [indexedTreeSpan_eq_span_fin, ← hspan]
  rw [hslen] at htour
  have hd : 0 ≤ dist (mark first) (mark (e.symm last)) := dist_nonneg
  simp only [sample, Equiv.symm_apply_apply, dist_self, zero_add] at htour
  nlinarith


namespace CappedTerminalSites

universe v

variable {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable {oldMark : ι → X} {oldCap : ℝ}
variable (d : CappedTerminalSites oldMark oldCap)

/-- The hull of the occupants of a private tree is bounded by its
off-old-hull part plus the capped stem. -/
theorem hullLength_occupants_le_off_add_cap
    [Fintype κ] [DecidableEq κ] (tree : TreeMetric X) {ambient : Set X} {mark : κ → X}
    (_hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (i : ι) (occupants : Finset κ)
    (hocc : ∀ j, j ∈ occupants ↔ mark j ∈ d.privateTree tree ambient i) :
    hullLength (fun j : ↥occupants => mark j.val) ≤
      (RealTree.lengthMeasure X (d.privateTree tree ambient i \ indexedTreeSpan oldMark)).toReal +
        oldCap := by
  let μ := RealTree.lengthMeasure X
  let P := d.privateTree tree ambient i
  let off := P \ indexedTreeSpan oldMark
  have hsubP : indexedTreeSpan (fun j : ↥occupants => mark j.val) ⊆ P := by
    intro q hq
    obtain ⟨a, b, hab⟩ := (mem_indexedTreeSpan_iff _ _).mp hq
    exact d.privateTree_convex tree hconv i _ ((hocc a.val).mp a.property) _
      ((hocc b.val).mp b.property) hab
  have hc : indexedTreeSpan (fun j : ↥occupants => mark j.val) ⊆ off ∪ d.stem i := by
    intro q hq
    by_cases hqF : q ∈ indexedTreeSpan oldMark
    · exact Or.inr ((d.privateTree_inter_hull tree hF i).subset ⟨hsubP hq, hqF⟩)
    · exact Or.inl ⟨hsubP hq, hqF⟩
  have hofffin : μ off ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono ((sdiff_subset).trans fun _ h => h.1))
  have hstemfin : μ (d.stem i) ≠ ⊤ := by
    change μ (segment (oldMark i) (d.site i)) ≠ ⊤
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1)]
    exact ENNReal.ofReal_ne_top
  have hμ : μ (indexedTreeSpan (fun j : ↥occupants => mark j.val)) ≤ μ off + μ (d.stem i) :=
    (measure_mono hc).trans (measure_union_le _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hofffin, hstemfin⟩) hμ
  rw [ENNReal.toReal_add hofffin hstemfin] at hreal
  change hullLength (fun j : ↥occupants => mark j.val) ≤
    (μ off).toReal + (μ (segment (oldMark i) (d.site i))).toReal at hreal
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1),
    ENNReal.toReal_ofReal dist_nonneg] at hreal
  exact hreal.trans (add_le_add_right (d.stemLength_le i) _)

/-- A private tree with at least two separated occupants pays at least
`t R_* / 3` off the old marked hull. -/
theorem multi_occupancy_off_hull_cost
    [Fintype κ] [DecidableEq κ] (tree : TreeMetric X) {ambient : Set X} {mark : κ → X}
    {inner : ℝ} (hinner : 0 < inner) (hcap : 0 ≤ oldCap) (hscale : 5 * oldCap ≤ 6 * inner)
    (hsep : ∀ a b, a ≠ b → 2 * inner < dist (mark a) (mark b))
    (hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (i : ι) (occupants : Finset κ)
    (hocc : ∀ j, j ∈ occupants ↔ mark j ∈ d.privateTree tree ambient i)
    (ht : 2 ≤ occupants.card) :
    (occupants.card : ℝ) * oldCap / 3 ≤
      (RealTree.lengthMeasure X (d.privateTree tree ambient i \ indexedTreeSpan oldMark)).toReal := by
  let _ : Nonempty ↥occupants := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_coe]
    omega)
  let _ : Nontrivial ↥occupants := Fintype.one_lt_card_iff_nontrivial.mp (by
    simp only [Fintype.card_coe]
    omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ↥occupants
  have hpack := card_mul_lt_hullLength tree (fun j : ↥occupants => mark j.val) hinner
    (fun a b hab => hsep a.val b.val (fun h => hab (Subtype.ext h))) hab
  have hlen := CappedTerminalSites.hullLength_occupants_le_off_add_cap d tree hT hF hfinite hconv i occupants hocc
  apply multi_occupancy_cost_le_off_hull occupants.card ht hcap hscale
  simp only [Fintype.card_coe] at hpack ⊢
  linarith

end CappedTerminalSites


namespace CappedTerminalSites

universe v

/-- The central connector with all directly attached grafts has length at
most `2Δ`, by the two actual length decompositions and (6.1). -/
theorem connectorWithGrafts_length_le_two_delta
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {oldMark : ι → X} {oldCap : ℝ} (d : CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X} (hT : IsCompact ambient)
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * oldCap < dist (oldMark i) (oldMark j))
    {Δ : ℝ} (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤
      (Fintype.card ι : ℝ) * oldCap + Δ) :
    (RealTree.lengthMeasure X (d.connectorWithGrafts tree ambient)).toReal ≤ 2 * Δ := by
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ ambient).toReal - (μ F).toReal
  have hlen := d.terminal_sites_length_budget tree hF hfinite hsep hbudget
  have hambient := d.ambient_length_add_privateTrees tree hT hF hfinite hsep
  have hFlen := d.connector_length_add_stems tree hsep
  have hsum := d.sum_privateTree_off_length_le tree hT hF hfinite hsep
  have hBle : 0 ≤ B := by
    exact sub_nonneg.mpr (ENNReal.toReal_mono hfinite (measure_mono hF))
  change (μ (d.connectorWithGrafts tree ambient)).toReal ≤ 2 * Δ
  dsimp only at hlen hsum hFlen hambient
  change (∑ i, ((μ (d.privateTree tree ambient i)).toReal - d.stemLength i)) ≤ B at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hsum0 : 0 ≤ ∑ i, ((μ (d.privateTree tree ambient i)).toReal - d.stemLength i) := by
    apply Finset.sum_nonneg
    intro i _
    rw [← d.privateTree_off_length tree hF hfinite i]
    exact ENNReal.toReal_nonneg
  rw [Finset.sum_sub_distrib] at hsum0
  have hKb := hlen.2.2.2
  change (μ d.connector).toReal + 2 * B ≤ 2 * Δ at hKb
  have hC : (μ (d.connectorWithGrafts tree ambient)).toReal ≤ (μ d.connector).toReal + B := by
    dsimp only [B, F, μ] at hsum hsum0 ⊢
    linarith
  have hKb' : (μ d.connector).toReal + 2 * B ≤ 2 * Δ := by
    simpa only [B, F, μ] using hKb
  dsimp only [μ]
  linarith

end CappedTerminalSites


open scoped Classical

universe v

/-- The geometric part of the global comparison.  New marks are partitioned
into private and central marks; no terminal site is counted twice. -/
theorem new_private_central_budget
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    {oldMark : ι → X} {oldCap : ℝ} (d : CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X} {inner Δ : ℝ}
    (hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hsepOld : Separated (2 * oldCap) oldMark)
    (hsep : Separated (2 * inner) mark) (hmark : ∀ k, mark k ∈ ambient)
    (hinner : 0 < inner) (hcap : 0 < oldCap) (hscale : 5 * oldCap ≤ 6 * inner)
    (hheight : ∀ j i, mark j ∈ d.privateTree tree ambient i →
      dist (mark j) (d.site i) ≤ d.stemLength i)
    (hmax : ∀ j i, Separated (2 * inner) (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) ≤ hullLength mark)
    (htie : ∀ j i, Separated (2 * inner) (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) = hullLength mark →
      intersectionCard (Function.update mark j (oldMark i)) oldMark ≤ intersectionCard mark oldMark)
    (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤
      (Fintype.card ι : ℝ) * oldCap + Δ) :
    let newMarks := Finset.univ.filter fun j => mark j ∉ Set.range oldMark
    let privateNew := newMarks.filter fun j => ∃ i, mark j ∈ d.privateTree tree ambient i
    let central := newMarks.filter fun j => ¬ ∃ i, mark j ∈ d.privateTree tree ambient i
    let B := (RealTree.lengthMeasure X ambient).toReal -
      (RealTree.lengthMeasure X (indexedTreeSpan oldMark)).toReal
    (privateNew.card : ℝ) ≤ 3 * B / oldCap ∧
      (central.card : ℝ) ≤ 1 + 2 * Δ / inner ∧
      (newMarks.card : ℝ) ≤ 3 * B / oldCap + 1 + 2 * Δ / inner := by
  classical
  let occupants (i : ι) := Finset.univ.filter fun j => mark j ∈ d.privateTree tree ambient i
  let multi := Finset.univ.filter fun i => 2 ≤ (occupants i).card
  let newMarks := Finset.univ.filter fun j => mark j ∉ Set.range oldMark
  let privateNew := newMarks.filter fun j => ∃ i, mark j ∈ d.privateTree tree ambient i
  let central := newMarks.filter fun j => ¬ ∃ i, mark j ∈ d.privateTree tree ambient i
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ ambient).toReal - (μ F).toReal
  have hsingle (i : ι) (j : κ) (hj : mark j ∈ d.privateTree tree ambient i)
      (honly : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i) : mark j = oldMark i := by
    apply ThresholdMarkExchange.CappedTerminalSites.eq_oldMark_of_singleton d tree hF hsepOld hsep
      (by positivity) hmark hj (hheight j i hj) honly
    · exact CappedTerminalSites.hullLength_le_update_oldMark d tree hF hsepOld hmark hconv hj
        (hheight j i hj) honly
    · exact hmax j i
    · exact htie j i
  have hpSub : privateNew ⊆ multi.biUnion occupants := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjNew : mark j ∉ Set.range oldMark := (Finset.mem_filter.mp hj'.1).2
    obtain ⟨i, hi⟩ := hj'.2
    have hjo : j ∈ occupants i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hmulti : i ∈ multi := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      have hle : (occupants i).card ≤ 1 := by
        simp only [occupants] at hn ⊢
        omega
      have honly : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i := by
        intro k hkj hk
        have hko : k ∈ occupants i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        exact hkj (Finset.card_le_one.mp hle k hko j hjo)
      exact hjNew ⟨i, (hsingle i j hi honly).symm ▸ rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hmulti, hjo⟩
  have hpCard : privateNew.card ≤ ∑ i ∈ multi, (occupants i).card :=
    (Finset.card_le_card hpSub).trans Finset.card_biUnion_le
  have hoff (i : ι) : (μ (d.privateTree tree ambient i \ F)).toReal =
      (μ (d.privateTree tree ambient i)).toReal - d.stemLength i :=
    d.privateTree_off_length tree hF hfinite i
  have hoffSum : (∑ i, (μ (d.privateTree tree ambient i \ F)).toReal) ≤ B := by
    have hs := d.sum_privateTree_off_length_le tree hT hF hfinite hsepOld
    simpa only [hoff, B, F, μ] using hs
  have hmultiCost : (∑ i ∈ multi, (occupants i).card : ℝ) * oldCap / 3 ≤ B := by
    calc
      _ = ∑ i ∈ multi, ((occupants i).card : ℝ) * oldCap / 3 := by
        rw [Finset.sum_mul]
        rw [Finset.sum_div]
      _ ≤ ∑ i ∈ multi, (μ (d.privateTree tree ambient i \ F)).toReal := by
        apply Finset.sum_le_sum
        intro i hi
        have him : 2 ≤ (occupants i).card := (Finset.mem_filter.mp hi).2
        exact CappedTerminalSites.multi_occupancy_off_hull_cost d tree hinner hcap.le hscale hsep hT hF hfinite hconv i
          (occupants i) (fun j => by simp only [occupants, Finset.mem_filter, Finset.mem_univ, true_and]) him
      _ ≤ ∑ i, (μ (d.privateTree tree ambient i \ F)).toReal := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact ENNReal.toReal_nonneg
      _ ≤ B := hoffSum
  have hΔ : 0 ≤ Δ := by
    have hb := d.terminal_sites_length_budget tree hF hfinite hsepOld hbudget
    have hk := hb.2.2.2
    have hB0 : 0 ≤ B := sub_nonneg.mpr (ENNReal.toReal_mono hfinite (measure_mono hF))
    change (μ d.connector).toReal + 2 * B ≤ 2 * Δ at hk
    dsimp only [B, F, μ] at hk hB0
    have hK0 : 0 ≤ (μ d.connector).toReal := ENNReal.toReal_nonneg
    dsimp only [μ] at hK0
    linarith
  have hpReal : (privateNew.card : ℝ) ≤ 3 * B / oldCap := by
    have hp : (privateNew.card : ℝ) ≤ ∑ i ∈ multi, (occupants i).card := by exact_mod_cast hpCard
    have hmul := mul_le_mul_of_nonneg_right hp hcap.le
    rw [Nat.cast_sum] at hp hmul
    have hd0 : (∑ i ∈ multi, ((occupants i).card : ℝ)) * oldCap ≤ 3 * B := by linarith
    apply (le_div_iff₀ hcap).mpr
    exact hmul.trans hd0
  have hcentralHull : (central.card : ℝ) ≤ 1 + 2 * Δ / inner := by
    by_cases he : central.Nonempty
    · let _ : Nonempty ↥central := Finset.nonempty_coe_sort.mpr he
      let cm := fun j : ↥central => mark j.val
      have hcm (j : ↥central) : cm j ∈ d.connectorWithGrafts tree ambient := by
        have hj := Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1
        by_contra hn
        have hz := hmark j.val
        rw [d.ambient_eq_connectorWithGrafts_union_privateTrees (ambient := ambient) tree hsepOld] at hz
        rcases hz with hz | hz
        · exact hn hz
        · exact (Finset.mem_filter.mp j.property).2 (Set.mem_iUnion.mp hz)
      have hsub : indexedTreeSpan cm ⊆ d.connectorWithGrafts tree ambient := by
        intro q hq
        obtain ⟨a, b, hab⟩ := (mem_indexedTreeSpan_iff _ _).mp hq
        exact d.connectorWithGrafts_convex tree hconv _ (hcm a) _ (hcm b) hab
      have hlen : hullLength cm ≤ 2 * Δ := by
        have hfinC : μ (d.connectorWithGrafts tree ambient) ≠ ⊤ :=
          ne_top_of_le_ne_top hfinite (measure_mono fun _ h => h.1)
        exact (ENNReal.toReal_mono hfinC (measure_mono hsub)).trans
          (CappedTerminalSites.connectorWithGrafts_length_le_two_delta d tree hT hF hfinite hsepOld hbudget)
      let first : ↥central := Classical.choice (inferInstance : Nonempty ↥central)
      have htour := card_sub_one_mul_le_hullLength tree cm first hinner
        (fun a b hab => hsep a.val b.val (fun h => hab (Subtype.ext h)))
      have hc : ((central.card : ℝ) - 1) * inner ≤ 2 * Δ := by
        simpa only [Fintype.card_coe, cm] using htour.trans hlen
      have hd : (central.card : ℝ) - 1 ≤ 2 * Δ / inner := (le_div_iff₀ hinner).mpr hc
      linarith
    · simp only [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hΔ) hinner.le)
  have hpartition : privateNew.card + central.card = newMarks.card := by
    exact Finset.card_filter_add_card_filter_not (s := newMarks)
      (fun j => ∃ i, mark j ∈ d.privateTree tree ambient i)
  refine ⟨hpReal, hcentralHull, ?_⟩
  have hp : (privateNew.card : ℝ) + central.card = newMarks.card := by exact_mod_cast hpartition
  rw [← hp]
  linarith


end Burning.ThresholdMarkBudget

namespace Burning.SeparationThresholds.Input

/-- Numerical form of the §7.2 new-mark budget. -/
theorem new_card_lt_ten_D0 (s : Input) {N : ℕ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ s.delta0)
    (_hsep : 0 < s.RStar - 6000 * s.H)
    (hcount : (N : ℝ) ≤ 3 * B / s.RStar + 1 +
      2 * s.delta0 / (s.RStar - 6000 * s.H)) : N < 10 * s.D0 := by
  have hk : (10 ^ 30 : ℝ) ≤ s.k := by
    have hkd : (10 ^ 30 : ℝ) * s.d ≤ s.k := by exact_mod_cast s.hkd
    have hd : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd
    nlinarith
  have hk0 : (0 : ℝ) < s.k := by linarith
  have hk34 : (0 : ℝ) < 3 * s.k / 4 := by positivity
  have hm : (s.M : ℝ) ≤ s.k / 10 ^ 30 := s.M_le_k_real
  have hH : (s.H : ℝ) ≤ s.k / 10 ^ 30 := s.H_le_k_real
  have hR : 3 * (s.k : ℝ) / 4 ≤ s.RStar := by
    dsimp only [RStar]
    nlinarith
  have hHs : 6000 * (s.H : ℝ) ≤ s.k / 10 ^ 10 := by nlinarith [hH]
  have hHs' : 6000 * (s.H : ℝ) ≤ s.k / 1000 := by
    apply hHs.trans
    gcongr
    norm_num
  have hi : 3 * (s.k : ℝ) / 4 ≤ s.RStar - 6000 * s.H := by
    calc
      _ ≤ s.RStar - s.k / 1000 := by
        dsimp only [RStar]
        nlinarith
      _ ≤ _ := sub_le_sub_left hHs' _
  have hR0 : 0 < s.RStar := s.RStar_pos
  have hδ : 0 ≤ s.delta0 := hB0.trans hB
  have hδ' : s.delta0 ≤ ((s.D0 : ℝ) + s.M + 1 / 2) * s.k := s.delta0_le_main
  have hfirst : 3 * B / s.RStar ≤ 4 * ((s.D0 : ℝ) + s.M + 1 / 2) := by
    have hnum : 3 * B ≤ 3 * s.delta0 := by linarith
    have hq := div_le_div_of_nonneg_right hnum hR0.le
    have hi' := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * s.delta0)
      hk34 hR
    have hc := hq.trans hi'
    have he : 3 * s.delta0 / (3 * s.k / 4) ≤ 4 * ((s.D0 : ℝ) + s.M + 1 / 2) := by
      rw [div_le_iff₀ hk34]
      nlinarith
    exact hc.trans he
  have hsecond : 2 * s.delta0 / (s.RStar - 6000 * s.H) ≤
      (8 / 3 : ℝ) * ((s.D0 : ℝ) + s.M + 1 / 2) := by
    have hq := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * s.delta0)
      hk34 hi
    have he : 2 * s.delta0 / (3 * s.k / 4) ≤
        (8 / 3 : ℝ) * ((s.D0 : ℝ) + s.M + 1 / 2) := by
      rw [div_le_iff₀ hk34]
      nlinarith
    exact hq.trans he
  have habs : (100 : ℝ) * s.M + 50 ≤ s.D0 := by exact_mod_cast s.D0_absorbs_M
  have hD : (0 : ℝ) < s.D0 := by
    have hd : (0 : ℝ) < s.d := by exact_mod_cast (Nat.zero_lt_of_lt s.hd)
    exact hd.trans_le (by exact_mod_cast s.d_le_D0)
  have hreal : (N : ℝ) < 10 * s.D0 := by
    have hm0 : (0 : ℝ) ≤ s.M := by positivity
    nlinarith
  exact_mod_cast hreal

end Burning.SeparationThresholds.Input
