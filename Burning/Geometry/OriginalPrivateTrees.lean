module

public import Burning.Geometry.PendantExtension
public import Burning.Geometry.PendantLength
public import Burning.Geometry.ManyCentralCover
public import Burning.Geometry.TerminalBranches

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

private theorem mem_segment_to_hull_of_marks {X ι : Type*} [MetricSpace X] [Fintype ι]
    (h4 : RealTree.FourPoint X) (mark : ι → X) {x p z : X}
    (hp : ∀ i, p ∈ segment x (mark i)) (hz : z ∈ indexedTreeSpan mark) : p ∈ segment x z := by
  obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff mark z).mp hz
  by_contra hn
  have hi := (segment_subset_union_segments h4 x (mark i) z (hp i)).resolve_left hn
  have hj := (segment_subset_union_segments h4 x (mark j) z (hp j)).resolve_left hn
  have hpz : p = z := dist_le_zero.mp (by
    linarith [mem_segment_iff.mp hi, mem_segment_iff.mp hj, mem_segment_iff.mp hz,
      dist_triangle (mark i) p (mark j), dist_comm (mark i) p, dist_comm (mark i) z, dist_comm p z])
  exact hn (hpz.symm ▸ RealTree.right_mem_segment x z)

namespace PendantExtension

open CappedTerminalSites

attribute [local instance] metricSpace

variable {X ι : Type*} [MetricSpace X]
variable (base : ι → X) (ell : ι → ℝ)

/-- The raised mark is the new tip when a segment is appended, and the original
mark when its prescribed extension length is zero. -/
@[expose] noncomputable def grownMark (i : ι) : Carrier base ell :=
  if h : 0 < ell i then tip base ell i h else old base ell (base i)

theorem dist_old_grownMark (hEll : ∀ i, 0 ≤ ell i) (x : X) (i : ι) :
    dist (old base ell x) (grownMark base ell i) = dist x (base i) + ell i := by
  unfold grownMark
  split
  · exact dist_old_tip base ell x i ‹0 < ell i›
  · have he : ell i = 0 := le_antisymm (le_of_not_gt ‹¬ 0 < ell i›) (hEll i)
    simp [he]

theorem dist_grownMark_old (hEll : ∀ i, 0 ≤ ell i) (i : ι) (x : X) :
    dist (grownMark base ell i) (old base ell x) = dist (base i) x + ell i := by
  rw [dist_comm, dist_old_grownMark base ell hEll, dist_comm x (base i)]

theorem dist_grownMark_ne (hEll : ∀ i, 0 ≤ ell i) {i j : ι} (hij : i ≠ j) :
    dist (grownMark base ell i) (grownMark base ell j) = dist (base i) (base j) + ell i + ell j := by
  by_cases hi : 0 < ell i
  · by_cases hj : 0 < ell j
    · simp [grownMark, hi, hj, dist_tip_ne base ell hij]
    · have hzero : ell j = 0 := le_antisymm (le_of_not_gt hj) (hEll j)
      simp [grownMark, hi, hzero]
  · have hzero : ell i = 0 := le_antisymm (le_of_not_gt hi) (hEll i)
    rw [show grownMark base ell i = old base ell (base i) by simp [grownMark, hi],
      dist_old_grownMark base ell hEll, hzero, add_zero]

variable [CompactSpace X]

/-- The embedded old segment is the same geodesic segment in the enlarged tree. -/
theorem image_old_segment (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell)) (a b : X) :
    old base ell '' segment a b = segment (old base ell a) (old base ell b) :=
  image_segment_of_tree_isometry tree grown (isometry_old base ell) a b

theorem image_old_segment_closed (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) :
    ∀ a ∈ old base ell '' S, ∀ b ∈ old base ell '' S, segment a b ⊆ old base ell '' S := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← image_old_segment base ell tree grown]
  exact image_mono (hconv a ha b hb)

variable [CompactSpace (Carrier base ell)] [Fintype ι] [DecidableEq ι]

/-- With at least three indices, the hull of the other raised marks contains
the embedded hull of the other original marks. -/
theorem image_old_otherTreeSpan_subset (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) (hcard : 3 ≤ Fintype.card ι) (i : ι) :
    old base ell '' otherTreeSpan base i ⊆ otherTreeSpan (grownMark base ell) i := by
  classical
  have hbase (j : {j : ι // j ≠ i}) :
      old base ell (base j) ∈ otherTreeSpan (grownMark base ell) i := by
    let remaining := (Finset.univ : Finset ι).erase i |>.erase j.val
    have hpos : 0 < remaining.card := by
      dsimp [remaining]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hseg : old base ell (base j) ∈ segment (grownMark base ell j) (grownMark base ell k) := by
      apply mem_segment_iff.mpr
      rw [dist_grownMark_old base ell hEll, dist_old_grownMark base ell hEll,
        dist_grownMark_ne base ell hEll hkj.symm, dist_self]
      ring
    exact (mem_indexedTreeSpan_iff _ _).mpr ⟨j, ⟨k, hki⟩, hseg⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, k, hk⟩ := (mem_indexedTreeSpan_iff (fun j : {j : ι // j ≠ i} ↦ base j) z).mp hz
  have hz' : old base ell z ∈ segment (old base ell (base j)) (old base ell (base k)) := by
    rw [← image_old_segment base ell tree grown]
    exact mem_image_of_mem _ hk
  exact indexedTreeSpan_convex grown _ _ (hbase j) _ (hbase k) hz'

/-- Raising the marks preserves the old gate into the hull of the other marks. -/
theorem grown_gate_eq_old_gate (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) (hcard : 3 ≤ Fintype.card ι)
    {cap oldCap : ℝ} (d : CappedTerminalSites (grownMark base ell) cap)
    (d₀ : CappedTerminalSites base oldCap) (i : ι) :
    d.gate i = old base ell (d₀.gate i) := by
  let g := old base ell (d₀.gate i)
  have hg : g ∈ otherTreeSpan (grownMark base ell) i :=
    image_old_otherTreeSpan_subset base ell tree grown hEll hcard i (mem_image_of_mem _ (d₀.gate_mem i))
  have hleg (j : {j : ι // j ≠ i}) : g ∈ segment (grownMark base ell i) (grownMark base ell j) := by
    apply mem_segment_iff.mpr
    change dist (grownMark base ell i) (old base ell (d₀.gate i)) +
      dist (old base ell (d₀.gate i)) (grownMark base ell j) = dist (grownMark base ell i) (grownMark base ell j)
    rw [dist_grownMark_old base ell hEll, dist_old_grownMark base ell hEll,
      dist_grownMark_ne base ell hEll j.property.symm]
    linarith [d₀.gate_dist i (base j) (otherTreeSpan_mem_mark base j.property)]
  have hgate := mem_segment_to_hull_of_marks grown.1 _ hleg (d.gate_mem i)
  have h := d.gate_dist i g hg
  exact dist_le_zero.mp (by linarith [mem_segment_iff.mp hgate, dist_comm (d.gate i) g])

/-- The new terminal stem contains the whole pendant segment. Its original
part ends at an original site, and the original mark is in that private tree. -/
theorem old_site_and_private_mark (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    [Nonempty ι] (hEll : ∀ i, 0 ≤ ell i) (hcard : 3 ≤ Fintype.card ι)
    {cap oldCap : ℝ} (d : CappedTerminalSites (grownMark base ell) cap)
    (d₀ : CappedTerminalSites base oldCap) (hEllCap : ∀ i, ell i ≤ cap)
    {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hbase : ∀ i, base i ∈ S) (i : ι) :
    d.site i ∈ old base ell '' S ∧
      old base ell (base i) ∈ d.privateTree grown (old base ell '' S) i ∧
      dist (d.site i) (old base ell (base i)) + ell i = d.stemLength i := by
  let w := old base ell (base i)
  let g := old base ell (d₀.gate i)
  have hgate : d.gate i = g := grown_gate_eq_old_gate base ell tree grown hEll hcard d d₀ i
  have hsw : dist (grownMark base ell i) w = ell i := by
    exact (dist_grownMark_old base ell hEll i (base i)).trans (by rw [dist_self, zero_add])
  have hwg : w ∈ segment (grownMark base ell i) g := by
    apply mem_segment_iff.mpr
    rw [hsw]
    change ell i + dist (old base ell (base i)) (old base ell (d₀.gate i)) =
      dist (grownMark base ell i) (old base ell (d₀.gate i))
    rw [dist_old, dist_grownMark_old base ell hEll]
    ring
  have hsg : d.site i ∈ segment (grownMark base ell i) g := hgate ▸ d.site_between i
  have hdist : dist (grownMark base ell i) w ≤ dist (grownMark base ell i) (d.site i) := by
    rw [hsw, d.site_dist i, hgate]
    exact le_min (hEllCap i) (by linarith [mem_segment_iff.mp hwg, dist_nonneg (x := w) (y := g)])
  have hsSuffix : d.site i ∈ segment w g := mem_segment_of_dist_le grown.1 hwg hsg hdist
  have hwStem : w ∈ d.stem i := by
    apply mem_segment_iff.mpr
    linarith [mem_segment_iff.mp hwg, mem_segment_iff.mp hsg, mem_segment_iff.mp hsSuffix]
  have hgateS : d₀.gate i ∈ S := by
    obtain ⟨j, k, hk⟩ := (mem_indexedTreeSpan_iff _ _).mp (d₀.gate_mem i)
    exact hconv _ (hbase j.val) _ (hbase k.val) hk
  have hsite : d.site i ∈ old base ell '' S := image_old_segment_closed base ell tree grown hconv
    _ (mem_image_of_mem _ (hbase i)) _ (mem_image_of_mem _ hgateS) hsSuffix
  refine ⟨hsite, ⟨mem_image_of_mem _ (hbase i), ?_⟩, ?_⟩
  · rw [markedTreeProjection_eq_of_mem grown _ (d.stem_subset grown i hwStem)]
    exact ⟨hwStem, fun h ↦ h⟩
  · change dist (d.site i) w + ell i = dist (grownMark base ell i) (d.site i)
    linarith [mem_segment_iff.mp hwStem, dist_comm (d.site i) w]

variable [MeasurableSpace X] [BorelSpace X]

private theorem base_gate_height_of_maximal (tree : TreeMetric X) {S candidates : Set X}
    (hS : IsCompact S) (hcandidates : leaves S ⊆ candidates) {oldCap radius : ℝ}
    (d₀ : CappedTerminalSites base oldCap)
    (hsep : ∀ i j, i ≠ j → 2 * radius < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * radius < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal)
    (i : ι) {x : X} (hx : x ∈ S)
    (hgate : ∀ q ∈ otherTreeSpan base i, dist x q = dist x (d₀.gate i) + dist (d₀.gate i) q) :
    dist x (d₀.gate i) ≤ dist (base i) (d₀.gate i) := by
  by_contra! hlong
  obtain ⟨y, hy, hxPath⟩ := exists_leaf_along_descendants tree.1 hS (root := d₀.gate i) hx
  have hdistY : dist (base i) (d₀.gate i) < dist y (d₀.gate i) := by
    linarith [mem_segment_iff.mp hxPath, dist_comm (d₀.gate i) y, dist_comm (d₀.gate i) x,
      dist_nonneg (x := x) (y := y)]
  have hne : d₀.gate i ≠ x := (dist_pos.mp (lt_of_le_of_lt dist_nonneg hlong)).symm
  have hgateY (q : X) (hq : q ∈ otherTreeSpan base i) :
      dist y q = dist y (d₀.gate i) + dist (d₀.gate i) q :=
    gate_formula_extend_outwards tree.1 hne hxPath (hgate q hq)
  have hlonger (j : ι) (hj : j ≠ i) : dist (base i) (base j) < dist y (base j) := by
    have hq := otherTreeSpan_mem_mark base hj
    linarith [d₀.gate_dist i (base j) hq, hgateY _ hq]
  have hsep' (j k : ι) (hjk : j ≠ k) :
      2 * radius < dist (Function.update base i y j) (Function.update base i y k) := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne hjk.symm]
      exact (hsep i k hjk).trans (hlonger k hjk.symm)
    · by_cases hk : k = i
      · subst k
        rw [Function.update_of_ne hj, Function.update_self, dist_comm (base j) y]
        exact (hsep i j (fun h ↦ hj h.symm)).trans (hlonger j hj)
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact hsep j k hjk
  have hNew := indexedTreeSpan_update_length tree base i (d₀.gate_mem i) hgateY
  have hOld := indexedTreeSpan_update_length tree base i (d₀.gate_mem i) (d₀.gate_dist i)
  rw [Function.update_eq_self] at hOld
  linarith [hmax i y (hcandidates hy) hsep', dist_comm (base i) (d₀.gate i), dist_comm y (d₀.gate i)]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The old portion of an enlarged private tree is the private tree formed
with the same marked hull and restricted to the old ambient set. -/
theorem original_private_eq_inter [Nonempty ι]
    (grown : TreeMetric (Carrier base ell)) {tipMark : ι → Carrier base ell} {cap : ℝ}
    (d : CappedTerminalSites tipMark cap) {S : Set X} {U : Set (Carrier base ell)}
    (hsub : old base ell '' S ⊆ U) (i : ι) :
    d.privateTree grown (old base ell '' S) i = d.privateTree grown U i ∩ (old base ell '' S) := by
  ext x
  exact ⟨fun h ↦ ⟨⟨hsub h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The original ambient tree is covered by the original portions of the
private trees and of the connector with its grafts. -/
theorem original_eq_restricted_connector_union_private [Nonempty ι]
    (grown : TreeMetric (Carrier base ell)) {tipMark : ι → Carrier base ell} {cap : ℝ}
    (d : CappedTerminalSites tipMark cap) {S : Set X} {U : Set (Carrier base ell)}
    (hsub : old base ell '' S ⊆ U) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (tipMark i) (tipMark j)) :
    old base ell '' S = (d.connectorWithGrafts grown U ∩ (old base ell '' S)) ∪
      ⋃ i, (d.privateTree grown U i ∩ (old base ell '' S)) := by
  have hC : d.connectorWithGrafts grown (old base ell '' S) =
      d.connectorWithGrafts grown U ∩ (old base ell '' S) := by
    ext x
    exact ⟨fun h ↦ ⟨⟨hsub h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  calc
    _ = d.connectorWithGrafts grown (old base ell '' S) ∪
        ⋃ i, d.privateTree grown (old base ell '' S) i :=
      d.ambient_eq_connectorWithGrafts_union_privateTrees grown hsep
    _ = _ := by simp_rw [hC, original_private_eq_inter base ell grown d hsub]

/-- For a maximum-length original packing, the original mark is a highest
point of the original part of its enlarged private tree. -/
theorem original_privateTrees_height [Nontrivial ι]
    (tree : TreeMetric X) (grown : TreeMetric (Carrier base ell))
    (hEll : ∀ i, 0 ≤ ell i) (hcard : 3 ≤ Fintype.card ι)
    {cap radius : ℝ} (d : CappedTerminalSites (grownMark base ell) cap) (hEllCap : ∀ i, ell i ≤ cap)
    {S candidates : Set X} (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hbase : ∀ i, base i ∈ S) (hcandidates : leaves S ⊆ candidates)
    (hsep : ∀ i j, i ≠ j → 2 * radius < dist (base i) (base j))
    (hmax : ∀ i y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * radius < dist (Function.update base i y j) (Function.update base i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal) :
    ∀ i, d.site i ∈ old base ell '' S ∧
      old base ell (base i) ∈ d.privateTree grown (old base ell '' S) i ∧
      dist (d.site i) (old base ell (base i)) + ell i = d.stemLength i ∧
      ∀ z ∈ d.privateTree grown (old base ell '' S) i, dist (d.site i) z ≤ dist (d.site i) (old base ell (base i)) := by
  obtain ⟨d₀⟩ := exists_cappedTerminalSites tree base (cap := 0) le_rfl
  intro i
  obtain ⟨hsite, hmark, hstem⟩ := old_site_and_private_mark base ell tree grown hEll hcard d d₀ hEllCap hconv hbase i
  refine ⟨hsite, hmark, hstem, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz.1
  let tipMark := grownMark base ell
  let p := markedTreeProjection grown tipMark (old base ell x)
  let gi := d₀.gate i
  have hG : d.gate i = old base ell gi := grown_gate_eq_old_gate base ell tree grown hEll hcard d d₀ i
  have hp : p ∈ segment (tipMark i) (d.site i) := hz.2.1
  have hpG : p ∈ segment (tipMark i) (d.gate i) := mem_segment_trans_left hp (d.site_between i)
  have hgateHull : d.gate i ∈ indexedTreeSpan tipMark := otherTreeSpan_subset tipMark i (d.gate_mem i)
  have hzGate := markedTreeProjection_dist grown tipMark (old base ell x) hgateHull
  have hgate (q : X) (hq : q ∈ otherTreeSpan base i) : dist x q = dist x gi + dist gi q := by
    have hmarkPath (j : {j : ι // j ≠ i}) : gi ∈ segment x (base j) := by
      have htip : d.gate i ∈ segment (tipMark i) (tipMark j) := mem_segment_iff.mpr
        (d.gate_dist i _ (otherTreeSpan_mem_mark tipMark j.property)).symm
      have hpj := mem_segment_trans_right hpG htip
      have hzTip := markedTreeProjection_dist grown tipMark (old base ell x) (indexedTreeSpan_mark_mem tipMark j)
      have hpath : dist (old base ell x) (tipMark j) =
          dist (old base ell x) (d.gate i) + dist (d.gate i) (tipMark j) := by
        linarith [mem_segment_iff.mp hpj]
      rw [hG] at hpath
      change dist (old base ell x) (grownMark base ell j) =
        dist (old base ell x) (old base ell gi) + dist (old base ell gi) (grownMark base ell j) at hpath
      rw [dist_old_grownMark base ell hEll, dist_old, dist_old_grownMark base ell hEll] at hpath
      exact mem_segment_iff.mpr (by linarith)
    exact (mem_segment_iff.mp (mem_segment_to_hull_of_marks tree.1 _ hmarkPath hq)).symm
  have hbound := base_gate_height_of_maximal base tree hS hcandidates d₀ hsep hmax i hx hgate
  have hsitePath := mem_segment_trans_right hp (d.site_between i)
  have hxSite := markedTreeProjection_dist grown tipMark (old base ell x) (d.site_mem grown i)
  have hwStem : old base ell (base i) ∈ segment (tipMark i) (d.site i) := by
    apply mem_segment_iff.mpr
    have htipw := dist_grownMark_old base ell hEll i (base i)
    change dist (tipMark i) (old base ell (base i)) = dist (base i) (base i) + ell i at htipw
    change dist (d.site i) (old base ell (base i)) + ell i = dist (tipMark i) (d.site i) at hstem
    rw [dist_self, zero_add] at htipw
    linarith [dist_comm (d.site i) (old base ell (base i))]
  have hwPath := mem_segment_trans_right hwStem (d.site_between i)
  have hxG : dist (old base ell x) (d.gate i) ≤ dist (old base ell (base i)) (d.gate i) := by
    rw [hG, dist_old, dist_old]
    exact hbound
  change dist (old base ell x) (d.gate i) = dist (old base ell x) p + dist p (d.gate i) at hzGate
  change dist (old base ell x) (d.site i) = dist (old base ell x) p + dist p (d.site i) at hxSite
  linarith [mem_segment_iff.mp hsitePath, mem_segment_iff.mp hwPath,
    dist_comm (d.site i) (old base ell x), dist_comm (d.site i) (old base ell (base i))]

omit [CompactSpace X] [CompactSpace (Carrier base ell)] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace X] [BorelSpace X] in
/-- An attachment-inclusive pendant arm is the full segment from the raised
mark to its original base. -/
theorem arm_subset_segment_from_grownMark (hEll : ∀ i, 0 ≤ ell i) (i : ι) :
    arm base ell i ⊆ segment (grownMark base ell i) (old base ell (base i)) :=
  (arm_eq_segment base ell i (hEll i)).le.trans (segment_comm _ _).le

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- If the original part of each private tree has its maximum at the original
mark, then the whole enlarged private tree has its maximum at the raised tip. -/
theorem enlarged_privateTrees_height [Nonempty ι]
    (grown : TreeMetric (Carrier base ell)) (hEll : ∀ i, 0 ≤ ell i)
    {cap : ℝ} (d : CappedTerminalSites (grownMark base ell) cap)
    {S : Set X} {U : Set (Carrier base ell)}
    (hU : U ⊆ (old base ell '' S) ∪ ⋃ i, arm base ell i)
    (hF : indexedTreeSpan (grownMark base ell) ⊆ U)
    (hstem : ∀ i, dist (d.site i) (old base ell (base i)) + ell i = d.stemLength i)
    (hheight : ∀ i z, z ∈ d.privateTree grown (old base ell '' S) i →
      dist (d.site i) z ≤ dist (d.site i) (old base ell (base i))) :
    ∀ i, grownMark base ell i ∈ d.privateTree grown U i ∧
      ∀ z ∈ d.privateTree grown U i, dist (d.site i) z ≤ d.stemLength i := by
  intro i
  refine ⟨d.stem_subset_privateTree grown hF i (RealTree.left_mem_segment _ _), ?_⟩
  intro z hz
  rcases hU hz.1 with hzo | hza
  · linarith [hheight i z ⟨hzo, hz.2⟩, hstem i, hEll i]
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hza
    have hmark : old base ell (base j) ∈ d.stem j := by
      apply mem_segment_iff.mpr
      have h := dist_grownMark_old base ell hEll j (base j)
      rw [dist_self, zero_add] at h
      have hh := hstem j
      change dist (d.site j) (old base ell (base j)) + ell j = dist (grownMark base ell j) (d.site j) at hh
      linarith [dist_comm (d.site j) (old base ell (base j))]
    have hzs : z ∈ d.stem j := segment_subset_of_endpoints_in_segment grown
      (RealTree.left_mem_segment _ _) hmark (arm_subset_segment_from_grownMark base ell hEll j hj)
    have hp : markedTreeProjection grown (grownMark base ell) z = z :=
      markedTreeProjection_eq_of_mem grown _ (d.stem_subset grown j hzs)
    have hzStem : z ∈ d.stem i := hp ▸ hz.2.1
    change dist (d.site i) z ≤ dist (grownMark base ell i) (d.site i)
    linarith [mem_segment_iff.mp hzStem, dist_comm (d.site i) z,
      dist_nonneg (x := grownMark base ell i) (y := z)]

end PendantExtension

end Burning
