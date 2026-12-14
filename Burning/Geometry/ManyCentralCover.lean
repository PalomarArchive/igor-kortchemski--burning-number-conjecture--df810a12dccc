module

public import Burning.Geometry.CutSavings
public import Burning.Geometry.TerminalBranches

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]

section Length

variable [MeasurableSpace X] [BorelSpace X]

private theorem dist_le_subtree_length (tree : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hfin : RealTree.lengthMeasure X S ≠ ⊤)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : dist a b ≤ (RealTree.lengthMeasure X S).toReal := by
  have h := measure_mono (μ := RealTree.lengthMeasure X) (hconv a ha b hb)
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff X).mp tree a b).1)] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

/-- A ball cover of a compact subtree by balls of radii at least `η` has a subcover
of size at most one plus twice the skeletal length divided by `η`. -/
theorem exists_small_ball_subcover (tree : TreeMetric X) {J : Set X} (hJ : IsCompact J)
    (hconv : ∀ a ∈ J, ∀ b ∈ J, segment a b ⊆ J) (hfin : RealTree.lengthMeasure X J ≠ ⊤)
    (stock : Finset ι) (centre : ι → X) (radius : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (hcentre : ∀ i ∈ stock, centre i ∈ J) (hradius : ∀ i ∈ stock, η ≤ radius i)
    (hcover : ∀ x ∈ J, ∃ i ∈ stock, x ∈ closedBall (centre i) (radius i)) :
    ∃ B ⊆ stock, (∀ x ∈ J, ∃ i ∈ B, x ∈ closedBall (centre i) (radius i)) ∧
      (B.card : ℝ) ≤ 1 + 2 * (RealTree.lengthMeasure X J).toReal / η := by
  classical
  let covers (B : Finset ι) := ∀ x ∈ J, ∃ i ∈ B, x ∈ closedBall (centre i) (radius i)
  let candidates := stock.powerset.filter covers
  have hn : candidates.Nonempty := ⟨stock, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hcover⟩⟩
  obtain ⟨B, hB, hmin⟩ := candidates.exists_min_image Finset.card hn
  have hBs : B ⊆ stock := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have hBc : covers B := (Finset.mem_filter.mp hB).2
  refine ⟨B, hBs, hBc, ?_⟩
  by_cases hcard : B.card ≤ 1
  · have hc : (B.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact hc.trans (le_add_of_nonneg_right (by positivity))
  have hprivate (i : ↥B) : ∃ x ∈ J, x ∈ closedBall (centre i) (radius i) ∧
      ∀ j : ↥B, j ≠ i → radius j < dist x (centre j) := by
    have hnot : ¬ covers (B.erase i) := by
      intro he
      have hh : B.erase i ∈ candidates := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBs), he⟩
      have hm := hmin _ hh
      rw [Finset.card_erase_of_mem i.property] at hm
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
      omega
    unfold covers at hnot
    push Not at hnot
    obtain ⟨x, hx, hn⟩ := hnot
    obtain ⟨j, hj, hjc⟩ := hBc x hx
    have hji : j = (i : ι) := by
      by_contra ht
      exact hn j (Finset.mem_erase.mpr ⟨ht, hj⟩) hjc
    refine ⟨x, hx, hji ▸ hjc, fun j hne ↦ ?_⟩
    exact lt_of_not_ge (fun hh ↦ hn j (Finset.mem_erase.mpr ⟨fun he ↦ hne (Subtype.ext he), j.property⟩)
      (mem_closedBall.mpr hh))
  choose x hxJ hxBall hxOnly using hprivate
  let : LinearOrder ↥B := LinearOrder.lift' B.equivFin B.equivFin.injective
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hJ.isBounded
  let V (i : ↥B) := closure (nearestCell J x R i)
  have hxi (i : ↥B) : x i ∈ V i := by
    apply subset_closure
    refine ⟨hxJ i, hR (hxJ i) (hxJ i), fun j ↦ ⟨?_, fun hj ↦ ?_⟩⟩
    · rw [dist_self]
      exact dist_nonneg
    · rw [dist_self]
      apply dist_pos.mpr
      intro he
      exact (not_lt_of_ge (mem_closedBall.mp (hxBall j))) (he ▸ hxOnly i j (ne_of_lt hj))
  have hci (i : ↥B) : centre i ∈ V i := by
    apply subset_closure
    have hmem := hcentre i (hBs i.property)
    have hd : ∀ j : ↥B, j ≠ i → dist (centre i) (x i) < dist (centre i) (x j) := by
      intro j hj
      rw [dist_comm (centre i) (x i), dist_comm (centre i) (x j)]
      exact (mem_closedBall.mp (hxBall i)).trans_lt (hxOnly j i hj.symm)
    refine ⟨hmem, hR hmem (hxJ i), fun j ↦ ⟨?_, fun hj ↦ hd j (ne_of_lt hj)⟩⟩
    by_cases hj : j = i
    · rw [hj]
    · exact (hd j hj).le
  have hVsub (i : ↥B) : V i ⊆ J :=
    fun _ hz ↦ (closure_nearestCell_subset hJ.isClosed hz).1.1
  have hVconv (i : ↥B) : ∀ a ∈ V i, ∀ b ∈ V i, segment a b ⊆ V i :=
    (closure_nearestCell_compact_convex tree.1 hJ hconv (hxJ i) (R := R)).2
  have hVfin (i : ↥B) : RealTree.lengthMeasure X (V i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (hVsub i))
  have hVcover : (⋃ i, V i) = J := by
    refine Subset.antisymm (iUnion_subset hVsub) (fun a ha ↦ ?_)
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hball : a ∈ ⋃ i : ↥B, closedBall (x i) R := mem_iUnion.mpr
      ⟨⟨j,hj⟩, mem_closedBall.mpr (hR ha (hxJ ⟨j,hj⟩))⟩
    have horig : a ∈ ⋃ i, nearestCell J x R i := (iUnion_nearestCell J x R).symm ▸ ⟨ha, hball⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp horig
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩
  have hVinter (i j : ↥B) (hne : i ≠ j) : (V i ∩ V j).Finite := by
    obtain ⟨z, _, _, hz⟩ := closure_nearestCell_inter_subset_midpoint tree hJ.isClosed x R hne
    exact (finite_singleton z).subset hz
  have htouch (i : ↥B) : ∃ j : ↥B, j ≠ i ∧ ∃ z, z ∈ V i ∧ z ∈ V j := by
    have hothers : (B.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem i.property]; omega)
    obtain ⟨j, hj⟩ := hothers
    let j' : ↥B := ⟨j, (Finset.mem_erase.mp hj).2⟩
    have hji : j' ≠ i := fun e ↦ (Finset.mem_erase.mp hj).1 (congrArg Subtype.val e)
    let U := ⋃ j : {j : ↥B // j ≠ i}, V j.val
    have hU : IsClosed U := isClosed_iUnion_of_finite fun j ↦ isClosed_closure
    have hJsub : J ⊆ V i ∪ U := by
      intro a ha
      rw [← hVcover] at ha
      obtain ⟨j, hj⟩ := mem_iUnion.mp ha
      by_cases he : j = i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
    obtain ⟨z, _, hzi, hzU⟩ := isPreconnected_closed_iff.mp (isPreconnected_segment tree (x i) (x j'))
      (V i) U isClosed_closure hU ((hconv _ (hxJ i) _ (hxJ j')).trans hJsub)
      ⟨x i, RealTree.left_mem_segment _ _, hxi i⟩
      ⟨x j', RealTree.right_mem_segment _ _, mem_iUnion.mpr ⟨⟨j',hji⟩, hxi j'⟩⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzU
    exact ⟨j.val, j.property, z, hzi, hzj⟩
  have hbound (i : ↥B) : η ≤ 2 * (RealTree.lengthMeasure X (V i)).toReal := by
    obtain ⟨j, hji, z, hzi, hzj⟩ := htouch i
    have he : dist z (x i) = dist z (x j) := le_antisymm
      ((closure_nearestCell_subset hJ.isClosed hzi).2 j) ((closure_nearestCell_subset hJ.isClosed hzj).2 i)
    have hr := hradius i (hBs i.property)
    have h1 := dist_le_subtree_length tree (hVconv i) (hVfin i) (hci i) hzi
    have h2 := dist_le_subtree_length tree (hVconv i) (hVfin i) hzi (hxi i)
    linarith [hxOnly j i hji.symm, dist_triangle (centre i) z (x j), dist_comm (x j) (centre i)]
  have hsum := congrArg ENNReal.toReal (lengthMeasure_iUnion_sum_of_finite_inter V
    (fun _ ↦ isClosed_closure.measurableSet) hVinter)
  rw [hVcover, ENNReal.toReal_sum (fun i _ ↦ hVfin i)] at hsum
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ↥B)) ↦ hbound i)
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at h
  have hb : (B.card : ℝ) ≤ 2 * (RealTree.lengthMeasure X J).toReal / η := (le_div_iff₀ hη).mpr h
  linarith

end Length

namespace CappedTerminalSites

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] {mark : ι → X} {cap : ℝ}
variable (d : CappedTerminalSites mark cap)

/-- The central grafts and the selected private trees, restricted to the original tree. -/
@[expose] noncomputable def centralWithOversized (tree : TreeMetric X) (T : Set X)
    (oversized : Finset ι) : Set X :=
  d.connectorWithGrafts tree T ∪ ⋃ i : ↥oversized, d.privateTree tree T i

theorem site_mem_original_private (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (i : ι) : d.site i ∈ d.privateTree tree T i := by
  refine ⟨sites i, ?_⟩
  rw [markedTreeProjection_eq_of_mem tree mark (d.site_mem tree i)]
  exact ⟨RealTree.right_mem_segment _ _, fun _ ↦ rfl⟩

theorem site_mem_central_grafts (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (i : ι) : d.site i ∈ d.connectorWithGrafts tree T := by
  refine ⟨sites i, ?_⟩
  rw [markedTreeProjection_eq_of_mem tree mark (d.site_mem tree i)]
  exact indexedTreeSpan_mark_mem d.site i

theorem centralWithOversized_subset (tree : TreeMetric X) (T : Set X) (oversized : Finset ι) :
    d.centralWithOversized tree T oversized ⊆ T := by
  rintro x (hx | hx)
  · exact hx.1
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.1

theorem centralWithOversized_compact_convex (tree : TreeMetric X) {T : Set X} (hT : IsCompact T)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, segment x y ⊆ T) (sites : ∀ i, d.site i ∈ T)
    (oversized : Finset ι) : IsCompact (d.centralWithOversized tree T oversized) ∧
      (∀ a ∈ d.centralWithOversized tree T oversized, ∀ b ∈ d.centralWithOversized tree T oversized,
        segment a b ⊆ d.centralWithOversized tree T oversized) := by
  let C := d.connectorWithGrafts tree T
  let G := d.centralWithOversized tree T oversized
  have hC := d.connectorWithGrafts_convex tree hconv
  refine ⟨(d.connectorWithGrafts_isCompact tree hT).union
    (isCompact_iUnion fun i : ↥oversized ↦ d.privateTree_isCompact tree hT i), ?_⟩
  have hlink (x : X) (hx : x ∈ G) : ∃ a ∈ C, segment x a ⊆ G := by
    rcases hx with hx | hx
    · exact ⟨x, hx, fun z hz ↦ Or.inl (hC x hx x hx hz)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨d.site i, d.site_mem_central_grafts tree sites i, fun z hz ↦ ?_⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, d.privateTree_convex tree hconv i _ hi _
        (d.site_mem_original_private tree sites i) hz⟩)
  intro x hx y hy z hz
  obtain ⟨a, ha, hxa⟩ := hlink x hx
  obtain ⟨b, hb, hyb⟩ := hlink y hy
  rcases segment_subset_union_segments tree.1 x y a hz with hz | hz
  · exact hxa hz
  rcases segment_subset_union_segments tree.1 a y b hz with hz | hz
  · exact Or.inl (hC a ha b hb hz)
  · exact hyb (segment_comm y b ▸ hz)

private theorem dist_private_original_add_of_other_private (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {i j : ι} (hij : i ≠ j) {z u : X} (hz : z ∈ d.privateTree tree T i)
    (hu : u ∈ d.privateTree tree T j) : dist z u = dist z (d.site i) + dist (d.site i) u := by
  have h1 := d.dist_between_privateTrees tree hsep hij hz hu
  have h2 := d.dist_between_privateTrees tree hsep hij (d.site_mem_original_private tree sites i) hu
  rw [dist_self, zero_add] at h2
  linarith

/-- An unselected private tree meets the central set only at its site, and all
distances from it to the central set add through that site. -/
theorem dist_private_original_add_of_central (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {oversized : Finset ι} {i : ι} (hi : i ∉ oversized) {z u : X} (hz : z ∈ d.privateTree tree T i)
    (hu : u ∈ d.centralWithOversized tree T oversized) :
    dist z u = dist z (d.site i) + dist (d.site i) u := by
  rcases hu with hu | hu
  · exact d.dist_privateTree_to_connectorWithGrafts tree hsep hz hu
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    have hne : i ≠ j := fun he ↦ hi (he.symm ▸ j.property)
    exact d.dist_private_original_add_of_other_private tree sites hsep hne hz hj

/-- A centre outside a private tree sees its original part through the site. -/
theorem dist_private_original_add_of_outside (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {i : ι} {z u : X} (hz : z ∈ d.privateTree tree T i)
    (hu : u ∈ T) (hui : u ∉ d.privateTree tree T i) :
    dist z u = dist z (d.site i) + dist (d.site i) u := by
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees tree (ambient := T) hsep] at hu
  rcases hu with hu | hu
  · exact d.dist_privateTree_to_connectorWithGrafts tree hsep hz hu
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    have hne : i ≠ j := fun he ↦ hui (he.symm ▸ hj)
    exact d.dist_private_original_add_of_other_private tree sites hsep hne hz hj

/-- Moving an exterior centre toward the central set keeps its assigned original
mark covered. Its new trace is a ball of radius at least `cap - 4 * slack`. -/
theorem exists_adjusted_central_trace (tree : TreeMetric X) {T : Set X}
    (hconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T) (sites : ∀ i, d.site i ∈ T)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (oversized : Finset ι)
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hheight : ∀ i, dist (d.site i) (w i) ≤ cap) (i : ι) {c : X} (hc : c ∈ T)
    {slack : ℝ} (hslack : 0 ≤ slack) (hwi : w i ∈ closedBall c (cap - 2 * slack)) :
    ∃ c' ∈ T, ∃ p ∈ d.centralWithOversized tree T oversized, ∃ r ∈ Icc (cap - 4 * slack) (cap - 2 * slack),
      w i ∈ closedBall c' (cap - 2 * slack) ∧
      d.centralWithOversized tree T oversized ∩ closedBall c' (cap - 2 * slack) =
        d.centralWithOversized tree T oversized ∩ closedBall p r ∧
      d.centralWithOversized tree T oversized ∩ closedBall c (cap - 2 * slack) ⊆
        d.centralWithOversized tree T oversized ∩ closedBall c' (cap - 2 * slack) := by
  classical
  let G := d.centralWithOversized tree T oversized
  let r₀ := cap - 2 * slack
  change ∃ c' ∈ T, ∃ p ∈ G, ∃ r ∈ Icc (cap - 4 * slack) r₀, w i ∈ closedBall c' r₀ ∧
    G ∩ closedBall c' r₀ = G ∩ closedBall p r ∧ G ∩ closedBall c r₀ ⊆ G ∩ closedBall c' r₀
  by_cases hcG : c ∈ G
  · exact ⟨c, hc, c, hcG, r₀, ⟨by dsimp [r₀]; linarith, le_rfl⟩, hwi, rfl, Subset.rfl⟩
  have hc' := hc
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees tree (ambient := T) hsep] at hc'
  have hcP : c ∈ ⋃ j, d.privateTree tree T j := hc'.resolve_left fun h ↦ hcG (Or.inl h)
  obtain ⟨j, hcj⟩ := mem_iUnion.mp hcP
  have hj : j ∉ oversized := fun hj ↦ hcG (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hcj⟩))
  have hsiteG : d.site j ∈ G := Or.inl (d.site_mem_central_grafts tree sites j)
  have hproj {y z : X} (hy : y ∈ d.privateTree tree T j) (hz : z ∈ G) :
      dist z y = dist y (d.site j) + dist z (d.site j) := by
    linarith [d.dist_private_original_add_of_central tree sites hsep hj hy hz,
      dist_comm z y, dist_comm z (d.site j)]
  have hshift : ∃ c' ∈ d.privateTree tree T j, dist c' (d.site j) ≤ 2 * slack ∧
      dist c' (d.site j) ≤ dist c (d.site j) ∧ w i ∈ closedBall c' r₀ := by
    by_cases hji : j = i
    · subst j
      let a := d.site i
      let t := max 0 (dist a (w i) - r₀)
      have hR : 0 ≤ r₀ := dist_nonneg.trans (mem_closedBall.mp hwi)
      have ht₀ : 0 ≤ t := le_max_left _ _
      have ht : t ≤ dist a (w i) := max_le dist_nonneg (by linarith)
      obtain ⟨q, hq, hqa, hqw⟩ := exists_point_on_segment_at_dist tree ht₀ ht
      have hqP : q ∈ d.privateTree tree T i :=
        d.privateTree_convex tree hconv i _ (d.site_mem_original_private tree sites i) _ (hw i) hq
      have htS : t ≤ 2 * slack := max_le (by positivity) (by dsimp [a, r₀]; linarith [hheight i])
      have htC : t ≤ dist c a := max_le dist_nonneg (by
        linarith [dist_triangle a c (w i), mem_closedBall.mp hwi, dist_comm a c, dist_comm c (w i)])
      refine ⟨q, hqP, ?_, ?_, mem_closedBall.mpr ?_⟩
      · linarith [dist_comm a q]
      · linarith [dist_comm a q]
      · linarith [dist_comm q (w i), le_max_right (0 : ℝ) (dist a (w i) - r₀)]
    · refine ⟨d.site j, d.site_mem_original_private tree sites j, ?_, ?_, mem_closedBall.mpr ?_⟩
      · rw [dist_self]; positivity
      · rw [dist_self]; positivity
      · have hd := d.dist_private_original_add_of_other_private tree sites hsep hji hcj (hw i)
        linarith [dist_comm c (w i), dist_comm (d.site j) (w i), mem_closedBall.mp hwi,
          dist_nonneg (x := c) (y := d.site j)]
  obtain ⟨c', hc'P, hcs, hstep, hwi'⟩ := hshift
  let r := r₀ - dist c' (d.site j)
  refine ⟨c', hc'P.1, d.site j, hsiteG, r, ⟨by dsimp [r, r₀]; linarith,
    by dsimp [r]; linarith [dist_nonneg (x := c') (y := d.site j)]⟩, hwi', ?_, ?_⟩
  · ext z
    constructor <;> rintro ⟨hz, hb⟩ <;> refine ⟨hz, mem_closedBall.mpr ?_⟩
    · dsimp [r]
      linarith [hproj hc'P hz, mem_closedBall.mp hb]
    · have h := mem_closedBall.mp hb
      dsimp [r] at h
      linarith [hproj hc'P hz]
  · rintro z ⟨hz, hb⟩
    exact ⟨hz, mem_closedBall.mpr (by linarith [hproj hcj hz, hproj hc'P hz, mem_closedBall.mp hb])⟩

/-- A retained trace and its own nonoversized private part fit within the
diameter for an exceptional label. -/
theorem pairwise_dist_le_trace_union_private (tree : TreeMetric X) {T : Set X}
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {oversized : Finset ι} {i : ι} (hi : i ∉ oversized) {w c : X}
    (hw : w ∈ d.privateTree tree T i) (hc : c ∈ T) {slack : ℝ} (hslack : 0 ≤ slack)
    (hwi : w ∈ closedBall c (cap - 2 * slack)) (hwCap : dist (d.site i) w ≤ cap)
    (hheight : ∀ z ∈ d.privateTree tree T i, dist (d.site i) z ≤ dist (d.site i) w)
    (hsmall : ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i, dist a b ≤ 2 * (cap - slack)) :
    let A := (d.centralWithOversized tree T oversized ∩ closedBall c (cap - 2 * slack)) ∪
      d.privateTree tree T i
    ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 2 * (cap - slack) := by
  let G := d.centralWithOversized tree T oversized
  let P := d.privateTree tree T i
  have hcross {x z : X} (hx : x ∈ P) (hz : z ∈ G ∩ closedBall c (cap - 2 * slack)) :
      dist x z ≤ 2 * (cap - slack) := by
    have hcz := mem_closedBall.mp hz.2
    by_cases hcP : c ∈ P
    · have hgate := d.dist_private_original_add_of_central tree sites hsep hi hcP hz.1
      linarith [dist_triangle x (d.site i) z, dist_comm x (d.site i), dist_comm c z,
        (hheight x hx).trans hwCap, dist_nonneg (x := c) (y := d.site i)]
    · have hdistX := d.dist_private_original_add_of_outside tree sites hsep hx hc hcP
      have hdistW := d.dist_private_original_add_of_outside tree sites hsep hw hc hcP
      linarith [hheight x hx, dist_triangle x c z, dist_comm c z, dist_comm (d.site i) x,
        dist_comm (d.site i) w, mem_closedBall.mp hwi]
  dsimp only
  rintro a (ha | ha) b (hb | hb)
  · linarith [dist_triangle_right a b c, mem_closedBall.mp ha.2, mem_closedBall.mp hb.2]
  · rw [dist_comm]; exact hcross hb ha
  · exact hcross ha hb
  · exact hsmall _ ha _ hb

/-- In a group of nonoversized private parts, cross distances are bounded by
the corresponding distances between original marks. -/
theorem pairwise_dist_le_group_original_private (tree : TreeMetric X) {T : Set X}
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (group : Finset ι)
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hheight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {t : ℝ} (hwithin : ∀ i ∈ group, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i, dist a b ≤ 2 * t)
    (hbetween : ∀ i ∈ group, ∀ j ∈ group, i ≠ j → dist (w i) (w j) ≤ 2 * t) :
    let P := ⋃ i : ↥group, d.privateTree tree T i
    ∀ a ∈ P, ∀ b ∈ P, dist a b ≤ 2 * t := by
  dsimp only
  intro a ha b hb
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  by_cases h : (i : ι) = j
  · exact hwithin i i.property _ hi _ (h.symm ▸ hj)
  · have hl := d.dist_between_privateTrees tree hsep h hi hj
    have hr := d.dist_between_privateTrees tree hsep h (hw i) (hw j)
    linarith [hheight i a hi, hheight j b hj, hbetween i i.property j j.property h,
      dist_comm a (d.site i), dist_comm (w i) (d.site i)]

variable [MeasurableSpace X] [BorelSpace X]

private theorem centralWithOversized_length_le (tree : TreeMetric X) {T : Set X}
    (hfin : RealTree.lengthMeasure X T ≠ ⊤) (oversized : Finset ι) :
    (RealTree.lengthMeasure X (d.centralWithOversized tree T oversized)).toReal ≤
      (RealTree.lengthMeasure X (d.connectorWithGrafts tree T)).toReal +
        ∑ i : ↥oversized, (RealTree.lengthMeasure X (d.privateTree tree T i)).toReal := by
  let μ := RealTree.lengthMeasure X
  let C := d.connectorWithGrafts tree T
  let P (i : ↥oversized) := d.privateTree tree T i
  have hCfin : μ C ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono fun _ hz ↦ hz.1)
  have hPfin (i : ↥oversized) : μ (P i) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono fun _ hz ↦ hz.1)
  have hsum : μ (⋃ i, P i) ≤ ∑ i, μ (P i) := by
    simpa only [tsum_fintype] using (measure_iUnion_le P : μ (⋃ i, P i) ≤ ∑' i, μ (P i))
  have h : μ (C ∪ ⋃ i, P i) ≤ μ C + ∑ i, μ (P i) := (measure_union_le _ _).trans (add_le_add le_rfl hsum)
  have hsumfin : (∑ i, μ (P i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ ↦ hPfin i
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCfin, hsumfin⟩) h
  rw [ENNReal.toReal_add hCfin hsumfin, ENNReal.toReal_sum fun i _ ↦ hPfin i] at hreal
  exact hreal

/-- The private parts whose diameter exceeds the exceptional width use at
least `cap - 2 * slack` of graft charge each. The central length charges each
graft at most once, even when it includes those oversized stems. -/
theorem exists_oversized_private_budget (tree : TreeMetric X) {T U : Set X} (hTU : T ⊆ U)
    (hU : IsCompact U) (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤) (hF : indexedTreeSpan mark ⊆ U)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    {slack : ℝ} (hslack : 0 ≤ slack) (hR : 0 < cap - 2 * slack) :
    let B := (RealTree.lengthMeasure X (U \ indexedTreeSpan mark)).toReal
    ∃ oversized : Finset ι,
      (∀ i ∉ oversized, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i,
        dist a b ≤ 2 * (cap - slack)) ∧
      (oversized.card : ℝ) ≤ B / (cap - 2 * slack) ∧
      (RealTree.lengthMeasure X (d.centralWithOversized tree T oversized)).toReal ≤
        (RealTree.lengthMeasure X d.connector).toReal + B + cap * B / (cap - 2 * slack) := by
  classical
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan mark
  let B := (μ (U \ F)).toReal
  let L (i : ι) := (μ (d.privateTree tree U i)).toReal
  let b (i : ι) := L i - d.stemLength i
  let isSmall (i : ι) := ∀ a ∈ d.privateTree tree U i, ∀ c ∈ d.privateTree tree U i,
    dist a c ≤ 2 * (cap - slack)
  let oversized := Finset.univ.filter fun i ↦ ¬ isSmall i
  have hmono (i : ι) : d.privateTree tree T i ⊆ d.privateTree tree U i :=
    fun _ hz ↦ ⟨hTU hz.1, hz.2⟩
  have hiFin (i : ι) : μ (d.privateTree tree U i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun _ hz ↦ hz.1)
  have hb (i : ι) : 0 ≤ b i := by
    rw [show b i = L i - d.stemLength i from rfl, ← d.privateTree_off_length tree hF hfin i]
    exact ENNReal.toReal_nonneg
  have hBdiff : B = (μ U).toReal - (μ F).toReal :=
    measureReal_diff_eq_sub_of_subset hF (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet hfin
  have hbsum : (∑ i, b i) ≤ B := by
    rw [hBdiff]
    exact d.sum_privateTree_off_length_le tree hU hF hfin hsep
  have hoverCharge (i : ι) (hi : i ∈ oversized) : cap - 2 * slack < b i := by
    have hn : ¬ isSmall i := (Finset.mem_filter.mp hi).2
    unfold isSmall at hn
    push Not at hn
    obtain ⟨a, ha, c, hc, hdiam⟩ := hn
    have hd := dist_le_subtree_length tree (d.privateTree_convex tree hUconv i) (hiFin i) ha hc
    change dist a c ≤ L i at hd
    linarith [d.stemLength_le i]
  have hsumPart : (∑ i ∈ oversized, b i) ≤ ∑ i, b i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hb i)
  have hcount : (oversized.card : ℝ) ≤ B / (cap - 2 * slack) := by
    apply (le_div_iff₀ hR).mpr
    calc
      _ = ∑ _i ∈ oversized, (cap - 2 * slack) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ oversized, b i := Finset.sum_le_sum fun i hi ↦ (hoverCharge i hi).le
      _ ≤ _ := hsumPart.trans hbsum
  change ∃ I : Finset ι, _ ∧ (I.card : ℝ) ≤ B / (cap - 2 * slack) ∧
    (μ (d.centralWithOversized tree T I)).toReal ≤ (μ d.connector).toReal + B + cap * B / (cap - 2 * slack)
  refine ⟨oversized, ?_, hcount, ?_⟩
  · intro i hi a ha c hc
    have hs : isSmall i := by
      by_contra ht
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    exact hs a (hmono i ha) c (hmono i hc)
  · let CT := d.connectorWithGrafts tree T
    let CU := d.connectorWithGrafts tree U
    have hCmono : CT ⊆ CU := fun _ hz ↦ ⟨hTU hz.1, hz.2⟩
    have hCfin : μ CU ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono fun _ hz ↦ hz.1)
    have hTfin : μ T ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hTU)
    have hCbound : (μ CT).toReal ≤ (μ CU).toReal := ENNReal.toReal_mono hCfin (measure_mono hCmono)
    have hcentral : (μ CU).toReal + (∑ i, b i) = (μ d.connector).toReal + B := by
      have hUlen := d.ambient_length_add_privateTrees tree hU hF hfin hsep
      have hFlen := d.connector_length_add_stems tree hsep
      rw [hBdiff]
      simp only [b, Finset.sum_sub_distrib]
      change (μ U).toReal = (μ CU).toReal + ∑ i, L i at hUlen
      linarith
    have hsumLen : (∑ i : ↥oversized, (μ (d.privateTree tree T i)).toReal) ≤
        (oversized.card : ℝ) * cap + ∑ i ∈ oversized, b i := by
      calc
        _ ≤ ∑ i : ↥oversized, L i := Finset.sum_le_sum fun i _ ↦
          ENNReal.toReal_mono (hiFin i) (measure_mono (hmono i))
        _ = ∑ i ∈ oversized, L i := by rw [← Finset.sum_attach oversized, Finset.attach_eq_univ]
        _ ≤ ∑ i ∈ oversized, (cap + b i) := Finset.sum_le_sum fun i _ ↦ by
          dsimp [b]; linarith [d.stemLength_le i]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcap : 0 ≤ cap := by linarith
    have hcount' : (oversized.card : ℝ) * cap ≤ cap * B / (cap - 2 * slack) := by
      calc
        _ = cap * oversized.card := by ring
        _ ≤ cap * (B / (cap - 2 * slack)) := mul_le_mul_of_nonneg_left hcount hcap
        _ = _ := by ring
    have hgLen := d.centralWithOversized_length_le tree hTfin oversized
    change (μ (d.centralWithOversized tree T oversized)).toReal ≤ (μ CT).toReal +
      ∑ i : ↥oversized, (μ (d.privateTree tree T i)).toReal at hgLen
    linarith

/-- The central cover needs only the retained traces and all oversized indices.
Each exceptional set fits one radius `cap - slack`. The other private parts
are still covered as separate demands. -/
theorem exists_central_exceptional_assignment (tree : TreeMetric X) {T : Set X}
    (hT : IsCompact T) (hconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hfin : RealTree.lengthMeasure X T ≠ ⊤) (sites : ∀ i, d.site i ∈ T)
    (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j)) (oversized : Finset ι)
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hwCap : ∀ i, dist (d.site i) (w i) ≤ cap)
    (hheight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {slack η : ℝ} (hslack : 0 ≤ slack) (hη : 0 < η) (hηCap : η ≤ cap - 4 * slack)
    (hsmall : ∀ i ∉ oversized, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i,
      dist a b ≤ 2 * (cap - slack))
    (orig : ι → X) (horig : ∀ i, orig i ∈ T) (hwi : ∀ i, w i ∈ closedBall (orig i) (cap - 2 * slack))
    (hcover : ∀ z ∈ T, ∃ i, z ∈ closedBall (orig i) (cap - 2 * slack)) :
    ∃ (E : Finset ι) (assigned : ι → Set X), oversized ⊆ E ∧
      (E.card : ℝ) ≤ oversized.card + 1 + 2 * (RealTree.lengthMeasure X
        (d.centralWithOversized tree T oversized)).toReal / η ∧
      (∀ i ∈ E, assigned i ⊆ T) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (cap - slack)) ∧
      T ⊆ (⋃ i : ↥E, assigned i) ∪ ⋃ i : {i // i ∉ E}, d.privateTree tree T i.val := by
  classical
  let G := d.centralWithOversized tree T oversized
  let r₀ := cap - 2 * slack
  have hg := d.centralWithOversized_subset tree T oversized
  obtain ⟨hgComp, hgConv⟩ := d.centralWithOversized_compact_convex tree hT hconv sites oversized
  have hgFin : RealTree.lengthMeasure X G ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hg)
  have hshift (i : ι) := d.exists_adjusted_central_trace tree hconv sites hsep oversized
    w hw hwCap i (horig i) hslack (hwi i)
  choose c hc p hp r hr hnewMark htrace hexpand using hshift
  have htraceCover (z : X) (hz : z ∈ G) : ∃ i ∈ (Finset.univ : Finset ι), z ∈ closedBall (p i) (r i) := by
    obtain ⟨i, hi⟩ := hcover z (hg hz)
    have hnew := hexpand i ⟨hz, hi⟩
    rw [htrace i] at hnew
    exact ⟨i, Finset.mem_univ _, hnew.2⟩
  obtain ⟨B, _, hBcov, hBcard⟩ := exists_small_ball_subcover tree hgComp hgConv hgFin
    Finset.univ p r hη (fun i _ ↦ hp i) (fun i _ ↦ hηCap.trans (hr i).1) htraceCover
  let E := B ∪ oversized
  let trace (i : ι) := if i ∈ B then G ∩ closedBall (c i) r₀ else (∅ : Set X)
  let assigned (i : ι) := trace i ∪ if i ∈ oversized then ∅ else d.privateTree tree T i
  have htraceSub (i : ι) : trace i ⊆ G ∩ closedBall (c i) r₀ := by
    by_cases hi : i ∈ B
    · simp [trace, hi]
    · simp [trace, hi]
  refine ⟨E, assigned, Finset.subset_union_right, ?_, ?_, ?_, ?_⟩
  · have hu : (E.card : ℝ) ≤ B.card + oversized.card := by exact_mod_cast Finset.card_union_le B oversized
    linarith
  · intro i _ z hz
    rcases hz with hz | hz
    · exact hg (htraceSub i hz).1
    · by_cases hi : i ∈ oversized
      · simp [hi] at hz
      · exact (show z ∈ d.privateTree tree T i by simpa [hi] using hz).1
  · intro i _ a ha b hb
    by_cases hi : i ∈ oversized
    · have ha' : a ∈ trace i := by simpa [assigned, hi] using ha
      have hb' : b ∈ trace i := by simpa [assigned, hi] using hb
      linarith [dist_triangle_right a b (c i), mem_closedBall.mp (htraceSub i ha').2,
        mem_closedBall.mp (htraceSub i hb').2]
    · have hsub : assigned i ⊆ (G ∩ closedBall (c i) r₀) ∪ d.privateTree tree T i := by
        simpa [assigned, hi] using union_subset_union (htraceSub i)
          (Subset.rfl : d.privateTree tree T i ⊆ _)
      exact d.pairwise_dist_le_trace_union_private tree sites hsep hi (hw i) (hc i) hslack
        (hnewMark i) (hwCap i) (hheight i) (hsmall i hi) a (hsub ha) b (hsub hb)
  · have hdone {z : X} (hz : z ∈ G) : z ∈ ⋃ i : ↥E, assigned i := by
      obtain ⟨i, hi, hic⟩ := hBcov z hz
      have hball : z ∈ G ∩ closedBall (c i) r₀ := (htrace i).symm ▸ ⟨hz, hic⟩
      have hti : z ∈ trace i := by simpa [trace, hi] using hball
      exact mem_iUnion.mpr ⟨⟨i, Finset.mem_union_left _ hi⟩, Or.inl hti⟩
    intro z hz
    rw [d.ambient_eq_connectorWithGrafts_union_privateTrees tree (ambient := T) hsep] at hz
    rcases hz with hz | hz
    · exact Or.inl (hdone (Or.inl hz))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      by_cases he : i ∈ E
      · by_cases ho : i ∈ oversized
        · exact Or.inl (hdone (Or.inr (mem_iUnion.mpr ⟨⟨i, ho⟩, hi⟩)))
        · exact Or.inl (mem_iUnion.mpr ⟨⟨i, he⟩, Or.inr (by simpa [ho] using hi)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩)

/-- The §7.3 length estimates leave at most `100 * H` exceptional sites.
All other private parts retain the small diameter bound. -/
theorem exists_central_exceptional_assignment_of_length_budget (tree : TreeMetric X) {T U : Set X}
    (hT : IsCompact T) (hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hTU : T ⊆ U) (hU : IsCompact U) (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤) (hF : indexedTreeSpan mark ⊆ U)
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * cap < dist (mark i) (mark j))
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hwCap : ∀ i, dist (d.site i) (w i) ≤ cap)
    (hheight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {k H : ℕ} (hk : 0 < k) (hH : 1 ≤ H) {slack Δ : ℝ} (hslack : 0 ≤ slack)
    (hCap : (k : ℝ) / 2 ≤ cap - 4 * slack) (hΔ : Δ ≤ 3 * (H : ℝ) * (k : ℝ))
    (hcentral : (RealTree.lengthMeasure X d.connector).toReal +
      2 * (RealTree.lengthMeasure X (U \ indexedTreeSpan mark)).toReal ≤ 2 * Δ)
    (orig : ι → X) (horig : ∀ i, orig i ∈ T) (hwi : ∀ i, w i ∈ closedBall (orig i) (cap - 2 * slack))
    (hcover : ∀ z ∈ T, ∃ i, z ∈ closedBall (orig i) (cap - 2 * slack)) :
    ∃ (E : Finset ι) (assigned : ι → Set X), E.card ≤ 100 * H ∧
      (E.card : ℝ) ≤ 1 + 14 * Δ / (k : ℝ) ∧
      (∀ i ∈ E, assigned i ⊆ T) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (cap - slack)) ∧
      (∀ i ∉ E, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i, dist a b ≤ 2 * (cap - slack)) ∧
      T ⊆ (⋃ i : ↥E, assigned i) ∪ ⋃ i : {i // i ∉ E}, d.privateTree tree T i.val := by
  let μ := RealTree.lengthMeasure X
  let B := (μ (U \ indexedTreeSpan mark)).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hη : 0 < (k : ℝ) / 2 := by positivity
  have hR : 0 < cap - 2 * slack := by linarith
  have hTfin : μ T ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hTU)
  have hBΔ : B ≤ Δ := by
    change (μ d.connector).toReal + 2 * B ≤ 2 * Δ at hcentral
    linarith [show 0 ≤ (μ d.connector).toReal from ENNReal.toReal_nonneg]
  obtain ⟨oversized, hsmall, hbad, hGbound⟩ := d.exists_oversized_private_budget tree
    hTU hU hUconv hfin hF hsep hslack hR
  obtain ⟨E, assigned, hlarge, hnum, hsets, hdiam, hcov⟩ := d.exists_central_exceptional_assignment tree
    hT hTconv hTfin sites hsep oversized w hw hwCap hheight hslack hη hCap hsmall orig horig hwi hcover
  let g := (μ (d.centralWithOversized tree T oversized)).toReal
  have hCap2 : cap ≤ 2 * (cap - 2 * slack) := by linarith
  have hdiv : cap * B / (cap - 2 * slack) ≤ 2 * B := by
    apply (div_le_iff₀ hR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hCap2 hB]
  have hg : g ≤ 3 * Δ := by
    change g ≤ (μ d.connector).toReal + B + cap * B / (cap - 2 * slack) at hGbound
    linarith
  have hOversized : (oversized.card : ℝ) ≤ 2 * Δ / (k : ℝ) := by
    calc
      _ ≤ B / (cap - 2 * slack) := hbad
      _ ≤ B / ((k : ℝ) / 2) := div_le_div_of_nonneg_left hB hη (by linarith)
      _ = 2 * B / (k : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hkR.le
  have hgDiv : 2 * g / ((k : ℝ) / 2) ≤ 12 * Δ / (k : ℝ) := by
    rw [show 2 * g / ((k : ℝ) / 2) = 4 * g / (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hkR.le
  have hΔdiv : 14 * Δ / (k : ℝ) ≤ 42 * (H : ℝ) := by
    apply (div_le_iff₀ hkR).mpr
    linarith
  have he : (E.card : ℝ) ≤ 1 + 14 * Δ / (k : ℝ) := by
    change (E.card : ℝ) ≤ oversized.card + 1 + 2 * g / ((k : ℝ) / 2) at hnum
    have hsum : 2 * Δ / (k : ℝ) + 12 * Δ / (k : ℝ) = 14 * Δ / (k : ℝ) := by ring
    linarith
  have hnum' : (E.card : ℝ) ≤ 100 * (H : ℝ) := by linarith
  refine ⟨E, assigned, by exact_mod_cast hnum', he, hsets, hdiam, ?_, hcov⟩
  exact fun i hi ↦ hsmall i (fun ho ↦ hi (hlarge ho))

end CappedTerminalSites

end Burning
