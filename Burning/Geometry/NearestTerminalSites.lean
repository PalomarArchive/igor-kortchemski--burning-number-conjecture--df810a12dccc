module

public import Burning.SeparatedCase
public import Burning.Geometry.SiteNetAvoidance
public import Burning.Geometry.ManyCentralCover

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] {mark : ι → X} {R : ℝ}

namespace CappedTerminalSites

variable (d : CappedTerminalSites mark R)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem site_dir_not_both_meet_segment (tree : TreeMetric X)
    {p q a l r : X} (hsite : a ∈ segment p q → a = p ∨ a = q)
    (hBetween : a ∈ segment l r) (hr : r ≠ a) :
    (segment a l \ {a}) ∩ segment p q = ∅ ∨
      (segment a r \ {a}) ∩ segment p q = ∅ := by
  by_contra! h
  obtain ⟨x, ⟨hxl, hxa⟩, hx⟩ := h.1
  obtain ⟨y, ⟨hyr, hya⟩, hy⟩ := h.2
  have hDir : openTreeDirection a x ≠ openTreeDirection a y := by
    rw [← openTreeDirection_eq_of_mem_segment tree.1 hxl hxa,
      ← openTreeDirection_eq_of_mem_segment tree.1 hyr hya]
    exact openTreeDirection_ne_of_opposite hBetween hr
  have hOpp : a ∈ segment x y := by
    have hPos : ¬0 < gromovProduct a x y := by
      exact fun h => hDir (treeDirection_eq_of_mem tree.1 h)
    rw [gromovProduct_eq] at hPos
    exact mem_segment_iff.mpr (le_antisymm (by linarith only [not_lt.mp hPos, dist_comm x a])
      (dist_triangle _ _ _))
  have ha := segment_subset_of_endpoints_in_segment tree hx hy hOpp
  rcases hsite ha with h | h
  · subst p
    exact hDir ((openTreeDirection_eq_of_mem_segment tree.1 hx hxa).symm.trans
      (openTreeDirection_eq_of_mem_segment tree.1 hy hya))
  · subst q
    rw [RealTree.segment_comm] at hx hy
    exact hDir ((openTreeDirection_eq_of_mem_segment tree.1 hx hxa).symm.trans
      (openTreeDirection_eq_of_mem_segment tree.1 hy hya))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_site_prong_away_from_segment (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {p q : X} (i : ι) (hsite : d.site i ∈ segment p q → d.site i = p ∨ d.site i = q) :
    ∃ a : X, dist (d.site i) a = R - d.stemLength i ∧
      segment (d.site i) a ⊆ d.connector ∩ closedBall (d.site i) (R - d.stemLength i) ∧
      Disjoint (segment (d.site i) a \ {d.site i}) (segment p q) := by
  let z := R - d.stemLength i
  have hz : 0 ≤ z := sub_nonneg.mpr (d.stemLength_le i)
  by_cases h : 0 < z
  · obtain ⟨j, k, hji, hki, _, hBetween⟩ :=
      d.short_site_between_other_sites tree hsep i (by dsimp only [z] at h; linarith)
    have hFar (l : ι) (hne : l ≠ i) : z < dist (d.site i) (d.site l) := by
      have hh := d.site_distance_gt_deficits tree hsep hne.symm
      dsimp only [z]
      linarith [d.stemLength_le l]
    have hneK : d.site k ≠ d.site i := by
      intro he
      have := hFar k hki
      rw [he, dist_self] at this
      linarith
    have select (l : ι) (hl : l ≠ i)
        (hdis : (segment (d.site i) (d.site l) \ {d.site i}) ∩ segment p q = ∅) :
        ∃ a : X, dist (d.site i) a = z ∧
          segment (d.site i) a ⊆ d.connector ∩ closedBall (d.site i) z ∧
          Disjoint (segment (d.site i) a \ {d.site i}) (segment p q) := by
      obtain ⟨a, ha, hDist, _⟩ := exists_point_on_segment_at_dist tree hz (hFar l hl).le
      have hSeg : segment (d.site i) a ⊆ segment (d.site i) (d.site l) :=
        segment_subset_of_endpoints_in_segment tree (RealTree.left_mem_segment _ _) ha
      have hK := indexedTreeSpan_convex tree d.site _ (indexedTreeSpan_mark_mem d.site i)
        _ (indexedTreeSpan_mark_mem d.site l)
      have hBall : segment (d.site i) a ⊆ closedBall (d.site i) z :=
        segment_subset_closedBall tree.1 (mem_closedBall_self hz)
          (mem_closedBall.mpr (by rw [dist_comm, hDist]))
      exact ⟨a, hDist, subset_inter (hSeg.trans hK) hBall,
        (Set.disjoint_iff_inter_eq_empty.mpr hdis).mono_left (sdiff_subset_sdiff_left hSeg)⟩
    rcases site_dir_not_both_meet_segment tree hsite hBetween hneK with h | h
    · exact select j hji h
    · exact select k hki h
  · have hz' : z = 0 := le_antisymm (le_of_not_gt h) hz
    have hOnly {x : X} (hx : x ∈ segment (d.site i) (d.site i)) : x = d.site i := by
      have hd := mem_segment_iff.mp hx
      rw [dist_self, dist_comm (d.site i) x] at hd
      exact dist_eq_zero.mp (by linarith only [hd])
    refine ⟨d.site i, (dist_self _).trans hz'.symm, ?_, ?_⟩
    · intro x hx
      rw [hOnly hx]
      exact ⟨indexedTreeSpan_mark_mem d.site i, mem_closedBall_self hz⟩
    · exact Set.disjoint_left.mpr fun x hx _ => hx.2 (mem_singleton_iff.mpr (hOnly hx.1))

/-- A connector segment with no site in its interior leaves room for one
disjoint deficit-length prong at every site. -/
theorem connector_site_free_segment_length_le (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {p q : X} (hp : p ∈ d.connector) (hq : q ∈ d.connector)
    (hsite : ∀ i, d.site i ∈ segment p q → d.site i = p ∨ d.site i = q) :
    dist p q + ∑ i, (R - d.stemLength i) ≤ (RealTree.lengthMeasure X d.connector).toReal := by
  classical
  choose a ha hsub hdis using fun i => d.exists_site_prong_away_from_segment tree hsep i (hsite i)
  let μ := RealTree.lengthMeasure X
  let S (i : ι) := segment (d.site i) (a i) \ {d.site i}
  let path := segment p q
  have hSeg : path ⊆ d.connector := indexedTreeSpan_convex tree d.site _ hp _ hq
  have hKFin : μ d.connector ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree d.site
  have hS (i : ι) : S i ⊆ d.connector := sdiff_subset.trans ((hsub i).trans inter_subset_left)
  have hSMeas (i : ι) : MeasurableSet (S i) :=
    (RealTree.measurableSet_segment _ _).diff (measurableSet_singleton _)
  have hPwise : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hxB := mem_closedBall.mp (hsub i hxi.1).2
    have hxB' := mem_closedBall.mp (hsub j hxj.1).2
    have hsep' := d.site_distance_gt_deficits tree hsep hij
    linarith only [hxB, hxB', hsep', dist_triangle (d.site i) x (d.site j), dist_comm (d.site i) x]
  have hLen (i : ι) : μ (S i) = ENNReal.ofReal (R - d.stemLength i) := by
    have hNull : μ (segment (d.site i) (a i) \ S i) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (skeletal_length_singleton tree (d.site i))
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    rw [measure_eq_measure_of_null_sdiff sdiff_subset hNull,
      RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1), ha i]
  have hPathDis : Disjoint path (⋃ i, S i) :=
    disjoint_iUnion_right.mpr fun i => (hdis i).symm
  have hRaw := measure_mono (μ := μ) (union_subset hSeg (iUnion_subset hS))
  rw [measure_union hPathDis (MeasurableSet.iUnion hSMeas),
    measure_iUnion hPwise hSMeas, tsum_fintype,
    RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1)] at hRaw
  simp only [hLen] at hRaw
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (d.stemLength_le i)),
    ← ENNReal.ofReal_add dist_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (d.stemLength_le i))] at hRaw
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (hRaw.trans_eq (ENNReal.ofReal_toReal hKFin).symm)

/-- Every point of the connector is within half of its length net of one
copy of the total site deficit, measured from a nearest site. -/
theorem exists_site_dist_le_connector_net_length (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {x : X} (hx : x ∈ d.connector) :
    ∃ i, dist x (d.site i) ≤ ((RealTree.lengthMeasure X d.connector).toReal -
        ∑ i, (R - d.stemLength i)) / 2 := by
  classical
  let Z := ∑ i, (R - d.stemLength i)
  let L := (RealTree.lengthMeasure X d.connector).toReal - Z
  by_cases h : ∃ i, x = d.site i
  · obtain ⟨i, rfl⟩ := h
    have hL : 0 ≤ L := by
      have h := d.connector_site_free_segment_length_le tree hsep hx hx (fun j hj => ?_)
      · dsimp only [L, Z]
        linarith only [h, dist_self (d.site i)]
      · have hDist := mem_segment_iff.mp hj
        rw [dist_self, dist_comm (d.site i) (d.site j)] at hDist
        exact Or.inl (dist_eq_zero.mp (by linarith only [hDist]))
    refine ⟨i, ?_⟩
    change dist (d.site i) (d.site i) ≤ L / 2
    rw [dist_self]
    linarith only [hL]
  obtain ⟨l, r, hBetween⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
  have nearestAlong (j : ι) : ∃ i, d.site i ∈ segment x (d.site j) ∧
      ∀ k, d.site k ∈ segment x (d.site j) → dist x (d.site i) ≤ dist x (d.site k) := by
    let candidates := Finset.univ.filter (fun i => d.site i ∈ segment x (d.site j))
    obtain ⟨i, hi, hmin⟩ := candidates.exists_min_image (fun k => dist x (d.site k))
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, RealTree.right_mem_segment _ _⟩⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2, fun k hk =>
      hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
  obtain ⟨i, hi, hMinI⟩ := nearestAlong l
  obtain ⟨j, hj, hMinJ⟩ := nearestAlong r
  have hXIn : x ∈ segment (d.site i) (d.site j) := by
    apply mem_segment_iff.mpr (le_antisymm ?_ (dist_triangle _ _ _))
    have hTri₁ := dist_triangle (d.site l) (d.site i) (d.site r)
    have hTri₂ := dist_triangle (d.site i) (d.site j) (d.site r)
    linarith only [mem_segment_iff.mp hi, mem_segment_iff.mp hj, mem_segment_iff.mp hBetween,
      hTri₁, hTri₂, dist_comm (d.site i) x, dist_comm x (d.site l), dist_comm (d.site l) (d.site i)]
  have hNoSite (k : ι) (hk : d.site k ∈ segment (d.site i) (d.site j)) :
      d.site k = d.site i ∨ d.site k = d.site j := by
    rw [segment_eq_union_of_mem tree.1 hXIn] at hk
    rcases hk with hk | hk
    · left
      have hk' : d.site k ∈ segment x (d.site l) :=
        segment_subset_of_endpoints_in_segment tree hi (RealTree.left_mem_segment _ _) hk
      have hEq := mem_segment_iff.mp hk
      rw [dist_comm (d.site i) x, dist_comm (d.site k) x, dist_comm (d.site i) (d.site k)] at hEq
      have hNN : 0 ≤ dist (d.site k) (d.site i) := dist_nonneg
      exact dist_eq_zero.mp (by linarith only [hMinI k hk', hEq, hNN])
    · right
      have hk' : d.site k ∈ segment x (d.site r) :=
        segment_subset_of_endpoints_in_segment tree (RealTree.left_mem_segment _ _) hj hk
      have hNN : 0 ≤ dist (d.site k) (d.site j) := dist_nonneg
      exact dist_eq_zero.mp (by linarith only [hMinJ k hk', mem_segment_iff.mp hk, hNN])
  have hGap := d.connector_site_free_segment_length_le tree hsep
    (indexedTreeSpan_mark_mem d.site i) (indexedTreeSpan_mark_mem d.site j) hNoSite
  have hDist : dist x (d.site i) + dist x (d.site j) ≤ L := by
    dsimp only [L, Z]
    linarith only [hGap, mem_segment_iff.mp hXIn, dist_comm x (d.site i)]
  change ∃ i, dist x (d.site i) ≤ L / 2
  by_cases hi : dist x (d.site i) ≤ L / 2
  · exact ⟨i, hi⟩
  · exact ⟨j, by linarith only [hDist, lt_of_not_ge hi]⟩

variable [Nonempty ι]

/-- Every point of the connector and its direct grafts lies within
((\Delta+B)/2) of a site, with (B) the length off the original marked hull. -/
theorem exists_site_dist_le_of_central_grafts (tree : TreeMetric X) {ambient : Set X}
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {Δ : ℝ} (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    {x : X} (hx : x ∈ d.connectorWithGrafts tree ambient) :
    ∃ i, dist x (d.site i) ≤ (Δ + ((RealTree.lengthMeasure X ambient).toReal -
      (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal)) / 2 := by
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan mark
  let C := d.connectorWithGrafts tree ambient
  let K := d.connector
  let B := (μ ambient).toReal - (μ F).toReal
  let Z := ∑ i, (R - d.stemLength i)
  have hKC : K ⊆ C := by
    intro p hp
    have hf := d.connector_subset tree hp
    refine ⟨hF hf, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hf]
  have hOffSub : C \ K ⊆ ambient \ F := by
    intro p hp
    refine ⟨hp.1.1, fun h => ?_⟩
    have hk := hp.1.2
    rw [markedTreeProjection_eq_of_mem tree mark h] at hk
    exact hp.2 hk
  have hOffEq : (μ (ambient \ F)).toReal = B :=
    measureReal_diff_eq_sub_of_subset hF (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet hfinite
  have hOffFin : μ (ambient \ F) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  have hB : 0 ≤ B := by rw [← hOffEq]; exact ENNReal.toReal_nonneg
  have hOff : μ (C \ K) ≤ ENNReal.ofReal B := by
    rw [← hOffEq, ENNReal.ofReal_toReal hOffFin]
    exact measure_mono hOffSub
  have hComp : IsCompact K := indexedTreeSpan_isCompact tree d.site
  have hNe : K.Nonempty := indexedTreeSpan_nonempty d.site
  have hConv := indexedTreeSpan_convex tree d.site
  let p := treeProjection tree hComp hNe hConv x
  have hp : p ∈ K := treeProjection_mem tree hComp hNe hConv x
  have hDepth : dist x p ≤ B :=
    projection_distance_le_off_length tree hKC (d.connectorWithGrafts_convex tree hA)
      hComp hNe hConv hx hB hOff
  obtain ⟨i, hi⟩ := d.exists_site_dist_le_connector_net_length tree hsep hp
  have hLen := d.connector_length_add_stems tree hsep
  have hZ : Z = (Fintype.card ι : ℝ) * R - ∑ i, d.stemLength i := by
    simp [Z, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hGap : (μ K).toReal - Z ≤ Δ - B := by
    dsimp only [μ, K, B, F] at *
    linarith only [hbudget, hLen, hZ]
  have hi : dist p (d.site i) ≤ ((μ K).toReal - Z) / 2 := hi
  exact ⟨i, by change dist x (d.site i) ≤ (Δ + B) / 2
               linarith only [hDepth, hi, hGap, dist_triangle x p (d.site i)]⟩

omit [Nonempty ι] in
/-- Choose representatives from any specified indices. Every specified site
is within the net radius of a representative, and the number of representatives
is controlled by the length of the connector. -/
theorem exists_site_representatives (tree : TreeMetric X) (indices : Finset ι)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {a : ℝ} (ha : 0 < a) :
    ∃ D ⊆ indices, (∀ i ∈ indices, ∃ j ∈ D, dist (d.site i) (d.site j) ≤ a) ∧
      (D.card : ℝ) ≤ max 1 (2 * (RealTree.lengthMeasure X d.connector).toReal / a) := by
  classical
  let μ := RealTree.lengthMeasure X
  let K := d.connector
  let sites := indices.image d.site
  have hK : μ K ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree d.site
  have hSites : (sites : Set X) ⊆ K := by
    rintro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact indexedTreeSpan_mark_mem d.site i
  obtain ⟨net, hsub, hnet, hCard⟩ := exists_site_net_of_length_sdiff tree
    (empty_subset K) (indexedTreeSpan_convex tree d.site) sites hSites ha ENNReal.toReal_nonneg
    (fun _ _ _ h => h.elim)
    (by rw [sdiff_empty, ENNReal.ofReal_toReal hK])
  let D := indices.filter fun i => d.site i ∈ net
  have hImage : D.image d.site = net := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hi).2
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsub hy)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hy⟩)
  have hInjective : Function.Injective d.site := by
    intro i j he
    by_contra hn
    have h := d.site_distance_gt_deficits tree hsep hn
    rw [he, dist_self] at h
    linarith only [h, d.stemLength_le i, d.stemLength_le j]
  refine ⟨D, Finset.filter_subset _ _, fun i hi => ?_, ?_⟩
  · obtain ⟨s, hs, hd⟩ := hnet _ (Finset.mem_image_of_mem _ hi)
    rw [← hImage] at hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨j, hj, (dist_comm _ _).trans_le hd⟩
  · simpa only [← hImage, Finset.card_image_of_injective _ hInjective] using hCard

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem exists_ball_in_subtree_of_dist_bound (tree : TreeMetric X) {T S : Set X}
    (hT : IsCompact T) (hConv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hSub : S ⊆ T) (hNe : S.Nonempty) {r : ℝ} (hDiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * r) :
    ∃ c ∈ T, S ⊆ closedBall c r := by
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let A : Set T := {x | x.val ∈ S}
  obtain ⟨x, hx⟩ := hNe
  have hA : A.Nonempty := ⟨⟨x, hSub hx⟩, hx⟩
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le (treeMetric_subtype tree hConv) hA
    (fun x hx y hy => hDiam x.val hx y.val hy)
  refine ⟨c.val, c.property, fun x hx => ?_⟩
  have h : (⟨x, hSub hx⟩ : T) ∈ closedBall c (2 * r / 2) := hc hx
  rw [show 2 * r / 2 = r by ring] at h
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
/-- The largest ball in the close-pair case covers both original private
trees and all directly attached points assigned to their sites. -/
theorem exists_close_pair_central_ball (tree : TreeMetric X) {T : Set X}
    (hT : IsCompact T) (hConv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (sites : ∀ i, d.site i ∈ T)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (group : Finset ι) (hGroup : group.Nonempty)
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hHeight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    (hWithin : ∀ i ∈ group, ∀ z ∈ d.privateTree tree T i,
      ∀ y ∈ d.privateTree tree T i, dist z y ≤ 2 * R)
    (hBetween : ∀ i ∈ group, ∀ j ∈ group, i ≠ j → dist (w i) (w j) ≤ 2 * R)
    {L₀ tipBound : ℝ} (hTipBound : 0 ≤ tipBound)
    (hOffsets : ∀ i ∈ group, 0 ≤ d.stemLength i - dist (d.site i) (w i) ∧
      d.stemLength i - dist (d.site i) (w i) ≤ tipBound)
    (hMargin : ∀ i ∈ group, L₀ + (R - d.stemLength i) + 2 * tipBound ≤ R)
    (hCentral : ∀ x ∈ d.connectorWithGrafts tree T,
      ∀ y ∈ d.connectorWithGrafts tree T, dist x y ≤ 2 * R) :
    let N := {z ∈ d.connectorWithGrafts tree T | ∃ i ∈ group, dist z (d.site i) ≤ L₀}
    let P := ⋃ i : ↥group, d.privateTree tree T i
    ∃ c ∈ T, N ∪ P ⊆ closedBall c R := by
  let N := {z ∈ d.connectorWithGrafts tree T | ∃ i ∈ group, dist z (d.site i) ≤ L₀}
  let P := ⋃ i : ↥group, d.privateTree tree T i
  obtain ⟨i₀, hi₀⟩ := hGroup
  have hS : N ∪ P ⊆ T := by
    rintro z (hz | hz)
    · exact hz.1.1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hi.1
  have hNe : (N ∪ P).Nonempty :=
    ⟨d.site i₀, Or.inr (mem_iUnion_of_mem ⟨i₀, hi₀⟩ (d.site_mem_original_private tree sites i₀))⟩
  have hCross (x : X) (hx : x ∈ N) (y : X) (hy : y ∈ P) : dist x y ≤ 2 * R := by
    obtain ⟨i, hi, hxi⟩ := hx.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hDepth : dist (d.site j) y ≤ d.stemLength j := by
      linarith only [hHeight _ _ hj, (hOffsets j j.property).1]
    by_cases h : i = j.val
    · subst i
      linarith only [hxi, hDepth, hMargin j j.property, d.stemLength_le j, hTipBound,
        dist_triangle x (d.site j) y]
    · have hSiteDist : dist (d.site i) (d.site j) ≤
          2 * R - d.stemLength i - d.stemLength j + 2 * tipBound := by
        have hPair := d.dist_between_privateTrees tree hSep h (hw i) (hw j)
        linarith only [hPair, hBetween i hi j j.property h, (hOffsets i hi).2,
          (hOffsets j j.property).2, dist_comm (w i) (d.site i)]
      linarith only [hxi, hDepth, hSiteDist, hMargin i hi,
        dist_triangle x (d.site i) y, dist_triangle (d.site i) (d.site j) y]
  refine exists_ball_in_subtree_of_dist_bound tree hT hConv hS hNe ?_
  rintro x (hx | hx) y (hy | hy)
  · exact hCentral x hx.1 y hy.1
  · exact hCross x hx y hy
  · rw [dist_comm]; exact hCross y hy x hx
  · exact d.pairwise_dist_le_group_original_private tree hSep group w hw hHeight hWithin hBetween x hx y hy

omit [MeasurableSpace X] [BorelSpace X] in
/-- A representative can cover its own private tree and all central points
assigned to sites within the stated reach of it. -/
theorem exists_representative_central_ball (tree : TreeMetric X) {T : Set X}
    (hT : IsCompact T) (hConv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (sites : ∀ i, d.site i ∈ T) (i : ι) {radius reach : ℝ}
    (hWithin : ∀ x ∈ d.privateTree tree T i, ∀ y ∈ d.privateTree tree T i, dist x y ≤ 2 * radius)
    (hHeight : ∀ x ∈ d.privateTree tree T i, dist (d.site i) x ≤ R)
    (hReach : R + reach ≤ 2 * radius) (hSmall : reach ≤ radius) :
    ∃ c ∈ T, (d.connectorWithGrafts tree T ∩ closedBall (d.site i) reach) ∪
      d.privateTree tree T i ⊆ closedBall c radius := by
  let N := d.connectorWithGrafts tree T ∩ closedBall (d.site i) reach
  let P := d.privateTree tree T i
  have hS : N ∪ P ⊆ T := by rintro x (hx | hx); exacts [hx.1.1, hx.1]
  have hNe : (N ∪ P).Nonempty := ⟨d.site i, Or.inr (d.site_mem_original_private tree sites i)⟩
  have hCross (x : X) (hx : x ∈ N) (y : X) (hy : y ∈ P) : dist x y ≤ 2 * radius :=
    (dist_triangle x (d.site i) y).trans ((add_le_add (mem_closedBall.mp hx.2) (hHeight y hy)).trans
      (by linarith only [hReach]))
  refine exists_ball_in_subtree_of_dist_bound tree hT hConv hS hNe ?_
  rintro x (hx | hx) y (hy | hy)
  · exact (dist_triangle_right x y (d.site i)).trans (by
      linarith only [mem_closedBall.mp hx.2, mem_closedBall.mp hy.2, hSmall])
  · exact hCross x hx y hy
  · rw [dist_comm]; exact hCross y hy x hx
  · exact hWithin x hx y hy

/-- Allocate the largest radius to a close group and one large radius to
each representative of the other sites. Every remaining demand is a single
original private tree. -/
theorem exists_close_group_representative_cover (tree : TreeMetric X) {T : Set X}
    (hT : IsCompact T) (hConv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (sites : ∀ i, d.site i ∈ T)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (group : Finset ι) (hGroup : group.Nonempty)
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hHeight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    (hBetween : ∀ i ∈ group, ∀ j ∈ group, i ≠ j → dist (w i) (w j) ≤ 2 * R)
    {L₀ tipBound a S : ℝ} (hTipBound : 0 ≤ tipBound) (ha : 0 < a) (hS : 0 ≤ S)
    (hOffsets : ∀ i, 0 ≤ d.stemLength i - dist (d.site i) (w i) ∧
      d.stemLength i - dist (d.site i) (w i) ≤ tipBound)
    (hMargin : ∀ i ∈ group, L₀ + (R - d.stemLength i) + 2 * tipBound ≤ R)
    (hReach : L₀ + a ≤ R - 2 * S)
    (hWithin : ∀ i, ∀ x ∈ d.privateTree tree T i, ∀ y ∈ d.privateTree tree T i,
      dist x y ≤ 2 * (R - S))
    (hCentral : ∀ x ∈ d.connectorWithGrafts tree T,
      ∀ y ∈ d.connectorWithGrafts tree T, dist x y ≤ 2 * R)
    (hNear : ∀ x ∈ d.connectorWithGrafts tree T, ∃ i, dist x (d.site i) ≤ L₀) :
    ∃ D ⊆ groupᶜ, (D.card : ℝ) ≤ max 1 (2 * (RealTree.lengthMeasure X d.connector).toReal / a) ∧
      ∃ c ∈ T, ∃ rep : D → T,
        (T ⊆ (closedBall c R ∪ ⋃ i : D, closedBall (rep i).val (R - S)) ∪
          ⋃ i : {i : ι // i ∉ group ∪ D}, d.privateTree tree T i) ∧
        (∀ i ∈ group, d.privateTree tree T i ⊆ closedBall c R) := by
  obtain ⟨D, hDsub, hDnet, hDcard⟩ := d.exists_site_representatives tree groupᶜ hSep ha
  obtain ⟨c, hc, hPairCover⟩ := d.exists_close_pair_central_ball tree hT hConv sites hSep group hGroup
    w hw hHeight (fun i _ x hx y hy => (hWithin i x hx y hy).trans (by linarith only [hS]))
    hBetween hTipBound (fun i _ => hOffsets i) hMargin hCentral
  have hReps (i : D) : ∃ c : T, (d.connectorWithGrafts tree T ∩ closedBall (d.site i) (L₀ + a)) ∪
      d.privateTree tree T i ⊆ closedBall c.val (R - S) := by
    have hDepth (z : X) (hz : z ∈ d.privateTree tree T i) : dist (d.site i) z ≤ R := by
      linarith only [hHeight i z hz, (hOffsets i).1, d.stemLength_le i]
    obtain ⟨p, hp, hCover⟩ := d.exists_representative_central_ball tree hT hConv sites i
      (radius := R - S) (reach := L₀ + a) (hWithin i) hDepth
      (by linarith only [hReach]) (by linarith only [hReach, hS])
    exact ⟨⟨p, hp⟩, hCover⟩
  choose rep hRepCover using hReps
  refine ⟨D, hDsub, hDcard, c, hc, rep, ?_, fun i hi z hz =>
    hPairCover (Or.inr (mem_iUnion_of_mem ⟨i, hi⟩ hz))⟩
  intro z hz
  rw [d.ambient_eq_connectorWithGrafts_union_privateTrees tree (ambient := T) hSep] at hz
  rcases hz with hz | hz
  · obtain ⟨i, hi⟩ := hNear z hz
    by_cases h : i ∈ group
    · exact Or.inl (Or.inl (hPairCover (Or.inl ⟨hz, i, h, hi⟩)))
    · obtain ⟨j, hj, hjdist⟩ := hDnet i (Finset.mem_compl.mpr h)
      have hNearRep : z ∈ closedBall (d.site j) (L₀ + a) :=
        mem_closedBall.mpr ((dist_triangle z (d.site i) (d.site j)).trans (add_le_add hi hjdist))
      exact Or.inl (Or.inr (mem_iUnion_of_mem ⟨j, hj⟩ (hRepCover ⟨j, hj⟩ (Or.inl ⟨hz, hNearRep⟩))))
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hg : i ∈ group
    · exact Or.inl (Or.inl (hPairCover (Or.inr (mem_iUnion_of_mem ⟨i, hg⟩ hi))))
    · by_cases hD : i ∈ D
      · exact Or.inl (Or.inr (mem_iUnion_of_mem ⟨i, hD⟩ (hRepCover ⟨i, hD⟩ (Or.inr hi))))
      · exact Or.inr (mem_iUnion_of_mem ⟨i, by simp [hg, hD]⟩ hi)

/-- In the close-pair case of §7.5 with (M=A=0), the largest ball
covers the pair and fewer than ten representatives suffice for the
remaining central points. -/
theorem exists_close_pair_exceptional_cover_at_packing_scale (tree : TreeMetric X) {T U : Set X}
    (hT : IsCompact T) (hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hTU : T ⊆ U) (hF : indexedTreeSpan mark ⊆ U)
    (hUfin : RealTree.lengthMeasure X U ≠ ⊤)
    (sites : ∀ i, d.site i ∈ T)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hHeight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {k H : ℕ} (hH : 1 ≤ H) (hBig : 10^12 * H ≤ k) (hR : R = (k : ℝ) - 1 / 2)
    {Δ : ℝ} (hΔ : Δ ≤ (505 / 1000 : ℝ) * k)
    (hBudget : (RealTree.lengthMeasure X U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hOffsets : ∀ i, 0 ≤ d.stemLength i - dist (d.site i) (w i) ∧
      d.stemLength i - dist (d.site i) (w i) ≤ (12000 : ℝ) * H)
    {i j : ι} (hij : i ≠ j) (hPair : dist (w i) (w j) ≤ 2 * R) :
    ∃ (D : Finset ι), D ⊆ ({i, j} : Finset ι)ᶜ ∧ D.card < 10 ∧
      ∃ c ∈ T, ∃ rep : D → T,
        (T ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - (2000 : ℝ) * H)) ∪
          ⋃ l : {l : ι // l ∉ ({i, j} : Finset ι) ∪ D}, d.privateTree tree T l) ∧
        (∀ l ∈ ({i, j} : Finset ι), d.privateTree tree T l ⊆ closedBall c R) ∧
        (∀ l x, x ∈ d.privateTree tree T l → ∀ y, y ∈ d.privateTree tree T l →
          dist x y ≤ 2 * (R - (2000 : ℝ) * H)) := by
  let : Nontrivial ι := ⟨⟨i, j, hij⟩⟩
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan mark
  let K := d.connector
  let C := d.connectorWithGrafts tree U
  let B := (μ U).toReal - (μ F).toReal
  let Z := ∑ i, (R - d.stemLength i)
  let L₀ := (Δ + B) / 2
  let a := (k : ℝ) / 4
  let S := (2000 : ℝ) * H
  let tipBound := (12000 : ℝ) * H
  let group : Finset ι := {i, j}
  have hHN : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRealBig : (10 ^ 12 : ℝ) * H ≤ k := by exact_mod_cast hBig
  have hk : (10 ^ 12 : ℝ) ≤ k := by linarith only [hRealBig, hHN]
  have ha : 0 < a := by dsimp only [a]; linarith only [hk]
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hTip : 0 ≤ tipBound := by dsimp only [tipBound]; positivity
  have hKa : K ⊆ C := by
    intro p hp
    have hf := d.connector_subset tree hp
    refine ⟨hF hf, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hf]
  have hOffSub : C \ K ⊆ U \ F := by
    intro p hp
    refine ⟨hp.1.1, fun h => ?_⟩
    have hk := hp.1.2
    rw [markedTreeProjection_eq_of_mem tree mark h] at hk
    exact hp.2 hk
  have hOffFin : μ (U \ F) ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono sdiff_subset)
  have hOffEq : (μ (U \ F)).toReal = B :=
    measureReal_diff_eq_sub_of_subset hF (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet hUfin
  have hB : 0 ≤ B := by rw [← hOffEq]; exact ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun l _ => sub_nonneg.mpr (d.stemLength_le l)
  obtain ⟨_, _, hZB, hKB⟩ := d.terminal_sites_length_budget tree hF hUfin hSep hBudget
  have hZB : Z + B ≤ Δ := hZB
  have hKB : (μ K).toReal + 2 * B ≤ 2 * Δ := hKB
  have hBΔ : B ≤ Δ := by linarith only [hZB, hZ]
  have hKΔ : (μ K).toReal ≤ 2 * Δ := by linarith only [hKB, hB]
  have hPbound : R + B ≤ 2 * (R - S) := by
    dsimp only [S]
    linarith only [hBΔ, hΔ, hR, hRealBig, hk]
  have hReach : L₀ + a ≤ R - 2 * S := by
    dsimp only [L₀, a, S]
    linarith only [hBΔ, hΔ, hR, hRealBig, hk]
  have hMargin (l : ι) : L₀ + (R - d.stemLength l) + 2 * tipBound ≤ R := by
    have hzl : R - d.stemLength l ≤ Z :=
      Finset.single_le_sum (fun t _ => sub_nonneg.mpr (d.stemLength_le t)) (Finset.mem_univ _)
    dsimp only [L₀, tipBound]
    linarith only [hZB, hzl, hB, hΔ, hR, hRealBig, hk]
  have hBetween (l : ι) (hl : l ∈ group) (r : ι) (hr : r ∈ group) (hne : l ≠ r) :
      dist (w l) (w r) ≤ 2 * R := by
    have hl' : l = i ∨ l = j := by simpa [group] using hl
    have hr' : r = i ∨ r = j := by simpa [group] using hr
    rcases hl' with rfl | rfl <;> rcases hr' with rfl | rfl
    · exact (hne rfl).elim
    · exact hPair
    · exact (dist_comm _ _).trans_le hPair
    · exact (hne rfl).elim
  have hCentralFin : μ C ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono fun _ hx => hx.1)
  have hCLen : (μ C).toReal - (μ K).toReal ≤ B := by
    rw [← measureReal_diff_eq_sub_of_subset hKa
      (indexedTreeSpan_isCompact tree d.site).isClosed.measurableSet hCentralFin, ← hOffEq]
    exact ENNReal.toReal_mono hOffFin (measure_mono hOffSub)
  have hCentral (x : X) (hx : x ∈ d.connectorWithGrafts tree T)
      (y : X) (hy : y ∈ d.connectorWithGrafts tree T) : dist x y ≤ 2 * R := by
    have hSeg := d.connectorWithGrafts_convex tree hUconv x ⟨hTU hx.1, hx.2⟩ y ⟨hTU hy.1, hy.2⟩
    have h := measure_mono (μ := μ) hSeg
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1)] at h
    have hdist := (ENNReal.ofReal_le_iff_le_toReal hCentralFin).mp h
    linarith only [hdist, hCLen, hKB, hB, hΔ, hR, hk]
  have hWithin (l : ι) (x : X) (hx : x ∈ d.privateTree tree T l)
      (y : X) (hy : y ∈ d.privateTree tree T l) : dist x y ≤ 2 * (R - S) := by
    let P := d.privateTree tree U l
    have hPFin : μ P ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono fun _ h => h.1)
    have hSeg : segment x y ⊆ P := d.privateTree_convex tree hUconv l x ⟨hTU hx.1, hx.2⟩ y ⟨hTU hy.1, hy.2⟩
    have h := measure_mono (μ := μ) hSeg
    rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1)] at h
    have hdist := (ENNReal.ofReal_le_iff_le_toReal hPFin).mp h
    have hb' : (μ (P \ F)).toReal ≤ B := by
      rw [← hOffEq]
      exact ENNReal.toReal_mono hOffFin (measure_mono fun _ h => ⟨h.1.1, h.2⟩)
    linarith only [hdist, hb', d.privateTree_off_length tree hF hUfin l, d.stemLength_le l, hPbound]
  have hNear (x : X) (hx : x ∈ d.connectorWithGrafts tree T) : ∃ l, dist x (d.site l) ≤ L₀ :=
    d.exists_site_dist_le_of_central_grafts tree hUconv hF hUfin hSep hBudget ⟨hTU hx.1, hx.2⟩
  obtain ⟨D, hDsub, hDcard, c, hc, rep, hCover, hPairCover⟩ :=
    d.exists_close_group_representative_cover tree hT hTconv sites hSep group
      ⟨i, Finset.mem_insert_self _ _⟩ w hw hHeight hBetween hTip ha hS hOffsets
      (fun l _ => hMargin l) hReach hWithin hCentral hNear
  have hNetBound : 2 * (μ K).toReal / a < 10 := by
    apply (div_lt_iff₀ ha).mpr
    dsimp only [a]
    linarith only [hKΔ, hΔ, hk]
  have hDcard' : (D.card : ℝ) < 10 := hDcard.trans_lt (max_lt_iff.mpr ⟨by norm_num, hNetBound⟩)
  exact ⟨D, hDsub, by exact_mod_cast hDcard', c, hc, rep, hCover, hPairCover, hWithin⟩

/-- The close-pair exceptional cover at the original bounds. -/
theorem exists_close_pair_exceptional_cover (tree : TreeMetric X) {T U : Set X}
    (hT : IsCompact T) (hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hTU : T ⊆ U) (hF : indexedTreeSpan mark ⊆ U)
    (hUfin : RealTree.lengthMeasure X U ≠ ⊤)
    (sites : ∀ i, d.site i ∈ T)
    (hSep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hHeight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    {k H : ℕ} (hH : 1 ≤ H) (hBig : 10^30 * H ≤ k) (hR : R = (k : ℝ) - 1 / 2)
    {Δ : ℝ} (hΔ : Δ ≤ (501 / 1000 : ℝ) * k)
    (hBudget : (RealTree.lengthMeasure X U).toReal ≤ (Fintype.card ι : ℝ) * R + Δ)
    (hOffsets : ∀ i, 0 ≤ d.stemLength i - dist (d.site i) (w i) ∧
      d.stemLength i - dist (d.site i) (w i) ≤ (12000 : ℝ) * H)
    {i j : ι} (hij : i ≠ j) (hPair : dist (w i) (w j) ≤ 2 * R) :
    ∃ (D : Finset ι), D ⊆ ({i, j} : Finset ι)ᶜ ∧ D.card < 10 ∧
      ∃ c ∈ T, ∃ rep : D → T,
        (T ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - (2000 : ℝ) * H)) ∪
          ⋃ l : {l : ι // l ∉ ({i, j} : Finset ι) ∪ D}, d.privateTree tree T l) ∧
        (∀ l ∈ ({i, j} : Finset ι), d.privateTree tree T l ⊆ closedBall c R) ∧
        (∀ l x, x ∈ d.privateTree tree T l → ∀ y, y ∈ d.privateTree tree T l →
          dist x y ≤ 2 * (R - (2000 : ℝ) * H)) := by
  have hScale : (10 : ℕ)^12 ≤ 10^30 := by norm_num
  have hBig' : 10^12 * H ≤ k := (Nat.mul_le_mul_right H hScale).trans hBig
  have hΔ' : Δ ≤ (505 / 1000 : ℝ) * k :=
    hΔ.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k))
  exact d.exists_close_pair_exceptional_cover_at_packing_scale tree hT hTconv hUconv hTU hF hUfin
    sites hSep w hw hHeight hH hBig' hR hΔ' hBudget hOffsets hij hPair

end CappedTerminalSites

end Burning
