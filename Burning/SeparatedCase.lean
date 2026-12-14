module

public import Burning.Geometry.TerminalBranches
public import Burning.Widths

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem projection_distance_le_off_length (tree : TreeMetric X)
    {A S : Set X} (hAS : S ⊆ A)
    (hA : ∀ a ∈ A, ∀ b ∈ A, segment a b ⊆ A)
    (hS : IsCompact S) (hne : S.Nonempty)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {x : X} (hx : x ∈ A) {b : ℝ} (hb : 0 ≤ b)
    (hOff : RealTree.lengthMeasure X (A \ S) ≤ ENNReal.ofReal b) :
    dist x (treeProjection tree hS hne hSconv x) ≤ b := by
  let p := treeProjection tree hS hne hSconv x
  have hp := treeProjection_mem tree hS hne hSconv x
  have hsub : segment p x \ ({p} : Set X) ⊆ A \ S := by
    intro z hz
    refine ⟨hA p (hAS hp) x hx hz.1, fun h => ?_⟩
    have hg := dist_eq_dist_treeProjection_add_dist tree hS hne hSconv (z := x) h
    change dist x z = dist x p + dist p z at hg
    have heq : z = p := by
      apply dist_le_zero.mp
      rw [dist_comm z p]
      linarith [mem_segment_iff.mp hz.1, dist_comm z x, dist_comm p x]
    exact hz.2 (mem_singleton_iff.mpr heq)
  let μ := RealTree.lengthMeasure X
  have hnull : μ (segment p x \ (segment p x \ {p})) = 0 :=
    measure_mono_null (by rintro z ⟨hz, hzs⟩; by_contra h; exact hzs ⟨hz, h⟩)
      (skeletal_length_singleton tree p)
  have heq := measure_eq_measure_of_null_sdiff (μ := μ)
    (Set.sdiff_subset : segment p x \ ({p} : Set X) ⊆ segment p x) hnull
  have hle := (measure_mono (μ := μ) hsub).trans hOff
  rw [heq, RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree p x).1),
    dist_comm p x] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hle

private theorem dist_le_of_LengthLE (tree : TreeMetric X) {S : Set X} {w : ℝ}
    (h : LengthLE S w) {a b : X} (ha : a ∈ S) (hb : b ∈ S) : dist a b ≤ w := by
  let pair : Fin 2 → X := ![a,b]
  have hbound := h 1 pair (by intro i; fin_cases i <;> assumption)
  have hEq := length_span tree pair
  have hspan : span pair = segment a b := by
    change RealTree.span pair = _
    ext z
    constructor
    · intro hz
      simp only [RealTree.span, mem_iUnion] at hz
      obtain ⟨i, j, hz⟩ := hz
      fin_cases i <;> fin_cases j
      · change z ∈ segment a a at hz
        rw [segment_self_eq_singleton] at hz
        rw [mem_singleton_iff.mp hz]
        exact RealTree.left_mem_segment _ _
      · exact hz
      · change z ∈ segment b a at hz
        rwa [RealTree.segment_comm] at hz
      · change z ∈ segment b b at hz
        rw [segment_self_eq_singleton] at hz
        rw [mem_singleton_iff.mp hz]
        exact RealTree.right_mem_segment _ _
    · intro hz
      exact mem_iUnion_of_mem (0 : Fin 2) (mem_iUnion_of_mem (1 : Fin 2) hz)
  rw [hspan, RealTree.lengthMeasure_segment tree.1
    (((treeMetric_iff _).mp tree a b).1)] at hEq
  have hnn : 0 ≤ spanLength pair := Finset.sum_nonneg fun _ _ => infDist_nonneg
  exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg hnn).mp hEq).trans_le hbound

private theorem exists_ball_in_subtree_of_LengthLE (tree : TreeMetric X)
    {S A : Set X} (hAS : S ⊆ A) (hS : S.Nonempty)
    (hA : IsCompact A) (hAconv : ∀ a ∈ A, ∀ b ∈ A, segment a b ⊆ A)
    {w : ℝ} (hL : LengthLE S w) :
    ∃ c ∈ A, S ⊆ closedBall c (w / 2) := by
  have hAne := hS.mono hAS
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le tree hS
    (fun _ hx _ hy => dist_le_of_LengthLE tree hL hx hy)
  let p := treeProjection tree hA hAne hAconv c
  refine ⟨p, treeProjection_mem _ _ _ _ _, fun x hx => ?_⟩
  have hgate := dist_eq_dist_treeProjection_add_dist tree hA hAne hAconv (z := c) (hAS hx)
  change dist c x = dist c p + dist p x at hgate
  have hdist := mem_closedBall.mp (hc hx)
  apply mem_closedBall.mpr
  rw [dist_comm x p]
  rw [dist_comm x c] at hdist
  linarith [dist_nonneg (x := c) (y := p)]

namespace CappedTerminalSites

variable {mark : ι → X} {R : ℝ} (d : CappedTerminalSites mark R)

/-- For a centre in the connecting span, the portion not reached by its
large ball in a private tree has the remainder-length bound (6.2). -/
theorem privateTree_remainder_lengthLE (tree : TreeMetric X) {ambient : Set X}
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {x : X} (hx : x ∈ d.connector) (i : ι) {b : ℝ} (hb : 0 ≤ b)
    (hheight : ∀ z ∈ d.privateTree tree ambient i, dist (d.site i) z ≤ d.stemLength i)
    (hOff : RealTree.lengthMeasure X
      (d.privateTree tree ambient i \ d.stem i) ≤ ENNReal.ofReal b)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient) :
    LengthLE {z ∈ d.privateTree tree ambient i | R < dist x z}
      (dist x (mark i) - R + 2 * b) := by
  let path := segment x (d.site i)
  let privatePart := d.privateTree tree ambient i
  let U := path ∪ privatePart
  have hPathC : path ⊆ d.connectorWithGrafts tree ambient := by
    intro z hz
    have hzK := indexedTreeSpan_convex tree d.site x hx (d.site i)
      (indexedTreeSpan_mark_mem d.site i) hz
    have hzF := d.connector_subset tree hzK
    refine ⟨hF hzF, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hzF]
  have hxC : x ∈ d.connectorWithGrafts tree ambient := hPathC (RealTree.left_mem_segment _ _)
  have hsiteP : d.site i ∈ privatePart :=
    d.stem_subset_privateTree tree hF i (RealTree.right_mem_segment _ _)
  have hmarkP : mark i ∈ privatePart :=
    d.stem_subset_privateTree tree hF i (RealTree.left_mem_segment _ _)
  have hpath (z : X) (hz : z ∈ privatePart) :
      dist x z = dist x (d.site i) + dist (d.site i) z := by
    have h := d.dist_privateTree_to_connectorWithGrafts tree hsep hz hxC
    linarith [dist_comm z x, dist_comm z (d.site i), dist_comm (d.site i) x]
  have hcross (a : X) (ha : a ∈ path) (b : X) (hb : b ∈ privatePart) : segment a b ⊆ U := by
    have hgate := d.dist_privateTree_to_connectorWithGrafts tree hsep hb (hPathC ha)
    have hbet : d.site i ∈ segment a b := by
      apply mem_segment_iff.mpr
      linarith [dist_comm a b, dist_comm a (d.site i), dist_comm (d.site i) b]
    rw [segment_eq_union_of_mem tree.1 hbet]
    exact union_subset
      ((segment_subset_of_endpoints_in_segment tree ha (RealTree.right_mem_segment _ _)).trans
        subset_union_left)
      ((d.privateTree_convex tree hA i _ hsiteP _ hb).trans subset_union_right)
  have hconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (segment_subset_of_endpoints_in_segment tree ha hb).trans subset_union_left
    · exact hcross _ ha _ hb
    · rw [RealTree.segment_comm]
      exact hcross _ hb _ ha
    · exact (d.privateTree_convex tree hA i a ha b hb).trans subset_union_right
  have hpathSite : d.site i ∈ segment x (mark i) := mem_segment_iff.mpr (hpath _ hmarkP).symm
  have hpathParts := segment_eq_union_of_mem tree.1 hpathSite
  have hOut : U \ segment x (mark i) ⊆ privatePart \ d.stem i := by
    intro z hz
    rw [hpathParts] at hz
    have hzP := hz.1.resolve_left (fun h => hz.2 (Or.inl h))
    refine ⟨hzP, fun h => hz.2 (Or.inr ?_)⟩
    rwa [RealTree.segment_comm]
  have hdeep (z : X) (hz : z ∈ U) : dist x z ≤ dist x (mark i) := by
    rcases hz with hz | hz
    · have h := mem_segment_iff.mp hz
      have h' := hpath (mark i) hmarkP
      linarith [dist_nonneg (x := z) (y := d.site i), dist_nonneg (x := d.site i) (y := mark i)]
    · have h := hpath z hz
      have h' := hpath (mark i) hmarkP
      have hstem : dist (d.site i) (mark i) = d.stemLength i := dist_comm _ _
      linarith [hheight z hz]
  have hfull := lengthLE_points_above_depth tree hconv
    (Or.inl (RealTree.left_mem_segment _ _)) (Or.inr hmarkP) hdeep hb
    ((measure_mono hOut).trans hOff) (p := R)
  intro n v hv
  exact hfull n v (fun j => ⟨Or.inr (hv j).1, (hv j).2⟩)

/-- The centre found in the connecting span and the assigned widths
produce the balls, including their centres in the original tree. -/
theorem covers_of_connecting_centre (tree : TreeMetric X) {ambient : Set X}
    (hT : IsCompact ambient)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hF : indexedTreeSpan mark ⊆ ambient)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hOff : ∀ i, RealTree.lengthMeasure X (d.privateTree tree ambient i \ d.stem i) ≤ ENNReal.ofReal (b i))
    (hOffC : RealTree.lengthMeasure X (d.connectorWithGrafts tree ambient \ d.connector) ≤ ENNReal.ofReal Bc)
    (hheight : ∀ i z, z ∈ d.privateTree tree ambient i → dist (d.site i) z ≤ d.stemLength i)
    {k : ℕ} (label : ι ≃ Fin k) (h : ι) (hLarge : ((label h).val : ℝ) + 1 / 2 = R)
    {x : X} (hx : x ∈ d.connector)
    (hReach : ∀ u ∈ d.connector, dist x u ≤ R - Bc)
    (hLeaf : dist x (mark h) ≤ R)
    (hSmall : ∀ i, i ≠ h → dist x (mark i) - R + 2 * b i ≤ 2 * ((label i).val : ℝ) + 1) :
    Covers ambient k := by
  have hKC : d.connector ⊆ d.connectorWithGrafts tree ambient := by
    intro u hu
    have hf := d.connector_subset tree hu
    refine ⟨hF hf, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hf]
  have hxC := hKC hx
  have hC (z : X) (hz : z ∈ d.connectorWithGrafts tree ambient) : dist x z ≤ R := by
    have hKComp := indexedTreeSpan_isCompact tree d.site
    have hKNe : d.connector.Nonempty := ⟨x, hx⟩
    have hKconv := indexedTreeSpan_convex tree d.site
    let p := treeProjection tree hKComp hKNe hKconv z
    have hp : p ∈ d.connector := treeProjection_mem _ _ _ _ _
    have hdist : dist z p ≤ Bc := projection_distance_le_off_length tree hKC
      (d.connectorWithGrafts_convex tree hA) hKComp hKNe hKconv hz hBc hOffC
    have hgate := dist_eq_dist_treeProjection_add_dist tree hKComp hKNe hKconv (z := z) hx
    change dist z x = dist z p + dist p x at hgate
    linarith [hReach p hp, dist_comm x z, dist_comm p x]
  have hP (z : X) (hz : z ∈ d.privateTree tree ambient h) : dist x z ≤ R := by
    have hmark : mark h ∈ d.privateTree tree ambient h :=
      d.stem_subset_privateTree tree hF h (RealTree.left_mem_segment _ _)
    have h₁ := d.dist_privateTree_to_connectorWithGrafts tree hsep hz hxC
    have h₂ := d.dist_privateTree_to_connectorWithGrafts tree hsep hmark hxC
    have hs : dist (mark h) (d.site h) = d.stemLength h := rfl
    linarith [hheight h z hz, dist_comm z x, dist_comm z (d.site h), dist_comm (mark h) x]
  have hsubcover (i : ι) : ∃ c ∈ ambient, i ≠ h →
      ∀ z ∈ d.privateTree tree ambient i, R < dist x z →
        dist c z ≤ ((label i).val : ℝ) + 1 / 2 := by
    by_cases hi : i = h
    · exact ⟨x, hxC.1, fun hne => (hne hi).elim⟩
    let remaining := {z ∈ d.privateTree tree ambient i | R < dist x z}
    by_cases hne : remaining.Nonempty
    · have hL : LengthLE remaining (2 * ((label i).val : ℝ) + 1) :=
        fun n sample hs =>
          (d.privateTree_remainder_lengthLE tree hF hsep hx i (hb i) (hheight i) (hOff i) hA
            n sample hs).trans (hSmall i hi)
      obtain ⟨c, hc, hcover⟩ := exists_ball_in_subtree_of_LengthLE tree
        (fun z hz => hz.1.1) hne hT hA hL
      refine ⟨c, hc, fun _ z hz hzR => ?_⟩
      have hd := mem_closedBall.mp (hcover ⟨hz, hzR⟩)
      rw [dist_comm z c] at hd
      linarith
    · exact ⟨x, hxC.1, fun _ z hz hzR => (hne ⟨z, hz, hzR⟩).elim⟩
  choose small hsmallMem hsmallCover using hsubcover
  let centre (j : Fin k) := if j = label h then x else small (label.symm j)
  have hBig : centre (label h) = x := by simp [centre]
  have hOther (i : ι) (hi : i ≠ h) : centre (label i) = small i := by
    have hi' : label i ≠ label h := fun h => hi (label.injective h)
    simp [centre, hi']
  refine ⟨centre, ?_, ?_⟩
  · intro j
    by_cases hj : j = label h
    · rw [hj, hBig]
      exact hxC.1
    · rw [show centre j = small (label.symm j) from ite_eq_right hj]
      exact hsmallMem _
  · intro z hz
    by_cases hzBig : dist x z ≤ R
    · exact ⟨label h, by rwa [hBig, hLarge]⟩
    · have hz' : z ∈ d.connectorWithGrafts tree ambient ∪ ⋃ i, d.privateTree tree ambient i := by
        rwa [← d.ambient_eq_connectorWithGrafts_union_privateTrees tree hsep]
      rcases hz' with hz' | hz'
      · exact (hzBig (hC z hz')).elim
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz'
        have hne : i ≠ h := fun e => hzBig (hP z (e ▸ hi))
        exact ⟨label i, by rw [hOther _ hne]; exact hsmallCover i hne z hi (lt_of_not_ge hzBig)⟩

omit [Nonempty ι] in
private theorem first_site_ball_on_segment (tree : TreeMetric X) {x : X} (hx : x ∈ d.connector)
    (j : ι) {γ : ℝ → X} (hγ : RealTree.IsSegment x (d.site j) γ) {start : ℝ}
    (hstart : start ∈ Icc 0 (dist x (d.site j))) :
    ∃ t ∈ Icc start (dist x (d.site j)), γ t ∈ d.siteBalls ∧
      t - start ≤ (RealTree.lengthMeasure X (d.connector \ d.siteBalls)).toReal := by
  let D := dist x (d.site j)
  let μ := RealTree.lengthMeasure X
  let Z := Icc start D ∩ γ ⁻¹' d.siteBalls
  have hKComp := indexedTreeSpan_isCompact tree d.site
  have hKconv := indexedTreeSpan_convex tree d.site
  have hBallClosed : IsClosed d.siteBalls :=
    isClosed_iUnion_of_finite (fun _ => isClosed_closedBall.inter hKComp.isClosed)
  have hγOn : ContinuousOn γ (Icc start D) :=
    hγ.continuousOn.mono (Icc_subset_Icc_left hstart.1)
  have hZComp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (hγOn.preimage_isClosed_of_isClosed isClosed_Icc hBallClosed)
      inter_subset_left
  have hEndpoint : d.site j ∈ d.siteBalls := by
    change d.site j ∈ ⋃ i, closedBall (d.site i) (R - d.stemLength i) ∩ d.connector
    exact mem_iUnion_of_mem j
      ⟨mem_closedBall_self (sub_nonneg.mpr (d.stemLength_le j)), indexedTreeSpan_mark_mem d.site j⟩
  have hD : D ∈ Z := by
    refine ⟨⟨hstart.2, le_rfl⟩, ?_⟩
    show γ D ∈ d.siteBalls
    rw [show γ D = d.site j from hγ.2.1]
    exact hEndpoint
  obtain ⟨t, ht, hmin⟩ := hZComp.exists_isMinOn ⟨D, hD⟩ (continuous_id.continuousOn)
  have htd : t ∈ Icc 0 D := ⟨hstart.1.trans ht.1.1, ht.1.2⟩
  let path := segment x (d.site j)
  let cut := segment (γ start) (γ t)
  have hseg (u : ℝ) (hu : u ∈ Icc 0 D) : γ u ∈ path := by
    change γ u ∈ segment x (d.site j)
    rw [RealTree.segment_eq_image tree.1 hγ]
    exact ⟨u, hu, rfl⟩
  have hcut : cut ⊆ path :=
    segment_subset_of_endpoints_in_segment tree (hseg _ hstart) (hseg _ htd)
  have hsub : cut \ {γ t} ⊆ d.connector \ d.siteBalls := by
    intro z hz
    have hpath := hcut hz.1
    have hzK := hKconv x hx (d.site j) (indexedTreeSpan_mark_mem d.site j) hpath
    refine ⟨hzK, fun hzBall => ?_⟩
    change z ∈ segment x (d.site j) at hpath
    rw [RealTree.segment_eq_image tree.1 hγ] at hpath
    obtain ⟨u, hu, rfl⟩ := hpath
    have hDist := mem_segment_iff.mp hz.1
    rw [hγ.2.2 _ hstart _ hu, hγ.2.2 _ hu _ htd, hγ.2.2 _ hstart _ htd,
      abs_of_nonpos (sub_nonpos.mpr ht.1.1)] at hDist
    have huLower : start ≤ u := by linarith [le_abs_self (start - u), neg_le_abs (u - t)]
    have huUpper : u ≤ t := by linarith [neg_le_abs (start - u), le_abs_self (u - t)]
    have huZ : u ∈ Z := ⟨⟨huLower, huUpper.trans ht.1.2⟩, hzBall⟩
    have heq : u = t := le_antisymm huUpper (hmin huZ)
    exact hz.2 (mem_singleton_iff.mpr (congrArg γ heq))
  have hnull : μ (cut \ (cut \ {γ t})) = 0 :=
    measure_mono_null (by rintro z ⟨hz,hz'⟩; by_contra h; exact hz' ⟨hz,h⟩)
      (skeletal_length_singleton tree (γ t))
  have hEq := measure_eq_measure_of_null_sdiff (μ := μ)
    (Set.sdiff_subset : cut \ ({γ t} : Set X) ⊆ cut) hnull
  have hle := measure_mono (μ := μ) hsub
  rw [hEq] at hle
  change μ (segment (γ start) (γ t)) ≤ _ at hle
  rw [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1),
    hγ.2.2 _ hstart _ htd, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.1)] at hle
  have hfin : μ (d.connector \ d.siteBalls) ≠ ⊤ :=
    ne_top_of_le_ne_top (indexedTreeSpan_lengthMeasure_ne_top tree d.site) (measure_mono sdiff_subset)
  exact ⟨t, ht.1, ht.2, (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (hle.trans_eq (ENNReal.ofReal_toReal hfin).symm)⟩

omit [Nonempty ι] in
/-- Slide the centre along a longest connector path until its large ball
reaches the connector and one entire private stem, exchanging two labels
if the newly reached site belongs to a different mark. -/
theorem exists_improved_connecting_centre [Nontrivial ι] (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    {k : ℕ} (hk : 3 ≤ k) (hR : R = (k : ℝ) - 1 / 2)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hBudget : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (Fintype.card ι : ℝ) * R +
      (∑ i, b i) + Bc ≤ k / 2)
    (label : ι ≃ Fin k) (h : ι) (hLarge : ((label h).val : ℝ) + 1 / 2 = R)
    {x : X} (hx : x ∈ d.connector) (hLeaf : dist x (mark h) ≤ R)
    (hSmall : ∀ i, i ≠ h → dist x (mark i) - R + 2 * b i ≤ 2 * ((label i).val : ℝ) + 1) :
    ∃ (y : X) (j : ι) (newLabel : ι ≃ Fin k), y ∈ d.connector ∧
      ((newLabel j).val : ℝ) + 1 / 2 = R ∧
      (∀ u ∈ d.connector, dist y u ≤ R - Bc) ∧ dist y (mark j) ≤ R ∧
      ∀ i, i ≠ j → dist y (mark i) - R + 2 * b i ≤ 2 * ((newLabel i).val : ℝ) + 1 := by
  classical
  by_cases hReach : ∀ u ∈ d.connector, dist x u ≤ R - Bc
  · exact ⟨x, h, label, hx, hLarge, hReach, hLeaf, hSmall⟩
  let μ := RealTree.lengthMeasure X
  let L := (μ d.connector).toReal
  let E := (μ (indexedTreeSpan mark)).toReal - (Fintype.card ι : ℝ) * R
  let Z := ∑ i, (R - d.stemLength i)
  let S := ∑ i, b i
  have hKComp := indexedTreeSpan_isCompact tree d.site
  have hKconv := indexedTreeSpan_convex tree d.site
  have hKFinite : μ d.connector ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree d.site
  have hLen := d.connector_length_add_stems tree hsep
  have hZ : Z = (Fintype.card ι : ℝ) * R - ∑ i, d.stemLength i := by
    simp [Z, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hZ₀ : 0 ≤ Z := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (d.stemLength_le i)
  have hL : L = E + Z := by
    dsimp only [L, E, μ]
    linarith
  have hEZ : Z < E := by
    have hlt : 2 * Z < L := d.twice_sum_deficits_lt_connector_length tree hsep
    linarith
  have hBudget' : E + S + Bc ≤ (k : ℝ) / 2 := hBudget
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ => hb i
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hRadius : 0 ≤ R - Bc := by linarith
  have hWidth (i : ι) : 1 ≤ 2 * ((label i).val : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (label i).val]
  have hMarkDist (u : X) (hu : u ∈ d.connector) (i : ι) :
      dist u (mark i) = dist u (d.site i) + d.stemLength i := by
    linarith [d.connector_gate tree hsep i u hu, dist_comm (mark i) u, dist_comm (d.site i) u]
  obtain ⟨far, _, hMax⟩ := (Finset.univ : Finset ι).exists_max_image
    (fun i => dist x (d.site i)) ⟨h, Finset.mem_univ _⟩
  let D := dist x (d.site far)
  have hD (u : X) (hu : u ∈ d.connector) : dist x u ≤ D := by
    obtain ⟨l, r, hu⟩ := (mem_indexedTreeSpan_iff _ _).mp hu
    rw [dist_comm x u]
    exact mem_closedBall.mp (segment_subset_closedBall tree.1
      (mem_closedBall.mpr (by rw [dist_comm]; exact hMax l (Finset.mem_univ _)))
      (mem_closedBall.mpr (by rw [dist_comm]; exact hMax r (Finset.mem_univ _))) hu)
  have hDgt : R - Bc < D := by
    by_contra! h
    exact hReach fun u hu => (hD u hu).trans h
  let start := D - (R - Bc)
  have hstart : start ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff _).mp tree x (d.site far)).1
  obtain ⟨t, ht, hBall, htimeGap⟩ := d.first_site_ball_on_segment tree hx far hγ hstart
  let y := γ t
  let path := segment x (d.site far)
  let O := L - D
  have htime : t ∈ Icc 0 D := ⟨hstart.1.trans ht.1, ht.2⟩
  have hyPath : y ∈ path := by
    change γ t ∈ segment x (d.site far)
    rw [RealTree.segment_eq_image tree.1 hγ]
    exact ⟨t, htime, rfl⟩
  have hPathSub : path ⊆ d.connector := hKconv _ hx _ (indexedTreeSpan_mark_mem d.site far)
  have hy := hPathSub hyPath
  have hLenPath : (μ path).toReal = D := by
    change (μ (segment x (d.site far))).toReal = _
    rw [RealTree.lengthMeasure_segment tree.1 ⟨γ, hγ⟩, ENNReal.toReal_ofReal dist_nonneg]
  have hLenOff : (μ (d.connector \ path)).toReal = O := by
    rw [measureReal_diff_eq_sub_of_subset hPathSub (RealTree.measurableSet_segment _ _) hKFinite,
      hLenPath]
  have hOffFinite : μ (d.connector \ path) ≠ ⊤ :=
    ne_top_of_le_ne_top hKFinite (measure_mono sdiff_subset)
  have hOff : μ (d.connector \ path) = ENNReal.ofReal O :=
    (ENNReal.ofReal_toReal hOffFinite).symm.trans (congrArg ENNReal.ofReal hLenOff)
  have hO₀ : 0 ≤ O := by
    rw [← hLenOff]
    exact ENNReal.toReal_nonneg
  have hOffSites : (μ (d.connector \ d.siteBalls)).toReal ≤ E - Z :=
    d.connector_length_off_siteBalls_le tree hsep
  have hShort : t + O ≤ 1 / 2 - 2 * S - Bc := by
    have hGap : t - start ≤ E - Z := htimeGap.trans hOffSites
    dsimp only [start, O] at hGap ⊢
    linarith
  have hLong : D - t ≤ R - Bc := by linarith [ht.1]
  have hPathComp : IsCompact path := compact_metricSegment tree x (d.site far)
  have hPathNe : path.Nonempty := ⟨x, RealTree.left_mem_segment _ _⟩
  have hPathConv : ∀ a ∈ path, ∀ b ∈ path, segment a b ⊆ path :=
    fun _ ha _ hb => segment_subset_of_endpoints_in_segment tree ha hb
  let π := treeProjection tree hPathComp hPathNe hPathConv
  let u (z : X) := dist x (π z)
  have hπ z : π z ∈ path := treeProjection_mem tree hPathComp hPathNe hPathConv z
  have hOn z : u z ∈ Icc 0 D := by
    refine ⟨dist_nonneg, ?_⟩
    linarith [mem_segment_iff.mp (hπ z), dist_nonneg (x := π z) (y := d.site far)]
  have hπEq z : γ (u z) = π z :=
    RealTree.eq_of_dist_add_dist tree.1 hγ (mem_segment_iff.mp (hπ z))
  have hXY (z : X) : dist x z = u z + dist z (π z) := by
    have h := dist_eq_dist_treeProjection_add_dist tree hPathComp hPathNe hPathConv
      (z := z) (RealTree.left_mem_segment x (d.site far))
    change dist z x = dist z (π z) + dist (π z) x at h
    dsimp only [u]
    linarith [dist_comm x z, dist_comm x (π z)]
  have hYZ (z : X) : dist y z = |t - u z| + dist z (π z) := by
    have h := dist_eq_dist_treeProjection_add_dist tree hPathComp hPathNe hPathConv
      (z := z) hyPath
    change dist z y = dist z (π z) + dist (π z) y at h
    have hdist : dist (π z) y = |t - u z| := by
      rw [dist_comm, ← hπEq z]
      exact hγ.2.2 _ htime _ (hOn z)
    rw [dist_comm z y, hdist] at h
    linarith
  have hBefore (z : X) (hz : z ∈ d.connector) (hu : u z < t) : dist y z ≤ t + O := by
    have h := projection_distance_le_off_length tree hPathSub hKconv hPathComp hPathNe hPathConv hz
      hO₀ hOff.le
    change dist z (π z) ≤ O at h
    rw [hYZ, abs_of_nonneg (sub_nonneg.mpr hu.le)]
    linarith [(hOn z).1]
  have hAfter (z : X) (hu : t ≤ u z) : dist y z = dist x z - t := by
    rw [hYZ, hXY, abs_of_nonpos (sub_nonpos.mpr hu)]
    ring
  have hReach' (z : X) (hz : z ∈ d.connector) : dist y z ≤ R - Bc := by
    by_cases h : t ≤ u z
    · rw [hAfter z h]
      linarith [hD z hz]
    · linarith [hBefore z hz (lt_of_not_ge h)]
  have hBeforeMark (i : ι) (hi : u (d.site i) < t) :
      dist y (mark i) - R + 2 * b i < 1 := by
    have hb' : b i ≤ S := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    linarith [hMarkDist y hy i, hBefore (d.site i) (indexedTreeSpan_mark_mem d.site i) hi,
      d.stemLength_le i]
  have hAfterMark (i : ι) (hi : t ≤ u (d.site i)) : dist y (mark i) ≤ dist x (mark i) := by
    linarith [hMarkDist y hy i, hMarkDist x hx i, hAfter (d.site i) hi, htime.1]
  obtain ⟨j, hj⟩ := mem_iUnion.mp hBall
  have hjdist : dist y (d.site j) ≤ R - d.stemLength j := mem_closedBall.mp hj.1
  have hLeaf' : dist y (mark j) ≤ R := by linarith [hMarkDist y hy j]
  by_cases hSame : j = h
  · subst j
    refine ⟨y, h, label, hy, hLarge, hReach', hLeaf', fun i hi => ?_⟩
    by_cases he : t ≤ u (d.site i)
    · linarith [hAfterMark i he, hSmall i hi]
    · exact (hBeforeMark i (lt_of_not_ge he)).le.trans (hWidth i)
  · have hOldBefore : u (d.site h) < t := by
      by_contra! hOld
      have hballH : y ∈ closedBall (d.site h) (R - d.stemLength h) := by
        apply mem_closedBall.mpr
        linarith [hAfter (d.site h) hOld, hMarkDist x hx h, htime.1]
      have hsep' := d.site_distance_gt_deficits tree hsep hSame
      linarith [mem_closedBall.mp hballH, dist_triangle (d.site j) y (d.site h),
        dist_comm (d.site j) y]
    let newLabel := (Equiv.swap h j).trans label
    have hswapJ : newLabel j = label h := by simp [newLabel]
    refine ⟨y, j, newLabel, hy, ?_, hReach', hLeaf', fun i hi => ?_⟩
    · rwa [hswapJ]
    · by_cases he : i = h
      · subst i
        exact (hBeforeMark h hOldBefore).le.trans
          (by linarith [Nat.cast_nonneg (α := ℝ) (newLabel h).val])
      · have hi' : newLabel i = label i := by simp [newLabel, Equiv.swap_apply_of_ne_of_ne he hi]
        rw [hi']
        by_cases he' : t ≤ u (d.site i)
        · linarith [hAfterMark i he', hSmall i he]
        · exact (hBeforeMark i (lt_of_not_ge he')).le.trans (hWidth i)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Project the tentative centre into the connector, preserving the
distinguished leaf and all the charged width inequalities. -/
theorem exists_projected_connecting_centre (tree : TreeMetric X)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (b width : ι → ℝ) (h : ι) (hWidth : ∀ i, i ≠ h → 2 * b i ≤ width i)
    {x : X} (hx : x ∈ indexedTreeSpan mark) (hLeaf : dist x (mark h) ≤ R)
    (hSmall : ∀ i, i ≠ h → dist x (mark i) - R + 2 * b i ≤ width i) :
    ∃ y ∈ d.connector, dist y (mark h) ≤ R ∧
      ∀ i, i ≠ h → dist y (mark i) - R + 2 * b i ≤ width i := by
  by_cases hxK : x ∈ d.connector
  · exact ⟨x, hxK, hLeaf, hSmall⟩
  rw [d.span_eq_connector_union_stems tree hsep] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hx.resolve_left hxK)
  let y := d.site j
  have hy : y ∈ d.connector := indexedTreeSpan_mark_mem d.site j
  have hown : dist y (mark j) ≤ R := by
    rw [dist_comm]
    exact d.stemLength_le j
  have hother (i : ι) (hi : j ≠ i) : dist y (mark i) ≤ dist x (mark i) := by
    have hx' := d.stem_subset_privateTree tree (ambient := indexedTreeSpan mark) (fun _ hz => hz) j hj
    have hi' := d.stem_subset_privateTree tree (ambient := indexedTreeSpan mark) (fun _ hz => hz) i
      (RealTree.left_mem_segment _ _)
    have hdist := d.dist_between_privateTrees tree hsep hi hx' hi'
    linarith [dist_triangle y (d.site i) (mark i), dist_nonneg (x := x) (y := y)]
  refine ⟨y, hy, ?_, fun i hi => ?_⟩
  · by_cases he : j = h
    · simpa only [he] using hown
    · exact (hother h he).trans hLeaf
  · by_cases he : j = i
    · linarith [show dist y (mark i) ≤ R by simpa only [he] using hown, hWidth i hi]
    · linarith [hother i he, hSmall i hi]

end CappedTerminalSites

/-- The distinguished leaf is given its doubled charge in the pair
inequalities. The unassigned largest radius has the highest label. -/
@[expose] noncomputable def separatedPairWidth {q : ℕ} (label : Fin q ≃ Fin q)
    (h : Fin q) (b : Fin q → ℝ) (i : Fin q) : ℝ :=
  if i = h then 2 * b i else 2 * ((label i).val : ℝ) + 1

/-- The charged odd-width assignment of §6.2 in a form that keeps the
radius independent of the number of leaves during the induction. -/
@[expose] def ChargedOddWidthAssignment (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ),
    0 < R →
    (∀ i, mark i ∈ leaves (indexedTreeSpan mark)) →
    (∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j)) →
    (∀ i, 0 ≤ b i) →
    (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (q : ℝ) * R + (∑ i, b i) ≤ q / 2 →
    ∃ (label : Fin q ≃ Fin q) (h : Fin q), (label h).val + 1 = q ∧
      ∀ i j, i ≠ j → dist (mark i) (mark j) - 2 * R + 2 * b i + 2 * b j ≤
        separatedPairWidth label h b i + separatedPairWidth label h b j

/-- A length-maximizing separated family gives the §6.3 cover once
the charged odd-width assignment is available on its hull. -/
theorem covers_of_maximal_separated_leaves (tree : TreeMetric X)
    (hAssign : ChargedOddWidthAssignment X) {ambient : Set X}
    (hT : IsCompact ambient)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    {k : ℕ} (hk : 3 ≤ k)
    (hLength : (RealTree.lengthMeasure X ambient).toReal ≤ (k : ℝ)^2)
    (mark : Fin k → X) (hLeaf : ∀ i, mark i ∈ leaves ambient)
    (hsep : ∀ i j, i ≠ j → 2 * ((k : ℝ) - 1 / 2) < dist (mark i) (mark j))
    (hmax : ∀ i y, y ∈ leaves ambient →
      (∀ j l, j ≠ l → 2 * ((k : ℝ) - 1 / 2) <
        dist (Function.update mark i y j) (Function.update mark i y l)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update mark i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal) :
    Covers ambient k := by
  let R : ℝ := (k : ℝ) - 1 / 2
  have hn : 2 ≤ k := by omega
  have hn' : (2 : ℝ) ≤ k := by exact_mod_cast hn
  have hR : 0 < R := by dsimp [R]; linarith
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨d⟩ := exists_cappedTerminalSites tree mark hR.le
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan mark
  let C := d.connectorWithGrafts tree ambient
  let P (i : Fin k) := d.privateTree tree ambient i
  let b (i : Fin k) := (μ (P i \ d.stem i)).toReal
  let Bc := (μ (C \ d.connector)).toReal
  have hF : F ⊆ ambient := by
    intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff mark x).mp hx
    exact hA _ (hLeaf i).1 _ (hLeaf j).1 hx
  have hheight := (d.privateTree_height_and_leaf_subset_of_maximal tree hT hF
    (Subset.rfl : leaves ambient ⊆ leaves ambient) hR.le hsep hmax).1
  have hLeafHull (i : Fin k) : mark i ∈ leaves F :=
    ⟨indexedTreeSpan_mark_mem mark i, fun x hx y hy => (hLeaf i).2 x (hF hx) y (hF hy)⟩
  have hb (i : Fin k) : 0 ≤ b i := ENNReal.toReal_nonneg
  have hBc : 0 ≤ Bc := ENNReal.toReal_nonneg
  have hCsub : C ⊆ ambient := fun _ h => h.1
  have hPsub (i : Fin k) : P i ⊆ ambient := fun _ h => h.1
  have hKC : d.connector ⊆ C := by
    intro u hu
    have hf := d.connector_subset tree hu
    refine ⟨hF hf, ?_⟩
    rwa [markedTreeProjection_eq_of_mem tree mark hf]
  have hOff (i : Fin k) : μ (P i \ d.stem i) ≤ ENNReal.ofReal (b i) :=
    (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hfinite (measure_mono (sdiff_subset.trans (hPsub i))))).ge
  have hOffC : μ (C \ d.connector) ≤ ENNReal.ofReal Bc :=
    (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hfinite (measure_mono (sdiff_subset.trans hCsub)))).ge
  have hCeq : Bc = (μ C).toReal - (μ d.connector).toReal :=
    CappedTerminalSites.measureReal_diff_eq_sub_of_subset hKC
      ((indexedTreeSpan_isCompact tree d.site).isClosed.measurableSet)
      (ne_top_of_le_ne_top hfinite (measure_mono hCsub))
  have hbEq (i : Fin k) : b i = (μ (P i)).toReal - d.stemLength i := by
    have h := CappedTerminalSites.measureReal_diff_eq_sub_of_subset (μ := μ)
      (d.stem_subset_privateTree tree hF i) (RealTree.measurableSet_segment _ _)
      (ne_top_of_le_ne_top hfinite (measure_mono (hPsub i)))
    change b i = (μ (P i)).toReal - (μ (segment (mark i) (d.site i))).toReal at h
    rwa [RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1),
      ENNReal.toReal_ofReal dist_nonneg] at h
  have hbSum : (∑ i, b i) = (∑ i, (μ (P i)).toReal) - ∑ i, d.stemLength i := by
    simp only [hbEq, Finset.sum_sub_distrib]
  have hBudgetEq : (μ F).toReal + (∑ i, b i) + Bc = (μ ambient).toReal := by
    linarith [d.ambient_length_add_privateTrees tree hT hF hfinite hsep,
      d.connector_length_add_stems tree hsep, hCeq, hbSum]
  have hBudget : (μ F).toReal - (k : ℝ) * R + (∑ i, b i) + Bc ≤ k / 2 := by
    dsimp only [R]
    linarith only [hBudgetEq, hLength]
  have hBudget' : (μ F).toReal - (k : ℝ) * R + (∑ i, b i) ≤ k / 2 := by
    linarith only [hBudget, hBc]
  obtain ⟨label, h, hLargest, hpairs⟩ := hAssign k hn mark R b hR hLeafHull hsep hb hBudget'
  let w := separatedPairWidth label h b
  have hw : w h = 2 * b h := ite_eq_left rfl
  have hwOther (i : Fin k) (hi : i ≠ h) : w i = 2 * ((label i).val : ℝ) + 1 := ite_eq_right hi
  have hwLower (i : Fin k) (hi : i ≠ h) : 2 * b i ≤ w i := by
    have hp : dist (mark i) (mark h) - 2 * R + 2 * b i + 2 * b h ≤ w i + w h :=
      hpairs i h hi
    have hs : 2 * R < dist (mark i) (mark h) := hsep i h hi
    linarith only [hs, hp, hw]
  have hLargest' : ((label h).val : ℝ) + 1 = k := by exact_mod_cast hLargest
  have hLargest'' : ((label h).val : ℝ) + 1 / 2 = R := by dsimp [R]; linarith
  obtain ⟨x, hx, hxLeaf, hxSmall⟩ := exists_leaf_center_of_charged_pairs tree
    (indexedTreeSpan_isCompact tree mark) (indexedTreeSpan_convex tree mark) mark
    (indexedTreeSpan_mark_mem mark) h hR.le b w hw hsep hpairs
  obtain ⟨y, hy, hyLeaf, hySmall⟩ := d.exists_projected_connecting_centre tree hsep b w h hwLower
    hx hxLeaf (fun i hi => by linarith only [hxSmall i hi])
  have hySmall' (i : Fin k) (hi : i ≠ h) :
      dist y (mark i) - R + 2 * b i ≤ 2 * ((label i).val : ℝ) + 1 :=
    (hySmall i hi).trans_eq (hwOther i hi)
  have hSlideBudget : (μ F).toReal - (Fintype.card (Fin k) : ℝ) * R + (∑ i, b i) + Bc ≤ k / 2 := by
    simpa only [Fintype.card_fin] using hBudget
  obtain ⟨z, j, newLabel, hz, hzLabel, hzReach, hzLeaf, hzSmall⟩ :=
    d.exists_improved_connecting_centre tree hsep hk rfl b hb hBc
      hSlideBudget label h hLargest'' hy hyLeaf hySmall'
  exact d.covers_of_connecting_centre tree hT hA hF hsep b hb hBc hOff hOffC hheight
    newLabel j hzLabel hz hzReach hzLeaf hzSmall

/-- §6.3 for finite metric trees, conditional on the charged odd-width
assignment. Finiteness of the leaf set suffices for the maximizing choice. -/
theorem covers_of_separated_leaves (tree : TreeMetric X)
    (hAssign : ChargedOddWidthAssignment X) {ambient : Set X}
    (hT : IsCompact ambient)
    (hA : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hLeafFinite : (leaves ambient).Finite)
    {k : ℕ} (hk : 3 ≤ k)
    (hLength : (RealTree.lengthMeasure X ambient).toReal ≤ (k : ℝ)^2)
    (mark : Fin k → X) (hLeaf : ∀ i, mark i ∈ leaves ambient)
    (hsep : ∀ i j, i ≠ j → 2 * ((k : ℝ) - 1 / 2) < dist (mark i) (mark j)) :
    Covers ambient k := by
  classical
  let R : ℝ := (k : ℝ) - 1 / 2
  let μ := RealTree.lengthMeasure X
  let L : Finset X := hLeafFinite.toFinset
  let point (f : Fin k → L) (i : Fin k) : X := f i
  let separated (f : Fin k → L) : Prop :=
    ∀ i j, i ≠ j → 2 * R < dist (point f i) (point f j)
  let admissible : Finset (Fin k → L) := Finset.univ.filter separated
  let hullLength (f : Fin k → L) : ℝ := (μ (indexedTreeSpan (point f))).toReal
  let initial (i : Fin k) : L := ⟨mark i, hLeafFinite.mem_toFinset.mpr (hLeaf i)⟩
  have hinit : initial ∈ admissible := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩
  obtain ⟨best, hbest, hmax⟩ := admissible.exists_max_image hullLength ⟨initial, hinit⟩
  have hBestLeaf (i : Fin k) : point best i ∈ leaves ambient :=
    hLeafFinite.mem_toFinset.mp (best i).property
  have hBestSep : separated best := (Finset.mem_filter.mp hbest).2
  refine covers_of_maximal_separated_leaves tree hAssign hT hA hfinite hk hLength
    (point best) hBestLeaf hBestSep (fun i y hy hsepY => ?_)
  let changed := Function.update best i ⟨y, hLeafFinite.mem_toFinset.mpr hy⟩
  have hPoint : point changed = Function.update (point best) i y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [point, changed]
    · simp [point, changed, Function.update_of_ne hj]
  have hChanged : changed ∈ admissible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ∀ j l, j ≠ l → 2 * R < dist (point changed j) (point changed l)
    rw [hPoint]
    exact hsepY
  have h := hmax changed hChanged
  change (μ (indexedTreeSpan (point changed))).toReal ≤ _ at h
  rwa [hPoint] at h

end Burning
