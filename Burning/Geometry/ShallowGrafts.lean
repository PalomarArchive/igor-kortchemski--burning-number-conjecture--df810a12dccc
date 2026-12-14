module

public import Burning.Geometry.ShallowSweep
public import Burning.Geometry.CutSavings
public import Burning.CoreLeaves
public import Burning.Length
public import Burning.TreeDecomposition

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]

/-- Length and compactness evidence for the fibres over a parametrized diameter. -/
structure ShallowDiameterBudget {S : Set X} {D H : ℝ} (A : ShallowDiameter (ι := ι) S D H) where
  diameter_nonneg : 0 ≤ D
  graft_compact : ∀ i, IsCompact (A.graft i)
  graft_segment_closed : ∀ i, ∀ x ∈ A.graft i, ∀ y ∈ A.graft i, segment x y ⊆ A.graft i
  graft_attach : ∀ i, A.line (A.position i) ∈ A.graft i
  graft_axis : ∀ i, (A.line '' Icc 0 D) ∩ A.graft i = {A.line (A.position i)}
  graft_pairwise : ∀ i j, i ≠ j → Disjoint (A.graft i) (A.graft j)
  height_le_left : ∀ i, A.height i ≤ A.position i
  height_le_right : ∀ i, A.height i ≤ D - A.position i
  length : ι → ℝ
  length_eq : ∀ i, length i = (RealTree.lengthMeasure X (A.graft i)).toReal
  graft_finite_length : ∀ i, RealTree.lengthMeasure X (A.graft i) ≠ ⊤
  height_le_length : ∀ i, A.height i ≤ length i
  cover : A.remainder Finset.univ 0 D = S
  total_length : (RealTree.lengthMeasure X S).toReal = D + ∑ i, length i

variable [CompactSpace X]

/-- A shallow compact subtree of a finite span admits the finite diameter-fibre model
used by the sweep. The list consists of the distinct gates of a generating sample. -/
theorem exists_shallowDiameterBudget (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hfin : RealTree.lengthMeasure X S ≠ ⊤)
    {n : ℕ} (sample : Fin n → X) (hSsub : S ⊆ span sample)
    {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist u v) {H : ℝ}
    (hshallow : ∀ x ∈ S, infDist x (segment u v) ≤ H) :
    ∃ (feet : Finset X) (A : ShallowDiameter (ι := ↥feet) S (dist u v) H),
      Nonempty (ShallowDiameterBudget A) := by
  classical
  obtain ⟨x, hx⟩ := exists_span_eq_of_compact_convex_subset_span h hS ⟨u,hu⟩ hSconv sample hSsub
  let D := segment u v
  let d := dist u v
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  have hD : IsCompact D := (RealTree.isClosed_segment _ _).isCompact
  have hDne : D.Nonempty := ⟨u, RealTree.left_mem_segment _ _⟩
  have hDconv : ∀ a ∈ D, ∀ b ∈ D, segment a b ⊆ D :=
    fun _ ha _ hb ↦ segment_closed_under_segments h.1 ha hb
  have hDS : D ⊆ S := hSconv u hu v hv
  let p := treeProjection h hD hDne hDconv
  have hp (z : X) : p z ∈ D := treeProjection_mem h hD hDne hDconv z
  have hg {z q : X} (hq : q ∈ D) : dist z q = dist z (p z) + dist (p z) q :=
    dist_eq_dist_treeProjection_add_dist h hD hDne hDconv hq
  have hpfix {z : X} (hz : z ∈ D) : p z = z := treeProjection_eq_self h hD hDne hDconv hz
  have hpcont : Continuous p := (lipschitz_treeProjection h hD hDne hDconv).continuous
  have hDparam : γ '' Icc 0 d = D := (RealTree.segment_eq_image h.1 hγ).symm
  let feet := Finset.univ.image (fun i ↦ p (x i))
  have hfeet (i : ↥feet) : (i : X) ∈ D := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    rw [← hj]
    exact hp (x j)
  let f (i : ↥feet) := S ∩ p ⁻¹' ({(i : X)} : Set X)
  have f_attach (i : ↥feet) : (i : X) ∈ f i := ⟨hDS (hfeet i), hpfix (hfeet i)⟩
  have f_compact (i : ↥feet) : IsCompact (f i) :=
    hS.inter_right (isClosed_singleton.preimage hpcont)
  have f_pairwise (i j : ↥feet) (hne : i ≠ j) : Disjoint (f i) (f j) := by
    apply Set.disjoint_left.mpr
    intro w hwi hwj
    exact hne (Subtype.ext ((mem_singleton_iff.mp hwi.2).symm.trans (mem_singleton_iff.mp hwj.2)))
  have f_axis (i : ↥feet) : D ∩ f i = {i.val} := by
    ext z
    constructor
    · rintro ⟨hzD, _, hz⟩
      change p z = (i : X) at hz
      rwa [hpfix hzD] at hz
    · intro hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨hfeet i, f_attach i⟩
  have f_convex (i : ↥feet) : ∀ z ∈ f i, ∀ w ∈ f i, segment z w ⊆ f i := by
    have leg {z : X} (hz : z ∈ f i) : segment z i ⊆ f i := by
      intro q hq
      have hzi : p z = (i : X) := hz.2
      have hq' : q ∈ segment z (p z) := hzi.symm ▸ hq
      have he : p q = p z := treeProjection_eq_along_projecting_segment h hD hDne hDconv hq'
      exact ⟨hSconv z hz.1 i (f_attach i).1 hq, he.trans hzi⟩
    intro z hz w hw q hq
    rcases segment_subset_union_segments h.1 z w (i : X) hq with hq | hq
    · exact leg hz hq
    · exact leg hw (segment_comm (i : X) w ▸ hq)
  have htotal : S = D ∪ ⋃ i, f i := by
    ext z
    constructor
    · intro hz
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      · have hzspan : z ∈ span x := hx ▸ hz
        obtain ⟨i, j, hzseg⟩ := mem_iUnion₂.mp hzspan
        have hgate := projection_eq_one_endpoint_of_mem_segment h hD hDne hDconv hzseg hzD
        have hzfoot : p z ∈ feet := by
          rcases hgate with hh | hh
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hh⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨p z, hzfoot⟩, hz, rfl⟩)
    · rintro (hz | hz)
      · exact hDS hz
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact hi.1
  let l (i : ↥feet) := (RealTree.lengthMeasure X (f i)).toReal
  have hf_fin (i : ↥feet) : RealTree.lengthMeasure X (f i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hAttain (i : ↥feet) : ∃ t ∈ f i, IsMaxOn (dist (i : X)) (f i) t :=
    (f_compact i).exists_isMaxOn ⟨i, f_attach i⟩
      ((continuous_const (y := (i : X))).dist continuous_id).continuousOn
  choose tip hTip hMax using hAttain
  let height (i : ↥feet) := dist (i : X) (tip i)
  let coord (i : ↥feet) := dist u (i : X)
  have hcLoc (i : ↥feet) : coord i ∈ Icc 0 d :=
    ⟨dist_nonneg, by linarith [mem_segment_iff.mp (hfeet i), dist_nonneg (x := (i : X)) (y := v)]⟩
  have hcLine (i : ↥feet) : γ (coord i) = (i : X) :=
    RealTree.eq_of_dist_add_dist h.1 hγ (mem_segment_iff.mp (hfeet i))
  have hbound (i : ↥feet) {z : X} (hz : z ∈ f i) : dist z (i : X) ≤ height i := by
    rw [dist_comm z (i : X)]
    exact hMax i hz
  have hhi (i : ↥feet) : height i ≤ coord i ∧ height i ≤ d - coord i := by
    have hgu := hg (z := tip i) (RealTree.left_mem_segment u v)
    have hgv := hg (z := tip i) (RealTree.right_mem_segment u v)
    have hpi : p (tip i) = i := (hTip i).2
    rw [hpi] at hgu hgv
    have hcoord := mem_segment_iff.mp (hfeet i)
    dsimp [height, coord, d]
    constructor
    · linarith [hdiam _ (hTip i).1 v hv, dist_comm (tip i) (i : X)]
    · linarith [hdiam _ (hTip i).1 u hu, dist_comm (tip i) (i : X), dist_comm (i : X) u]
  have hH (i : ↥feet) : height i ≤ H := by
    obtain ⟨q, hq, he⟩ := hD.exists_infDist_eq_dist hDne (tip i)
    have hh := hg (z := tip i) hq
    have hpi : p (tip i) = i := (hTip i).2
    rw [hpi] at hh
    dsimp [height]
    linarith [hshallow _ (hTip i).1, dist_nonneg (x := (i : X)) (y := q), dist_comm (i : X) (tip i)]
  have hLen (i : ↥feet) : height i ≤ l i := by
    have hsub : segment (i : X) (tip i) ⊆ f i := f_convex i _ (f_attach i) _ (hTip i)
    have hh := ENNReal.toReal_mono (hf_fin i) (measure_mono (μ := RealTree.lengthMeasure X) hsub)
    rwa [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) i (tip i)).1,
      ENNReal.toReal_ofReal dist_nonneg] at hh
  let A : ShallowDiameter (ι := ↥feet) S d H :=
    { position := coord
      height := height
      height_nonneg := fun _ ↦ dist_nonneg
      height_le := hH
      line := γ
      graft := f
      line_mem := fun t ht ↦ hDS (hDparam ▸ show γ t ∈ γ '' Icc 0 d from ⟨t, ht, rfl⟩)
      line_dist := hγ.2.2
      point_mem := fun _ ↦ inter_subset_left
      location := hcLoc
      through_dist := fun i z hz t ht ↦ by
        have hzt : γ t ∈ D := hDparam ▸ show γ t ∈ γ '' Icc 0 d from ⟨t,ht,rfl⟩
        have hg' := hg (z := z) hzt
        have hpi : p z = i := hz.2
        rw [hpi, ← hcLine i] at hg'
        rw [hγ.2.2 _ (hcLoc i) _ ht] at hg'
        exact hg'
      radius_le := fun i z hz ↦ by
        rw [hcLine]
        exact hbound i hz }
  let pieces : Option ↥feet → Set X := fun j ↦ j.elim D f
  have hmeas (i : Option ↥feet) : MeasurableSet (pieces i) := by
    cases i with
    | none => exact hD.isClosed.measurableSet
    | some i => exact (f_compact i).isClosed.measurableSet
  have hpair (i j : Option ↥feet) (he : i ≠ j) : (pieces i ∩ pieces j).Finite := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact (he rfl).elim
    · change (D ∩ f j).Finite
      rw [f_axis]
      exact finite_singleton _
    · change (f i ∩ D).Finite
      rw [inter_comm, f_axis]
      exact finite_singleton _
    · change (f i ∩ f j).Finite
      rw [Set.disjoint_iff_inter_eq_empty.mp (f_pairwise i j (fun hij ↦ he (congrArg some hij)))]
      exact finite_empty
  have hcov : (⋃ i : Option ↥feet, pieces i) = S := by
    rw [htotal]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      rcases i with _ | i
      · exact Or.inl hi
      · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨none, hz⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨some i, hi⟩
  have hpiecesFin (i : Option ↥feet) : RealTree.lengthMeasure X (pieces i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (fun _ hz ↦ hcov ▸ mem_iUnion.mpr ⟨i,hz⟩))
  have hsum := congrArg ENNReal.toReal (lengthMeasure_iUnion_sum_of_finite_inter pieces hmeas hpair)
  rw [hcov, ENNReal.toReal_sum (fun i _ ↦ hpiecesFin i), Fintype.sum_option] at hsum
  change (RealTree.lengthMeasure X S).toReal = (RealTree.lengthMeasure X D).toReal + ∑ i, l i at hsum
  rw [RealTree.lengthMeasure_segment h.1 ⟨γ,hγ⟩, ENNReal.toReal_ofReal dist_nonneg] at hsum
  refine ⟨feet, A, ⟨⟨dist_nonneg, f_compact, f_convex, fun i ↦ ?_, fun i ↦ ?_,
    f_pairwise, fun i ↦ (hhi i).1, fun i ↦ (hhi i).2, l, fun i ↦ rfl, hf_fin, hLen,
    ?_, hsum⟩⟩⟩
  · change γ (coord i) ∈ f i
    rw [hcLine]
    exact f_attach i
  · change (γ '' Icc 0 d) ∩ f i = {γ (coord i)}
    rw [hDparam, hcLine, f_axis]
  · unfold ShallowDiameter.remainder
    change (γ '' Icc 0 d) ∪ ⋃ i ∈ (Finset.univ : Finset ↥feet), f i = S
    rw [hDparam, htotal]
    simp

namespace ShallowDiameter

variable {S : Set X} {D H : ℝ} (A : ShallowDiameter (ι := ι) S D H)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The parametrized interval between the frontiers is the metric segment between
the corresponding diameter points. -/
theorem line_image_Icc (h4 : RealTree.FourPoint X) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ D) (hlr : l ≤ r) :
    A.line '' Icc l r = segment (A.line l) (A.line r) := by
  have hlD : l ∈ Icc 0 D := ⟨hl, hlr.trans hr⟩
  have hrD : r ∈ Icc 0 D := ⟨hl.trans hlr, hr⟩
  have hlen : dist (A.line l) (A.line r) = r - l := by
    rw [A.line_dist l hlD r hrD, abs_of_nonpos (sub_nonpos.mpr hlr)]
    ring
  let w (s : ℝ) := A.line (l + s)
  have hw : RealTree.IsSegment (A.line l) (A.line r) w := by
    refine ⟨by simp [w], by rw [hlen]; simp [w], ?_⟩
    intro s hs t ht
    rw [hlen] at hs ht
    have hsD : l+s ∈ Icc 0 D := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htD : l+t ∈ Icc 0 D := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change dist (A.line (l + s)) (A.line (l + t)) = _
    rw [A.line_dist _ hsD _ htD, show l + s - (l + t) = s - t by ring]
  rw [RealTree.segment_eq_image h4 hw, hlen]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t-l, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by dsimp [w]; congr 1; ring⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨l+t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

variable (B : ShallowDiameterBudget A)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem remainder_subset_shallow_tree {s : Finset ι} {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ D) :
    A.remainder s l r ⊆ S := by
  rintro z (⟨t, ht, rfl⟩ | hz)
  · exact A.line_mem t ⟨hl.trans ht.1, ht.2.trans hr⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨_, hz⟩ := mem_iUnion.mp hi
    exact A.point_mem i hz

/-- The current diameter interval and the grafts that attach to it form a
nonempty compact subtree. -/
theorem remainder_compact_convex (B : ShallowDiameterBudget A) (h4 : RealTree.FourPoint X)
    {s : Finset ι} {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ D) (hlr : l ≤ r) (hpos : ∀ i ∈ s, A.position i ∈ Icc l r) :
    IsCompact (A.remainder s l r) ∧ (A.remainder s l r).Nonempty ∧
      ∀ a ∈ A.remainder s l r, ∀ b ∈ A.remainder s l r, segment a b ⊆ A.remainder s l r := by
  let J := A.line '' Icc l r
  have hJ : J = segment (A.line l) (A.line r) := A.line_image_Icc h4 hl hr hlr
  have hJc : IsCompact J := hJ.symm ▸ (RealTree.isClosed_segment _ _).isCompact
  have hJv : ∀ a ∈ J, ∀ b ∈ J, segment a b ⊆ J := by
    rw [hJ]
    exact fun _ ha _ hb ↦ segment_closed_under_segments h4 ha hb
  refine ⟨hJc.union (isCompact_iUnion fun i ↦ isCompact_iUnion fun _ ↦ B.graft_compact i),
    ⟨A.line l, Or.inl ⟨l, left_mem_Icc.mpr hlr, rfl⟩⟩, ?_⟩
  have leg (a : X) (ha : a ∈ A.remainder s l r) :
      ∃ w ∈ J, segment a w ⊆ A.remainder s l r := by
    rcases ha with ha | ha
    · exact ⟨a, ha, fun y hy ↦ Or.inl (hJv _ ha _ ha hy)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      obtain ⟨his, hig⟩ := mem_iUnion.mp hi
      refine ⟨A.line (A.position i), ⟨A.position i, hpos i his, rfl⟩, fun y hy ↦ ?_⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨i, his, B.graft_segment_closed i _ hig _ (B.graft_attach i) hy⟩)
  intro a ha b hb z hz
  obtain ⟨x, hx, hax⟩ := leg a ha
  obtain ⟨y, hy, hby⟩ := leg b hb
  rcases segment_subset_union_segments h4 a b x hz with hz | hz
  · exact hax hz
  rcases segment_subset_union_segments h4 x b y hz with hz | hz
  · exact Or.inl (hJv _ hx _ hy hz)
  · exact hby (segment_comm y b ▸ hz)

omit [CompactSpace X] in
/-- The remaining length is the interval length plus the lengths of its surviving
grafts, counted once each. -/
theorem remainder_length (h4 : RealTree.FourPoint X) {s : Finset ι} {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ D) (hlr : l ≤ r) (hSfin : RealTree.lengthMeasure X S ≠ ⊤)
    (hseg : ∀ x y : X, ∃ γ, RealTree.IsSegment x y γ) :
    (RealTree.lengthMeasure X (A.remainder s l r)).toReal =
      r - l + ∑ i ∈ s, B.length i := by
  classical
  let J := A.line '' Icc l r
  have hJ : J = segment (A.line l) (A.line r) := A.line_image_Icc h4 hl hr hlr
  have hJsub : J ⊆ A.line '' Icc 0 D := image_mono (Icc_subset_Icc hl hr)
  have hJd : dist (A.line l) (A.line r) = r-l := by
    rw [A.line_dist l ⟨hl, hlr.trans hr⟩ r ⟨hl.trans hlr, hr⟩, abs_of_nonpos (sub_nonpos.mpr hlr)]
    ring
  let P (j : Option ↥s) := j.elim J (fun i ↦ A.graft i)
  have hP (i : Option ↥s) : MeasurableSet (P i) := by
    rcases i with _ | i
    · change MeasurableSet J
      rw [hJ]
      exact RealTree.measurableSet_segment _ _
    · exact (B.graft_compact i).isClosed.measurableSet
  have hpair (i j : Option ↥s) (hne : i ≠ j) : (P i ∩ P j).Finite := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact (hne rfl).elim
    · change (J ∩ A.graft j).Finite
      refine (finite_singleton (A.line (A.position j))).subset ?_
      rw [← B.graft_axis j]
      exact inter_subset_inter_left _ hJsub
    · change (A.graft i ∩ J).Finite
      rw [inter_comm]
      refine (finite_singleton (A.line (A.position i))).subset ?_
      rw [← B.graft_axis i]
      exact inter_subset_inter_left _ hJsub
    · change (A.graft i ∩ A.graft j).Finite
      rw [Set.disjoint_iff_inter_eq_empty.mp (B.graft_pairwise i j
        (fun he ↦ hne (congrArg some (Subtype.ext he))))]
      exact finite_empty
  have hcover : (⋃ i : Option ↥s, P i) = A.remainder s l r := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      rcases i with _ | i
      · exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, i.property, hi⟩)
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨none, hz⟩
      · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
        exact mem_iUnion.mpr ⟨some ⟨i, hi⟩, hz⟩
  have hpFin (i : Option ↥s) : RealTree.lengthMeasure X (P i) ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (measure_mono (fun _ hz ↦
      A.remainder_subset_shallow_tree hl hr (hcover ▸ mem_iUnion.mpr ⟨i, hz⟩)))
  have hsum := congrArg ENNReal.toReal (lengthMeasure_iUnion_sum_of_finite_inter P hP hpair)
  rw [hcover, ENNReal.toReal_sum (fun i _ ↦ hpFin i), Fintype.sum_option] at hsum
  change _ = (RealTree.lengthMeasure X J).toReal +
    ∑ i : ↥s, (RealTree.lengthMeasure X (A.graft i)).toReal at hsum
  rw [hJ, RealTree.lengthMeasure_segment h4 (hseg _ _), hJd, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)] at hsum
  simp_rw [← B.length_eq] at hsum
  rw [← Finset.sum_attach s]
  simpa only [Finset.attach_eq_univ] using hsum

/-- Traverse the remaining interval once, with return detours through its retained
grafts. The initial diameter half of a depth-first tour can be discarded. -/
theorem remainder_timedWalk (h : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    (hSsub : S ⊆ span sample) (hSfin : RealTree.lengthMeasure X S ≠ ⊤)
    {s : Finset ι} {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ D) (hlr : l ≤ r)
    (hpos : ∀ i ∈ s, A.position i ∈ Icc l r) :
    ∃ walk : ℝ → X, LipschitzWith 1 walk ∧
      walk '' Icc 0 (r - l + 2 * ∑ i ∈ s, B.length i) = A.remainder s l r := by
  let R := A.remainder s l r
  have hRsub := A.remainder_subset_shallow_tree (s := s) hl hr
  obtain ⟨hRc, hRne, hRconv⟩ := A.remainder_compact_convex B h.1 hl hr hlr hpos
  obtain ⟨y, hy⟩ := exists_span_eq_of_compact_convex_subset_span h hRc hRne hRconv sample (hRsub.trans hSsub)
  change R = span y at hy
  have hleft : A.line l ∈ R := Or.inl ⟨l, left_mem_Icc.mpr hlr, rfl⟩
  have hright : A.line r ∈ R := Or.inl ⟨r, right_mem_Icc.mpr hlr, rfl⟩
  obtain ⟨w, _, htail⟩ := span_timedTreeTour_via h y (hy ▸ hleft) (hy ▸ hright)
  have hD : dist (A.line l) (A.line r) = r-l := by
    rw [A.line_dist _ ⟨hl, hlr.trans hr⟩ _ ⟨hl.trans hlr, hr⟩, abs_of_nonpos (sub_nonpos.mpr hlr)]
    ring
  have hlen : spanLength y = r - l + ∑ i ∈ s, B.length i := by
    have hlen := A.remainder_length B h.1 (s := s) hl hr hlr hSfin
      (fun a b ↦ ((treeMetric_iff X).mp h a b).1)
    change (RealTree.lengthMeasure X R).toReal = _ at hlen
    rw [hy, length_span h, ENNReal.toReal_ofReal
      (show 0 ≤ spanLength y from Finset.sum_nonneg fun _ _ ↦ infDist_nonneg)] at hlen
    exact hlen
  let g : ℝ → X := w.walk
  have hg : LipschitzWith 1 g := w.unitSpeed
  have htail' : g '' Icc (r-l) (2 * (r-l + ∑ i ∈ s, B.length i)) = R := by
    rw [← hlen, ← hD]
    exact htail.trans hy.symm
  let walk (t : ℝ) := g (t + (r-l))
  have hshift : LipschitzWith 1 (fun t : ℝ ↦ t + (r-l)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show x + (r-l) - (y + (r-l)) = x - y by ring]
  refine ⟨walk, ?_, ?_⟩
  · change LipschitzWith 1 (g ∘ fun t ↦ t + (r-l))
    simpa only [one_mul] using hg.comp hshift
  · change walk '' _ = R
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← htail']
      exact ⟨t + (r-l), ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · intro hz
      change z ∈ R at hz
      rw [← htail'] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨t - (r-l), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [walk]⟩

end ShallowDiameter

end Burning
