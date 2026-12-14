module

public import Burning.CoreLeaves
public import Burning.TwoBallGrafts

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open TwoBallGrafts
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private structure DiameterGrafts (S : Set X) (u v : X) (L : ℝ) where
  feet : Finset X
  foot_mem : ∀ i : feet, (i : X) ∈ segment u v
  tip : feet → X
  tip_mem : ∀ i, tip i ∈ S
  height_le_left : ∀ i : feet, dist (i : X) (tip i) ≤ dist u (i : X)
  height_le_right : ∀ i : feet, dist (i : X) (tip i) ≤ dist v (i : X)
  sum_heights : ∑ i : feet, dist (i : X) (tip i) ≤ L - dist u v
  tip_through : ∀ (i : feet) z, z ∈ segment u v →
    dist (tip i) z = dist (tip i) i + dist (i : X) z
  outside : ∀ z ∈ S, z ∉ segment u v → ∃ i : feet,
    dist z i ≤ dist (i : X) (tip i) ∧
    ∀ c ∈ segment u v, dist z c = dist z i + dist (i : X) c

private theorem finite_diameter_grafts (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {u v : X} (hu : u ∈ span x) (hv : v ∈ span x)
    (hdiam : ∀ a ∈ span x, ∀ b ∈ span x, dist a b ≤ dist u v) :
    Nonempty (DiameterGrafts (span x) u v (spanLength x)) := by
  classical
  let S := span x
  let D := segment u v
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  obtain ⟨γ, hγ⟩ := hseg u v
  have hS : IsCompact S := RealTree.isCompact_span h.1 hseg x
  have hD : IsCompact D := by
    change IsCompact (segment u v)
    rw [RealTree.segment_eq_image h.1 hγ]
    exact isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hne : D.Nonempty := ⟨u, RealTree.left_mem_segment u v⟩
  have hconv : ∀ a ∈ D, ∀ b ∈ D, segment a b ⊆ D :=
    fun _ ha _ hb => segment_closed_under_segments h.1 ha hb
  have hDsub : D ⊆ S := RealTree.segment_subset_span h.1 hseg x hu hv
  let gate := treeProjection h hD hne hconv
  have hgate (y : X) : gate y ∈ D := treeProjection_mem h hD hne hconv y
  have hgateDist {y z : X} (hz : z ∈ D) :
      dist y z = dist y (gate y) + dist (gate y) z :=
    dist_eq_dist_treeProjection_add_dist h hD hne hconv hz
  have gate_cont : Continuous gate := (lipschitz_treeProjection h hD hne hconv).continuous
  let feet := Finset.univ.image (fun i => gate (x i))
  have hfoot (i : feet) : (i : X) ∈ D := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    rw [← hj]
    exact hgate (x j)
  let fiber (i : feet) := S ∩ gate ⁻¹' ({(i : X)} : Set X)
  have attained (i : feet) : ∃ t ∈ fiber i, IsMaxOn (dist (i : X)) (fiber i) t := by
    have hc : IsCompact (fiber i) := hS.inter_right (isClosed_singleton.preimage gate_cont)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    have hfne : (fiber i).Nonempty :=
      ⟨x j, RealTree.sample_mem_span x j, hj⟩
    exact hc.exists_isMaxOn hfne (continuous_const.dist continuous_id).continuousOn
  choose tip htip hmax using attained
  have htipgate (i : feet) : gate (tip i) = (i : X) := (htip i).2
  have htipThrough (i : feet) (z : X) (hz : z ∈ D) :
      dist (tip i) z = dist (tip i) i + dist (i : X) z := by
    simpa only [htipgate i] using (hgateDist hz : dist (tip i) z = _)
  have hleft (i : feet) : dist (i : X) (tip i) ≤ dist u i := by
    have hdu := htipThrough i u (RealTree.left_mem_segment _ _)
    have hdv := htipThrough i v (RealTree.right_mem_segment _ _)
    have hpos := mem_segment_iff.mp (hfoot i)
    linarith [hdiam (tip i) (htip i).1 v hv, dist_comm (tip i) (i : X)]
  have hright (i : feet) : dist (i : X) (tip i) ≤ dist v i := by
    have hdu := htipThrough i u (RealTree.left_mem_segment _ _)
    have hpos := mem_segment_iff.mp (hfoot i)
    linarith [hdiam (tip i) (htip i).1 u hu, dist_comm (tip i) (i : X),
      dist_comm v (i : X), dist_comm u (i : X)]
  have honly (i : feet) (y : X) (hy : y ∈ segment (i : X) (tip i)) (hyD : y ∈ D) :
      y = i := by
    have ht := htipThrough i y hyD
    have hs := mem_segment_iff.mp hy
    apply dist_eq_zero.mp
    linarith [dist_comm y (tip i), dist_comm (tip i) (i : X), dist_comm y (i : X),
      dist_nonneg (x := y) (y := (i : X))]
  have hthrough (i : feet) {y : X} (hy : y ∈ segment (i : X) (tip i)) : gate y = i :=
    treeProjection_eq_source_of_outward h hD hne hconv (hfoot i) hy (honly i)
  let arm (i : feet) := segment (i : X) (tip i) \ {(i : X)}
  have harmSub : (⋃ i, arm i) ⊆ S \ D := by
    simp only [iUnion_subset_iff]
    intro i y hy
    exact ⟨RealTree.segment_subset_span h.1 hseg x (hDsub (hfoot i)) (htip i).1 hy.1,
      fun hyD => hy.2 (honly i y hy.1 hyD)⟩
  have harmDisj : (↑(Finset.univ : Finset feet) : Set feet).PairwiseDisjoint arm := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun y hyi hyj =>
      hij (Subtype.ext ((hthrough i hyi.1).symm.trans (hthrough j hyj.1)))
  let μ := RealTree.lengthMeasure X
  have harmMass (i : feet) : μ (arm i) = ENNReal.ofReal (dist (i : X) (tip i)) := by
    have he : segment (i : X) i = {(i : X)} := by
      ext y
      rw [mem_segment_iff, mem_singleton_iff, dist_self]
      constructor
      · intro hd
        apply dist_eq_zero.mp
        linarith [dist_nonneg (x := (i : X)) (y := y), dist_nonneg (x := y) (y := (i : X))]
      · rintro rfl; simp
    have hzero : μ ({(i : X)} : Set X) = 0 := by
      rw [← he, RealTree.lengthMeasure_segment h.1 (hseg i i), dist_self, ENNReal.ofReal_zero]
    rw [show arm i = segment (i : X) (tip i) \ {(i : X)} from rfl, measure_sdiff_null hzero,
      RealTree.lengthMeasure_segment h.1 (hseg i (tip i))]
  have hμD : μ D = ENNReal.ofReal (dist u v) := RealTree.lengthMeasure_segment h.1 ⟨γ, hγ⟩
  have hμS : μ S = ENNReal.ofReal (spanLength x) := length_span h x
  have hE : dist u v ≤ spanLength x := by
    have hμ := measure_mono (μ := μ) hDsub
    rw [hμD, hμS] at hμ
    have hspan : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hspan).mp hμ
  have hmassLe : (∑ i : feet, ENNReal.ofReal (dist (i : X) (tip i))) ≤
      ENNReal.ofReal (spanLength x - dist u v) := by
    calc
      _ = ∑ i : feet, μ (arm i) := Finset.sum_congr rfl fun i _ => (harmMass i).symm
      _ = μ (⋃ i : feet, arm i) := by
        simpa using (measure_biUnion_finset harmDisj
          (fun i _ => (RealTree.measurableSet_segment ..).diff (measurableSet_singleton _))).symm
      _ ≤ μ (S \ D) := measure_mono harmSub
      _ = _ := by
        have hfin : μ D ≠ ⊤ := by rw [hμD]; exact ENNReal.ofReal_ne_top
        rw [measure_sdiff hDsub hD.isClosed.measurableSet.nullMeasurableSet hfin,
          hμS, hμD, ENNReal.ofReal_sub _ dist_nonneg]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at hmassLe
  refine ⟨⟨feet, hfoot, tip, (fun i => (htip i).1), hleft, hright,
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hE)).mp hmassLe, htipThrough, ?_⟩⟩
  intro z hz hzD
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hij⟩ := mem_iUnion.mp hi
  have hp : gate (x i) = gate z ∨ gate (x j) = gate z :=
    projection_eq_one_endpoint_of_mem_segment h hD hne hconv hij hzD
  have hzf : gate z ∈ feet := by
    rcases hp with hz' | hz'
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hz'⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hz'⟩
  let i₀ : feet := ⟨gate z, hzf⟩
  refine ⟨i₀, ?_, fun _ hc => hgateDist hc⟩
  rw [dist_comm]
  exact hmax i₀ (show z ∈ fiber i₀ from ⟨hz, rfl⟩)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem diameter_midpoint_cover (h : TreeMetric X) {S : Set X} {u v : X}
    (hu : u ∈ S) (hv : v ∈ S)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ dist u v) {w : ℝ} (hw : dist u v ≤ w)
    {m : X} (hum : dist u m = dist u v / 2) (hmv : dist m v = dist u v / 2) :
    S ⊆ Metric.closedBall m (w / 2) := by
  intro z hz
  have h₄ := h.1 u v z m
  rw [dist_comm v m, hum, hmv] at h₄
  rw [Metric.mem_closedBall]
  rcases le_max_iff.mp h₄ with h₄ | h₄
  · linarith [hdiam u hu z hz]
  · linarith [hdiam v hv z hz]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem diameter_grafts_cover (h : TreeMetric X) {S : Set X}
    {u v : X} {L : ℝ} (M : DiameterGrafts S u v L)
    (hu : u ∈ S) (hv : v ∈ S) (hD : segment u v ⊆ S)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ dist u v) {w w' : ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (hsum : dist u v ≤ w + w')
    (hfit : ∀ i : M.feet, dist u (i : X) + dist (i : X) (M.tip i) ≤ w ∨
      dist v (i : X) + dist (i : X) (M.tip i) ≤ w') :
    ∃ c ∈ S, ∃ d ∈ S, S ⊆ Metric.closedBall c (w / 2) ∪ Metric.closedBall d (w' / 2) := by
  let D := dist u v
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  have img (r : ℝ) (hr : r ∈ Icc 0 D) : γ r ∈ segment u v := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨r, hr, rfl⟩
  have hmid : D / 2 ∈ Icc 0 D := ⟨by positivity, by dsimp [D]; linarith [dist_nonneg (x := u) (y := v)]⟩
  have hmidRight : dist (γ (D / 2)) v = D / 2 := by
    rw [hγ.dist_right hmid]
    change D - D / 2 = D / 2
    ring
  by_cases hlarge : D ≤ w
  · exact ⟨γ (D / 2), hD (img _ hmid), u, hu,
      (diameter_midpoint_cover h hu hv hdiam hlarge (hγ.dist_left hmid) hmidRight).trans
        subset_union_left⟩
  by_cases hlarge' : D ≤ w'
  · exact ⟨u, hu, γ (D / 2), hD (img _ hmid),
      (diameter_midpoint_cover h hu hv hdiam hlarge' (hγ.dist_left hmid) hmidRight).trans
        subset_union_right⟩
  have hleft : w / 2 ∈ Icc 0 D := ⟨by linarith only [hw], by linarith [hw]⟩
  have hright : D - w' / 2 ∈ Icc 0 D := ⟨by linarith [hw'], by linarith only [hw']⟩
  refine ⟨γ (w / 2), hD (img _ hleft), γ (D - w' / 2), hD (img _ hright), ?_⟩
  intro z hz
  by_cases hzD : z ∈ segment u v
  · obtain ⟨s, hs, rfl⟩ := (RealTree.segment_eq_image h.1 hγ ▸ hzD : z ∈ γ '' Icc 0 D)
    by_cases hsw : s ≤ w
    · left
      rw [Metric.mem_closedBall, hγ.2.2 s hs _ hleft, abs_le]
      exact ⟨by linarith [hs.1], by linarith⟩
    · right
      rw [Metric.mem_closedBall, hγ.2.2 s hs _ hright, abs_le]
      exact ⟨by linarith, by linarith [hs.2]⟩
  · obtain ⟨i, hzi, hthrough⟩ := M.outside z hz hzD
    have hfoot := M.foot_mem i
    obtain ⟨s, hs, hi⟩ := (RealTree.segment_eq_image h.1 hγ ▸ hfoot :
      (i : X) ∈ γ '' Icc 0 D)
    have hpos : dist u (i : X) = s := by rw [← hi]; exact hγ.dist_left hs
    have hpos' : dist v (i : X) = D - s := by
      rw [dist_comm v, ← hi]
      exact hγ.dist_right hs
    rcases hfit i with hfit | hfit
    · left
      have hdist : dist (i : X) (γ (w / 2)) = |s - w / 2| := by
        rw [← hi, hγ.2.2 s hs _ hleft]
      rw [Metric.mem_closedBall, hthrough _ (img _ hleft), hdist]
      have hnear := M.height_le_left i
      rw [hpos] at hnear hfit
      have habs : |s - w / 2| ≤ w / 2 - dist (i : X) (M.tip i) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · right
      have hdist : dist (i : X) (γ (D - w' / 2)) = |s - (D - w' / 2)| := by
        rw [← hi, hγ.2.2 s hs _ hright]
      rw [Metric.mem_closedBall, hthrough _ (img _ hright), hdist]
      have hnear := M.height_le_right i
      rw [hpos'] at hnear hfit
      have habs : |s - (D - w' / 2)| ≤ w' / 2 - dist (i : X) (M.tip i) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

/-- The one- and two-ball families of the split lemma for a finite span.
Each side of the split is segment-closed and has length at most `splitLength`. -/
theorem finite_span_two_ball_of_split (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {P Q : Set X} (hunion : span x = P ∪ Q)
    (hP : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q)
    {splitLength : ℝ} (hsplitLength : 0 ≤ splitLength)
    (hplen : RealTree.lengthMeasure X P ≤ ENNReal.ofReal splitLength)
    (hqlen : RealTree.lengthMeasure X Q ≤ ENNReal.ofReal splitLength) :
    ∃ A B : ℝ, 0 ≤ B ∧ B ≤ A ∧ 3 * A + B = spanLength x ∧ A ≤ splitLength / 2 ∧
      A + B ≤ spanLength x / 2 ∧
      (∃ o ∈ span x, span x ⊆ Metric.closedBall o (A + B)) ∧
      ∀ t, 0 ≤ t → t ≤ B → ∃ c ∈ span x, ∃ d ∈ span x,
        span x ⊆ Metric.closedBall c (A + t) ∪ Metric.closedBall d (B - t) := by
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hS := RealTree.isCompact_span h.1 hseg x
  have hSne := RealTree.span_nonempty x
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hSne.prod hSne)
    (continuous_fst.dist continuous_snd).continuousOn
  have hdiam (a : X) (ha : a ∈ span x) (b : X) (hb : b ∈ span x) :
      dist a b ≤ dist u v := hmax (show (a, b) ∈ (span x) ×ˢ (span x) from ⟨ha, hb⟩)
  let D := dist u v
  have hu : u ∈ span x := huv.1
  have hv : v ∈ span x := huv.2
  let M := (finite_diameter_grafts h x hu hv hdiam).some
  let F : GraftFamily M.feet :=
    ⟨D, spanLength x - D, (fun i => dist u (i : X)), (fun i => dist (i : X) (M.tip i)),
      dist_nonneg, (fun _ => dist_nonneg), M.height_le_left,
      (fun i => by
        have hi := M.height_le_right i
        have hpos := mem_segment_iff.mp (M.foot_mem i)
        dsimp [D]
        linarith [dist_comm v (i : X)]), M.sum_heights⟩
  have hlen : F.diameter + F.offDiameter = spanLength x := by dsimp [F]; ring
  let μ := RealTree.lengthMeasure X
  have hglob : spanLength x ≤ 2 * splitLength := by
    have hsub : μ (span x) ≤ ENNReal.ofReal splitLength + ENNReal.ofReal splitLength := by
      rw [hunion]
      exact (measure_union_le _ _).trans (add_le_add hplen hqlen)
    rw [length_span h x, ← ENNReal.ofReal_add hsplitLength hsplitLength] at hsub
    have h := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hsplitLength hsplitLength)).mp hsub
    linarith
  have side (R : Set X) (hR : ∀ a ∈ R, ∀ b ∈ R, segment a b ⊆ R)
      (hRlen : μ R ≤ ENNReal.ofReal splitLength) {a b : X} (ha : a ∈ R) (hb : b ∈ R) :
      dist a b ≤ splitLength := by
    have ht := (measure_mono (μ := μ) (hR a ha b hb)).trans hRlen
    rw [RealTree.lengthMeasure_segment h.1 (hseg a b)] at ht
    exact (ENNReal.ofReal_le_ofReal_iff hsplitLength).mp ht
  have sideP {a b : X} (ha : a ∈ P) (hb : b ∈ P) : dist a b ≤ splitLength :=
    side P hP hplen ha hb
  have sideQ {a b : X} (ha : a ∈ Q) (hb : b ∈ Q) : dist a b ≤ splitLength :=
    side Q hQ hqlen ha hb
  have inSide {z : X} (hz : z ∈ span x) : z ∈ P ∨ z ∈ Q := by rwa [hunion] at hz
  have hfitBound (i : M.feet) : F.height i + min (F.position i) (F.diameter - F.position i) ≤ splitLength := by
    have hthree : D ≤ splitLength ∨ dist (M.tip i) u ≤ splitLength ∨ dist (M.tip i) v ≤ splitLength := by
      rcases inSide hu with hu | hu <;> rcases inSide hv with hv | hv <;>
        rcases inSide (M.tip_mem i) with ht | ht <;>
        first
        | exact Or.inl (sideP hu hv)
        | exact Or.inl (sideQ hu hv)
        | exact Or.inr (Or.inl (sideP ht hu))
        | exact Or.inr (Or.inl (sideQ ht hu))
        | exact Or.inr (Or.inr (sideP ht hv))
        | exact Or.inr (Or.inr (sideQ ht hv))
    have hin := mem_segment_iff.mp (M.foot_mem i)
    have hboundL := F.height_le_position i
    have hboundR := F.height_le_diameter_sub i
    have hminL := min_le_left (F.position i) (F.diameter - F.position i)
    have hminR := min_le_right (F.position i) (F.diameter - F.position i)
    rcases hthree with h₁ | h₂ | h₃
    · change F.diameter ≤ splitLength at h₁
      linarith
    · have hdist := M.tip_through i u (RealTree.left_mem_segment _ _)
      change dist (M.tip i) u = dist (M.tip i) (i : X) + dist (i : X) u at hdist
      change F.height i + min (F.position i) (F.diameter - F.position i) ≤ splitLength
      dsimp [F, D] at hminL ⊢
      linarith [dist_comm (i : X) u, dist_comm (M.tip i) (i : X)]
    · have hdist := M.tip_through i v (RealTree.right_mem_segment _ _)
      dsimp [F, D] at hminR ⊢
      linarith [dist_comm (M.tip i) (i : X)]
  obtain ⟨hB, hBA, hsum, hAsplitLength, hAB⟩ := F.radius_conditions (by simpa only [hlen] using hglob) hfitBound
  have hABdiam := F.diameter_le_two_mul_radius_add
  have hDsubset := RealTree.segment_subset_span h.1 hseg x hu hv
  have hDsum : D ≤ 2 * (F.radiusA + F.radiusB) := hABdiam
  refine ⟨F.radiusA, F.radiusB, hB, hBA, hsum.trans hlen, hAsplitLength,
    by simpa only [hlen] using hAB, ?_, ?_⟩
  · obtain ⟨o, huo, hov⟩ := h.2 u v
    have hoD : o ∈ segment u v := mem_segment_iff.mpr (by linarith)
    refine ⟨o, hDsubset hoD, ?_⟩
    have hc := diameter_midpoint_cover h hu hv hdiam hDsum huo hov
    simpa only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hc
  · intro t ht htB
    let w := 2 * (F.radiusA + t)
    let w' := 2 * (F.radiusB - t)
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hw' : 0 ≤ w' := by dsimp [w']; linarith
    have hww' : D ≤ w + w' := by dsimp [w, w']; linarith
    have place {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : D ≤ a + b) (hc : F.Covers a b) :
        ∃ c ∈ span x, ∃ d ∈ span x,
          span x ⊆ Metric.closedBall c (a / 2) ∪ Metric.closedBall d (b / 2) := by
      refine diameter_grafts_cover h M hu hv hDsubset hdiam ha hb hab (fun i => ?_)
      have hi := mem_segment_iff.mp (M.foot_mem i)
      have heq : F.diameter - F.position i = dist v (i : X) := by
        dsimp [F, D]
        linarith [dist_comm v (i : X)]
      rcases hc i with hc' | hc'
      · exact Or.inl hc'
      · rw [heq] at hc'
        exact Or.inr hc'
    rcases F.two_oriented_placements ht htB with hforward | hreverse
    · obtain ⟨c, hc, d, hd, hcover⟩ := place hw hw' hww' hforward
      refine ⟨c, hc, d, hd, ?_⟩
      simpa only [w, w', mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hcover
    · obtain ⟨c, hc, d, hd, hcover⟩ := place hw' hw (by linarith) hreverse
      refine ⟨d, hd, c, hc, ?_⟩
      rw [union_comm] at hcover
      simpa only [w, w', mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hcover

end Burning
