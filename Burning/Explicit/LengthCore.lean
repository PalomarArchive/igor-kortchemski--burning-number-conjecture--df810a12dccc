module

public import Burning.TreeDirections
public import Burning.Core
public import Burning.Geometry.CutAttachments

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- The points at which every direction of `S` has arc length at most `L - 2`.
The ambient length measure is used instead of a real-valued length function. -/
def lengthCore [MeasurableSpace X] [BorelSpace X] (S : Set X) (L : ℝ) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, RealTree.lengthMeasure X (treeDirection S x y) ≤
    ENNReal.ofReal (L - 2)}

private theorem measurableSet_treeDirection [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsClosed S) (x y : X) : MeasurableSet (treeDirection S x y) :=
  hS.measurableSet.inter
    (isOpen_lt continuous_const (RealTree.continuous_gromovProduct x y)).measurableSet

private theorem measure_descendants_add_treeDirection
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {S : Set X} (hS : IsClosed S) {r x : X} (_hx : x ∈ S) :
    μ (descendants S r x) + μ (treeDirection S x r) = μ S := by
  have hunion : descendants S r x ∪ treeDirection S x r = S := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact hz.1
    · intro hz
      by_cases hseg : x ∈ segment r z
      · exact Or.inl ⟨hz, hseg⟩
      · refine Or.inr ⟨hz, lt_of_le_of_ne (gromovProduct_nonneg ..) ?_⟩
        intro hzero
        exact hseg (RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr hzero.symm)
  have hdisj : Disjoint (descendants S r x) (treeDirection S x r) := by
    apply Set.disjoint_left.mpr
    intro z hzD hzT
    have hzero := RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hzD.2
    have ht : 0 < gromovProduct x r z := hzT.2
    rw [hzero] at ht
    exact (lt_irrefl (0 : ℝ)) ht
  calc
    _ = μ (descendants S r x ∪ treeDirection S x r) :=
      (measure_union hdisj (measurableSet_treeDirection hS x r)).symm
    _ = μ S := congrArg μ hunion

private theorem direction_backward_eq {S : Set X} (h : TreeMetric X) {r x y : X}
    (hxy : ¬ x ∈ segment r y) : treeDirection S x y = treeDirection S x r := by
  have hrg : 0 < gromovProduct x r y := by
    apply lt_of_le_of_ne (gromovProduct_nonneg ..)
    exact fun he => hxy (RealTree.mem_segment_iff_gromovProduct_eq_zero.mpr he.symm)
  ext p
  constructor
  · exact fun hp => ⟨hp.1, same_direction_trans h.1 hrg hp.2⟩
  · exact fun hp => ⟨hp.1, same_direction_trans h.1 (gromovProduct_comm x r y ▸ hrg) hp.2⟩

private theorem direction_forward_subset {S : Set X} (h : TreeMetric X) {r x y : X}
    (hrx : r ≠ x) (hxy : x ∈ segment r y) :
    treeDirection S x y ⊆ treeDirection S r x := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  change 0 < gromovProduct r x z
  have hxz : x ∈ segment r z := ancestor_of_same_direction h.1 hxy hz.2
  have heq : gromovProduct r x z = dist r x := by
    rw [gromovProduct_eq]
    have hs := mem_segment_iff.mp hxz
    linarith
  rw [heq]
  exact dist_pos.mpr hrx

private theorem measure_backward_le_of_descendants
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsCompact S) {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L)
    {r x : X} (h2 : 2 ≤ L) (hx : x ∈ S) (hxb : ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X (descendants S r x)) :
    RealTree.lengthMeasure X (treeDirection S x r) ≤ ENNReal.ofReal (L - 2) := by
  let μ := RealTree.lengthMeasure X
  have hμS : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hD : μ (descendants S r x) ≠ ∞ :=
    ((measure_mono descendants_subset).trans_lt hμS.lt_top).ne
  have hT : μ (treeDirection S x r) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hμS.lt_top).ne
  have hsum := congrArg ENNReal.toReal (measure_descendants_add_treeDirection μ hS.isClosed (r := r) hx)
  rw [ENNReal.toReal_add hD hT, hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hsum
  have hb := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hD).mpr hxb
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2)] at hb
  apply (ENNReal.toReal_le_toReal hT ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2)]
  linarith

private theorem descendants_ge_of_mem_lengthCore
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : IsCompact S) {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L)
    {r x : X} (h2 : 2 ≤ L) (hr : r ∈ S) (hx : x ∈ lengthCore S L) :
    ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X (descendants S r x) := by
  let μ := RealTree.lengthMeasure X
  apply le_of_not_gt
  intro hlt
  have hμS : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hD : μ (descendants S r x) ≠ ∞ :=
    ((measure_mono descendants_subset).trans_lt hμS.lt_top).ne
  have hT : μ (treeDirection S x r) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hμS.lt_top).ne
  have hsum := congrArg ENNReal.toReal
    (measure_descendants_add_treeDirection μ hS.isClosed (r := r) hx.1)
  rw [ENNReal.toReal_add hD hT, hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)] at hsum
  have hDreal := (ENNReal.toReal_lt_toReal hD ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2)] at hDreal
  have hbad : ENNReal.ofReal (L - 2) < μ (treeDirection S x r) := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hT).mp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2)]
    linarith
  exact hbad.not_ge (hx.2 r hr)

/-- Atomless arc length has a length-core point whenever `4 ≤ L`. -/
theorem exists_mem_lengthCore [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hne : S.Nonempty)
    {L : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L)
    (_hnull : ∀ x : X, RealTree.lengthMeasure X {x} = 0) (h4 : 4 ≤ L) :
    ∃ r, r ∈ lengthCore S L := by
  let μ := RealTree.lengthMeasure X
  obtain ⟨r₀, hr₀⟩ := hne
  have hfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hb : ENNReal.ofReal 2 ≤ μ S := by
    rw [hL]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨x, hx, hxb, hmax₀⟩ := exists_deepest_descendants μ hS hfin hr₀ hb
  have hmax (p : X) (hp : p ∈ S) (hd : dist r₀ x < dist r₀ p) :
      μ (descendants S r₀ p) < ENNReal.ofReal 2 :=
    lt_of_not_ge (fun hh => hd.not_ge (hmax₀ p hp hh))
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_cases hxy : x ∈ segment r₀ y
  · by_cases hyx : y = x
    · subst y
      have hempty : treeDirection S x x = ∅ := by
        ext z
        simp [treeDirection, gromovProduct_self_left]
      rw [hempty, measure_empty]
      exact bot_le
    exact (measure_treeDirection_le_of_deepest h μ hconv hx hy hyx hxy
      (fun p hp hdeep => hmax p hp hdeep)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [direction_backward_eq h hxy]
    exact measure_backward_le_of_descendants hS hL (by linarith) hx hxb

/-- Relative to a point of the length core, core membership is precisely having
at least two units of descendant length. -/
theorem mem_lengthCore_iff_descendants [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) {r : X}
    (hr : r ∈ lengthCore S L) {x : X} (hx : x ∈ S) :
    x ∈ lengthCore S L ↔ ENNReal.ofReal 2 ≤ RealTree.lengthMeasure X (descendants S r x) := by
  let μ := RealTree.lengthMeasure X
  constructor
  · exact descendants_ge_of_mem_lengthCore hS hL h2 hr.1
  · intro hxb
    refine ⟨hx, ?_⟩
    intro y hy
    by_cases hxy : x ∈ segment r y
    · by_cases hxr : x = r
      · subst x
        exact hr.2 y hy
      · exact (measure_mono (direction_forward_subset h (Ne.symm hxr) hxy)).trans (hr.2 x hx)
    · rw [direction_backward_eq h hxy]
      exact measure_backward_le_of_descendants hS hL (by linarith) hx hxb

/-- The length core is closed. -/
theorem isClosed_lengthCore [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (_h : TreeMetric X) {S : Set X} (hS : IsCompact S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) {r : X}
    (hr : r ∈ lengthCore S L) : IsClosed (lengthCore S L) := by
  let μ := RealTree.lengthMeasure X
  have hfin : μ S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have heq : lengthCore S L = S ∩ {x | ENNReal.ofReal 2 ≤ μ (descendants S r x)} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, (mem_lengthCore_iff_descendants _h hS hL h2 hr hx.1).mp hx⟩
    · intro hx
      exact (mem_lengthCore_iff_descendants _h hS hL h2 hr hx.1).mpr hx.2
  rw [heq]
  exact hS.isClosed.inter (isClosed_descendants_superlevel μ hS.isClosed hfin r _)

/-- The length core contains every segment between two of its points. -/
theorem segment_subset_lengthCore [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) {r : X}
    (hr : r ∈ lengthCore S L) {a b : X} (ha : a ∈ lengthCore S L)
    (hb : b ∈ lengthCore S L) : segment a b ⊆ lengthCore S L := by
  let μ := RealTree.lengthMeasure X
  intro p hp
  have hpS : p ∈ S := hconv a ha.1 b hb.1 hp
  apply (mem_lengthCore_iff_descendants h hS hL h2 hr hpS).mpr
  rcases one_endpoint_beyond h.1 hp r with hpa | hpb
  · exact ((mem_lengthCore_iff_descendants h hS hL h2 hr ha.1).mp ha).trans
      (measure_mono (descendants_antitone_along (S := S) (x := p) (y := a)
        (segment_comm a r ▸ hpa)))
  · exact ((mem_lengthCore_iff_descendants h hS hL h2 hr hb.1).mp hb).trans
      (measure_mono (descendants_antitone_along (S := S) (x := p) (y := b)
        (segment_comm b r ▸ hpb)))


private theorem measure_preconnected_compl_lengthCore_le
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) {r : X}
    (hr : r ∈ lengthCore S L) {U : Set X} (hUS : U ⊆ S)
    (hUpre : IsPreconnected U) (hUC : U ⊆ (lengthCore S L)ᶜ) (hUne : U.Nonempty) :
    RealTree.lengthMeasure X U ≤ ENNReal.ofReal 2 := by
  let μ := RealTree.lengthMeasure X
  obtain ⟨p, hpU⟩ := hUne
  have hpS : p ∈ S := hUS hpU
  have hrS : r ∈ S := hr.1
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h r p).1
  let D := dist r p
  let T := {t : ℝ | t ∈ Icc 0 D ∧ γ t ∈ U}
  let m := sInf T
  have hDT : D ∈ T := by
    refine ⟨by simp [D, dist_nonneg], ?_⟩
    simpa [D, hγ.2.1] using hpU
  have hTne : T.Nonempty := ⟨D, hDT⟩
  have hm0 : 0 ≤ m := le_csInf hTne (fun _ ht => ht.1.1)
  have hmD : m ≤ D := csInf_le (bddBelow_def.mpr ⟨0, fun _ ht => ht.1.1⟩) hDT
  have hmIcc : m ∈ Icc 0 D := ⟨hm0, hmD⟩
  have hγm : γ m ∈ segment r p := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨m, hmIcc, rfl⟩
  have hγ_segment {s t : ℝ} (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) (hst : s ≤ t) :
      γ s ∈ segment r (γ t) := by
    rw [mem_segment_iff, hγ.dist_left hs, hγ.dist_left ht,
      hγ.2.2 _ hs _ ht, abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  have hlight (q : X) (hqU : q ∈ U) (hqS : q ∈ S) :
      μ (descendants S r q) ≤ ENNReal.ofReal 2 :=
    le_of_lt (lt_of_not_ge (fun hq =>
      hUC hqU ((mem_lengthCore_iff_descendants h hS hL h2 hr hqS).mpr hq)))
  by_cases hmU : γ m ∈ U
  · have hcover : U ⊆ descendants S r (γ m) := by
      intro x hxU
      obtain ⟨q, hqrm, hqrx, hqmx⟩ := exists_triple_median h r (γ m) x
      have hqU : q ∈ U := segment_subset_of_isPreconnected h hUpre hmU hxU hqmx
      have hqrp : q ∈ segment r p := mem_segment_trans_left hqrm hγm
      rw [RealTree.segment_eq_image h.1 hγ] at hqrp
      obtain ⟨t, htIcc, hqt⟩ := hqrp
      have htT : t ∈ T := ⟨htIcc, hqt ▸ hqU⟩
      have hmt : m ≤ t := csInf_le (bddBelow_def.mpr ⟨0, fun _ ht => ht.1.1⟩) htT
      have hdist : dist r q + dist q (γ m) = m := by
        have hs := mem_segment_iff.mp hqrm
        rw [hγ.dist_left hmIcc] at hs
        exact hs
      have hqdist : dist r q = t := by rw [← hqt]; exact hγ.dist_left htIcc
      have ht_eq : t = m := by
        have hnonneg := dist_nonneg (x := q) (y := γ m)
        linarith
      have hqm : q = γ m := by
        rw [hqdist, ht_eq] at hdist
        exact dist_eq_zero.mp (by linarith [dist_nonneg (x := q) (y := γ m)])
      exact ⟨hUS hxU, hqm ▸ hqrx⟩
    exact (measure_mono hcover).trans
      (hlight (γ m) hmU (hconv r hrS p hpS hγm))
  · let I := Ioc m D
    let A : I → Set X := fun t => descendants S r (γ t.1)
    have hmemT {t : ℝ} (ht : t ∈ Ioc m D) : γ t ∈ U := by
      have htIcc : t ∈ Icc 0 D := ⟨hm0.trans ht.1.le, ht.2⟩
      obtain ⟨s, hsT, hst⟩ : ∃ s ∈ T, s < t := by
        by_contra hn
        push Not at hn
        have htm : t ≤ m := le_csInf hTne (fun b hb => hn b hb)
        exact (not_le_of_gt ht.1) htm
      have hsIcc : s ∈ Icc 0 D := hsT.1
      have hst_mem : γ t ∈ segment (γ s) p := by
        rw [mem_segment_iff, hγ.dist_right hsIcc, hγ.dist_right htIcc,
          hγ.2.2 _ hsIcc _ htIcc, abs_of_nonpos (sub_nonpos.mpr hst.le)]
        ring
      exact segment_subset_of_isPreconnected h hUpre hsT.2 hpU hst_mem
    have hanti : Antitone A := by
      intro s t hst
      apply descendants_antitone_along
      exact hγ_segment ⟨hm0.trans s.2.1.le, s.2.2⟩
        ⟨hm0.trans t.2.1.le, t.2.2⟩ hst
    have hcover : U ⊆ ⋃ t, A t := by
      intro x hxU
      obtain ⟨q, qrp, qrx, qpx⟩ := exists_triple_median h r p x
      have hqU : q ∈ U := segment_subset_of_isPreconnected h hUpre hpU hxU qpx
      rw [RealTree.segment_eq_image h.1 hγ] at qrp
      obtain ⟨t, htIcc, hqt⟩ := qrp
      have htT : t ∈ T := ⟨htIcc, hqt ▸ hqU⟩
      have hmt : m ≤ t := csInf_le (bddBelow_def.mpr ⟨0, fun _ ht => ht.1.1⟩) htT
      have hlt : m < t := by
        apply lt_of_le_of_ne hmt
        intro he
        exact hmU (he ▸ hqt ▸ hqU)
      rw [mem_iUnion]
      exact ⟨⟨t, hlt, htIcc.2⟩, ⟨hUS hxU, hqt ▸ qrx⟩⟩
    calc
      μ U ≤ μ (⋃ t, A t) := measure_mono hcover
      _ = ⨆ t, μ (A t) := hanti.measure_iUnion
      _ ≤ ENNReal.ofReal 2 := iSup_le (fun t =>
        hlight (γ t.1) (hmemT t.2) (hconv r hrS p hpS
          (by rw [RealTree.segment_eq_image h.1 hγ]
              exact ⟨t.1, ⟨hm0.trans t.2.1.le, t.2.2⟩, rfl⟩)))

/-- Every exterior component of the length core has arc length at most two. -/
theorem measure_connectedComponentIn_lengthCore_compl_le
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L) {r : X}
    (hr : r ∈ lengthCore S L) {x : X} (hx : x ∈ S \ lengthCore S L) :
    RealTree.lengthMeasure X (connectedComponentIn (S \ lengthCore S L) x) ≤
      ENNReal.ofReal 2 := by
  apply measure_preconnected_compl_lengthCore_le h hS hconv hL h2 hr
    ((connectedComponentIn_subset _ _).trans sdiff_subset) isPreconnected_connectedComponentIn
  · exact fun _ hz => (connectedComponentIn_subset _ _ hz).2
  · exact ⟨x, mem_connectedComponentIn hx⟩


end Burning
