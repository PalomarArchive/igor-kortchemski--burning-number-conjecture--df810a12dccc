/-
Appendix B.3: the mass and price bounds for a short length core.

The finite-span component decomposition is built here so that the deep-set
lemmas only have to be applied to one component at a time.
-/
module

public import Burning.Explicit.ShortCoreDeepSets
public import Burning.Explicit.ExteriorGroupPrice
public import Burning.Geometry.BranchCounts
public import Burning.Geometry.CutAttachments
public import Mathlib.Tactic

@[expose] public section

namespace Burning.PriceShort

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped BigOperators ENNReal

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- Deep points are measured from the length core.  On an exterior component,
this agrees with depth from its unique attachment point. -/
def deepRegion (P C : Set X) (τ : ℝ) : Set X :=
  {x ∈ P \ C | 1 - τ ≤ infDist x C}

private theorem unique_attachment (h : TreeMetric X) {S C : Set X} {x a b : X}
    (hCconv : ∀ p ∈ C, ∀ q ∈ C, segment p q ⊆ C)
    (ha : a ∈ closure (connectedComponentIn (S \ C) x) ∩ C)
    (hb : b ∈ closure (connectedComponentIn (S \ C) x) ∩ C) : a = b := by
  let W := connectedComponentIn (S \ C) x
  have hWconv : ∀ p ∈ W, ∀ q ∈ W, segment p q ⊆ W :=
    fun _ hp _ hq ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn hp hq
  by_contra hab
  have hd : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨p, hp, hap, hbp⟩ := exists_point_on_segment_at_dist
    h (a := a) (b := b) (t := dist a b / 2) (by positivity)
    (by linarith)
  have hpW : p ∈ W := by
    apply mem_of_interior_segment_closure h.1 hWconv ha.1 hb.1 hp
    · intro he
      rw [he, dist_self] at hap
      linarith
    · intro he
      rw [he, dist_self] at hbp
      linarith [dist_nonneg (x := a) (y := b)]
  exact (connectedComponentIn_subset _ _ hpW).2 (hCconv a ha.2 b hb.2 hp)

private theorem exists_attachment_on_segment (h : TreeMetric X)
    {S C : Set X} (_hS : IsClosed S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hC : IsClosed C)
    (hCS : C ⊆ S) {x c : X} (hx : x ∈ S \ C) (hc : c ∈ C) :
    ∃ o ∈ closure (connectedComponentIn (S \ C) x) ∩ C, o ∈ segment x c := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x c).1
  let I := Icc (0 : ℝ) (dist x c)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let γI (t : I) := γ t.val
  have hγI : Continuous γI := continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  let J := γI ⁻¹' C
  have hJ : IsCompact J := (hC.preimage hγI).isCompact
  have hJne : J.Nonempty := by
    refine ⟨⟨dist x c, right_mem_Icc.mpr dist_nonneg⟩, ?_⟩
    change γ (dist x c) ∈ C
    simpa only [hγ.2.1] using hc
  obtain ⟨t, htJ, htmin⟩ := hJ.exists_isMinOn hJne continuous_subtype_val.continuousOn
  have htpos : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro heq
    have htC : γ (t : ℝ) ∈ C := htJ
    rw [← heq, hγ.1] at htC
    exact hx.2 htC
  have hpath (s : ℝ) (hs : s ∈ I) : γ s ∈ S := by
    apply hSconv x hx.1 c (hCS hc)
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨s, hs, rfl⟩
  have hbefore (s : ℝ) (hs₀ : 0 ≤ s) (hst : s < (t : ℝ)) :
      γ s ∈ connectedComponentIn (S \ C) x := by
    have hsI : s ∈ I := ⟨hs₀, hst.le.trans t.property.2⟩
    have hpc : IsPreconnected (γ '' Icc (0 : ℝ) s) :=
      isPreconnected_Icc.image γ (hγ.continuousOn.mono (Icc_subset_Icc_right hsI.2))
    have hxImg : x ∈ γ '' Icc (0 : ℝ) s := ⟨0, left_mem_Icc.mpr hs₀, hγ.1⟩
    have hsub : γ '' Icc (0 : ℝ) s ⊆ S \ C := by
      rintro y ⟨w, hw, rfl⟩
      have hwI : w ∈ I := ⟨hw.1, hw.2.trans hsI.2⟩
      refine ⟨hpath w hwI, fun hwC ↦ ?_⟩
      have hmin : (t : ℝ) ≤ w := htmin (show (⟨w,hwI⟩ : I) ∈ J from hwC)
      exact (not_le_of_gt (hw.2.trans_lt hst)) hmin
    exact hpc.subset_connectedComponentIn hxImg hsub
      ⟨s, right_mem_Icc.mpr hs₀, rfl⟩
  refine ⟨γ (t : ℝ), ⟨?_, htJ⟩, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let d : ℝ := min ((t : ℝ) / 2) (ε / 2)
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hdt : d ≤ (t : ℝ) / 2 := min_le_left _ _
    have hdε : d ≤ ε / 2 := min_le_right _ _
    let s : ℝ := (t : ℝ) - d
    have hs₀ : 0 ≤ s := by dsimp [s]; linarith
    have hst : s < (t : ℝ) := by dsimp [s]; linarith
    refine ⟨γ s, hbefore s hs₀ hst, ?_⟩
    rw [hγ.2.2 _ t.property _ ⟨hs₀, hst.le.trans t.property.2⟩,
      abs_of_nonneg (by linarith)]
    dsimp [s]
    linarith
  · rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨(t : ℝ), t.property, rfl⟩

private theorem exists_leaf_of_single_attachment (h : TreeMetric X)
    {S C : Set X} (hS : IsClosed S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hC : IsClosed C)
    {x a : X} (hx : x ∈ S \ C)
    (ha : a ∈ closure (connectedComponentIn (S \ C) x) ∩ C)
    (honly : closure (connectedComponentIn (S \ C) x) ∩ C ⊆ {a}) :
    ∃ y ∈ connectedComponentIn (S \ C) x, y ∈ leaves S := by
  let W := connectedComponentIn (S \ C) x
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hcl : IsCompact (closure W) := isClosed_closure.isCompact
  obtain ⟨y, hy, hmax⟩ := hcl.exists_isMaxOn ⟨x, subset_closure hxW⟩
    ((continuous_const (y := a)).dist continuous_id).continuousOn
  have hxne : a ≠ x := fun he ↦ hx.2 (he ▸ ha.2)
  have hxy : dist a x ≤ dist a y := hmax (subset_closure hxW)
  have hya : y ≠ a := by
    intro he
    rw [he, dist_self] at hxy
    exact (not_le_of_gt (dist_pos.mpr hxne)) hxy
  have hyS : y ∈ S := closure_minimal
    (fun _ hw ↦ (connectedComponentIn_subset _ _ hw).1) hS hy
  have hyC : y ∉ C := fun h ↦ hya (mem_singleton_iff.mp (honly ⟨hy, h⟩))
  have hyW : y ∈ W := mem_connectedComponentIn_of_mem_closure hx ⟨hyS, hyC⟩ hy
  have endpoint_eq {z : X} (hz : z ∈ S) (hyaz : y ∈ segment z a) : y = z := by
    by_contra hne
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl y hyC
    let t := min (dist y z) d / 2
    have hdpos : 0 < dist y z := dist_pos.mpr hne
    have ht₀ : 0 < t := by dsimp [t]; positivity
    have ht : t ≤ dist y z := by
      dsimp [t]
      linarith [min_le_left (dist y z) d, dist_nonneg (x := y) (y := z)]
    have htδ : t < d := by dsimp [t]; linarith [min_le_right (dist y z) d]
    obtain ⟨p, hp, hyp, hpz⟩ := exists_point_on_segment_at_dist h ht₀.le ht
    have hpS := hSconv y hyS z hz hp
    have hpre : IsPreconnected (segment y p) := by
      obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h y p).1
      rw [RealTree.segment_eq_image h.1 hγ]
      exact isPreconnected_Icc.image _ hγ.continuousOn
    have hseg : segment y p ⊆ S \ C := by
      intro q hq
      refine ⟨hSconv y hyS p hpS hq, hball (mem_ball.mpr ?_)⟩
      have hq' := mem_segment_iff.mp hq
      linarith [dist_nonneg (x := q) (y := p), dist_comm q y]
    have hpW : p ∈ W := by
      have hpW' := hpre.subset_connectedComponentIn (RealTree.left_mem_segment y p) hseg
        (RealTree.right_mem_segment y p)
      rwa [← connectedComponentIn_eq hyW] at hpW'
    have hfp : dist a p ≤ dist a y := hmax (subset_closure hpW)
    have hdist := mem_segment_iff.mp hyaz
    linarith [dist_triangle a y p, dist_triangle a p z, dist_comm a y,
      dist_comm a z, dist_comm z y]
  refine ⟨y, hyW, hyS, fun p hp q hq hseg ↦ ?_⟩
  rcases one_endpoint_beyond h.1 hseg a with hp' | hq'
  · exact Or.inl (endpoint_eq hp hp')
  · exact Or.inr (endpoint_eq hq hq')

/-- A compact convex core in a finite span has only finitely many exterior
components. -/
theorem finite_exterior_components (h : TreeMetric X) {S C : Set X}
    (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hC : IsClosed C) (hCS : C ⊆ S) (hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C)
    (hCne : C.Nonempty) {n : ℕ} (sample : Fin (n + 1) → X) (hSpan : S = span sample) :
    ∃ E : Finset (Set X), (↑E : Set (Set X)) =
      (connectedComponentIn (S \ C)) '' (S \ C) := by
  classical
  obtain ⟨L, hL, _⟩ := exists_exact_leaf_sample h.1 hS hSconv sample hSpan
  let E := L.image fun y ↦ if hy : y ∈ S \ C then connectedComponentIn (S \ C) y else ∅
  have hsub : (connectedComponentIn (S \ C)) '' (S \ C) ⊆ ↑E := by
    rintro W ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := hCne
    obtain ⟨a, ha, _⟩ := exists_attachment_on_segment h hS.isClosed hSconv hC hCS hx hc
    have honly : closure (connectedComponentIn (S \ C) x) ∩ C ⊆ {a} := by
      intro b hb
      exact mem_singleton_iff.mpr (unique_attachment h hCconv hb ha)
    obtain ⟨y, hy, hyLeaf⟩ := exists_leaf_of_single_attachment h hS.isClosed hSconv hC hx ha honly
    have hyC : y ∉ C := (connectedComponentIn_subset _ _ hy).2
    have hyL : y ∈ L := by
      rw [← Finset.mem_coe, hL]
      exact hyLeaf
    change connectedComponentIn (S \ C) x ∈ L.image
      (fun y ↦ if hy : y ∈ S \ C then connectedComponentIn (S \ C) y else ∅)
    apply Finset.mem_image.mpr
    refine ⟨y, hyL, ?_⟩
    rw [dite_eq_left ⟨(connectedComponentIn_subset _ _ hy).1, hyC⟩]
    exact (connectedComponentIn_eq hy).symm
  have hfin : ((connectedComponentIn (S \ C)) '' (S \ C)).Finite :=
    E.finite_toSet.subset hsub
  exact ⟨hfin.toFinset, hfin.coe_toFinset⟩

private theorem exterior_component_length_pos [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S C : Set X}
    (_hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hC : IsClosed C) (hCS : C ⊆ S) {x c : X} (hx : x ∈ S \ C) (hc : c ∈ C)
    (hfin : RealTree.lengthMeasure X S ≠ ∞) :
    0 < (RealTree.lengthMeasure X (connectedComponentIn (S \ C) x)).toReal := by
  let μ := RealTree.lengthMeasure X
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hx.2
  let t := min (dist x c) d / 2
  have hxc : 0 < dist x c := dist_pos.mpr fun he ↦ hx.2 (he ▸ hc)
  have ht : 0 < t := by dsimp [t]; positivity
  have htc : t ≤ dist x c := by
    dsimp [t]
    linarith [min_le_left (dist x c) d, dist_nonneg (x := x) (y := c)]
  have htd : t < d := by dsimp [t]; linarith [min_le_right (dist x c) d]
  obtain ⟨p, hp, hxp, hpx⟩ := exists_point_on_segment_at_dist h ht.le htc
  have hpS := hSconv x hx.1 c (hCS hc) hp
  have hpre : IsPreconnected (segment x p) := by
    obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x p).1
    rw [RealTree.segment_eq_image h.1 hγ]
    exact isPreconnected_Icc.image _ hγ.continuousOn
  have hseg : segment x p ⊆ S \ C := by
    intro q hq
    refine ⟨hSconv x hx.1 p hpS hq, hball (mem_ball.mpr ?_)⟩
    have hq' := mem_segment_iff.mp hq
    linarith [dist_nonneg (x := q) (y := p), dist_comm q x]
  have hpW : p ∈ connectedComponentIn (S \ C) x :=
    hpre.subset_connectedComponentIn (RealTree.left_mem_segment x p) hseg
      (RealTree.right_mem_segment x p)
  have hsub : segment x p ⊆ connectedComponentIn (S \ C) x :=
    segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hx) hpW
  have hmono := measure_mono (μ := μ) hsub
  rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x p).1, hxp] at hmono
  have hpos : 0 < μ (connectedComponentIn (S \ C) x) :=
    (ENNReal.ofReal_pos.mpr ht).trans_le hmono
  have hfin' : μ (connectedComponentIn (S \ C) x) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
  exact ENNReal.toReal_pos hpos.ne' hfin'

theorem price_short_general [MeasurableSpace X] [BorelSpace X]
    (tree : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {n : ℕ} (sample : Fin (n + 1) → X) {S : Set X} (hSpan : S = span sample)
    {L δ h : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h8 : 8 < L)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 10 ^ (-35 : ℤ))
    (hsat : L - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (hh : 2 * 10 ^ (-15 : ℤ) ≤ h) (hhsmall : h ≤ 10 ^ (-7 : ℤ))
    (hdiam : Metric.diam (lengthCore S L) < h) :
    σ.real (S \ deepRegion S (lengthCore S L) (4 * h)) ≤ 2 ∧
      (10 ^ (15 : ℕ) ≤ L →
        (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * (4 * h)) := by
  classical
  let C := lengthCore S L
  let τ := 4 * h
  let N := fun s ↦ max (M s) 0
  have hS : IsCompact S := by
    rw [hSpan]
    exact RealTree.isCompact_span tree.1 (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) sample
  have hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S := by
    rw [hSpan]
    exact fun _ ha _ hb ↦ RealTree.segment_subset_span tree.1
      (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) sample ha hb
  have hSne : S.Nonempty := by
    rw [hSpan]
    exact ⟨sample 0, RealTree.sample_mem_span sample 0⟩
  obtain ⟨r, hr⟩ := exists_mem_lengthCore tree hS hSconv hSne hL
    (skeletal_length_singleton tree) (by linarith)
  have hCclosed : IsClosed C := isClosed_lengthCore tree hS hL (by linarith) hr
  have hCcompact : IsCompact C := hCclosed.isCompact
  have hCS : C ⊆ S := fun _ hz ↦ hz.1
  have hCconv : ∀ a ∈ C, ∀ b ∈ C, segment a b ⊆ C :=
    fun _ ha _ hb ↦ segment_subset_lengthCore tree hS hSconv hL (by linarith) hr ha hb
  have hh0 : 0 < h := by
    have hh' := hh
    norm_num [zpow_neg, zpow_natCast] at hh' ⊢
    linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτsmall : τ ≤ 1 / 4 := by
    have hh' := hhsmall
    norm_num [zpow_neg, zpow_natCast] at hh' ⊢
    dsimp [τ]
    linarith
  have hτle : τ ≤ 1 := hτsmall.trans (by norm_num)
  have hscale : δ ≤ (τ / 4) ^ 2 * L := by
    have hh' := hh
    norm_num [zpow_neg, zpow_natCast] at hh' ⊢
    have hhsq : (2 / 10 ^ 15 : ℝ) ^ 2 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
    have hmul := mul_le_mul_of_nonneg_right hhsq (show 0 ≤ L by linarith)
    have hconst : (10 : ℝ) ^ (-35 : ℤ) ≤ (2 / 10 ^ 15) ^ 2 * 8 := by
      norm_num [zpow_neg, zpow_natCast]
    have hb : δ ≤ h ^ 2 * L := hδsmall.trans (hconst.trans (hmul.trans' (by nlinarith [h8])))
    dsimp [τ]
    convert hb using 1
    ring
  have hfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hLpos : 0 < L := by linarith
  have hquadM : ∀ q ∈ Ioo (0 : ℝ) 1,
      (1 - δ / L) * q ^ 2 ≤ PriceCalculus.primitive M q := by
    intro q hq
    have hqL : 2 * q ≤ L := by nlinarith [hq.1, hq.2]
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let : Nonempty S := hSne.to_subtype
    have hquad0 := mass_bound_subtree_of_finiteAtomic tree hS hSne hSconv σ hprice hInt
      (finiteAtomicEstimate (treeMetric_subtype tree hSconv)) hfin hq.1 hq.2.le (by
        rwa [hL, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)])
    rw [hL, ENNReal.toReal_ofReal hLpos.le] at hquad0
    have hmul := mul_le_mul_of_nonneg_right hsat (sq_nonneg q)
    rw [show 1 - δ / L = (L - δ) / L by field_simp, div_mul_eq_mul_div]
    exact (div_le_iff₀ hLpos).mpr (by nlinarith only [hquad0, hmul])
  have hNmono : Monotone N := hmono.max monotone_const
  have hNnonneg : ∀ s, 0 ≤ N s := fun _ ↦ le_max_right _ _
  have hNM : ∀ s ∈ Ioo (0 : ℝ) 1, N s = M s := by
    intro s hs
    obtain ⟨c, hc⟩ := hSne
    exact max_eq_left ((ENNReal.toReal_nonneg.trans (hprice c hc s hs)))
  have hNprimitive : ∀ q ∈ Ioc (0 : ℝ) 1,
      PriceCalculus.primitive N q = PriceCalculus.primitive M q := by
    intro q hq
    unfold PriceCalculus.primitive
    apply intervalIntegral.integral_congr_Ioo_of_le hq.1.le
    intro s hs
    exact hNM s ⟨hs.1, hs.2.trans_le hq.2⟩
  have hNbudget : PriceCalculus.primitive N 1 ≤ 1 := by
    rw [hNprimitive 1 ⟨zero_lt_one, le_rfl⟩]
    exact hbudget
  have hNquad : ∀ q ∈ Ioo (0 : ℝ) 1,
      (1 - δ / L) * q ^ 2 ≤ PriceCalculus.primitive N q := by
    intro q hq
    rw [hNprimitive q ⟨hq.1, hq.2.le⟩]
    exact hquadM q hq
  have hNprice : ∀ c ∈ S, ∀ q ∈ Ioo (0 : ℝ) 1, (σ (closedBall c q)).toReal ≤ N q := by
    intro c hc q hq
    rw [hNM q hq]
    exact hprice c hc q hq
  obtain ⟨E, hE⟩ := finite_exterior_components tree hS hSconv hCclosed hCS hCconv
    ⟨r, hr⟩ sample hSpan
  let U : ↥E → Set X := fun i ↦ i.1
  have hrep (i : ↥E) : ∃ x ∈ S \ C, U i = connectedComponentIn (S \ C) x := by
    have hi : (i : Set X) ∈ (connectedComponentIn (S \ C)) '' (S \ C) := by
      rw [← hE]
      exact i.property
    obtain ⟨x, hx, hxi⟩ := hi
    exact ⟨x, hx, hxi.symm⟩
  choose rep hrepS hrepU using hrep
  have ho (i : ↥E) : ∃ o, o ∈ closure (U i) ∩ C := by
    rw [hrepU i]
    obtain ⟨o, ho, _⟩ := exists_attachment_on_segment tree hS.isClosed hSconv hCclosed hCS
      (hrepS i) hr
    exact ⟨o, ho⟩
  choose o ho using ho
  have hUSub (i : ↥E) : U i ⊆ S \ C := by
    rw [hrepU i]
    exact connectedComponentIn_subset _ _
  have hUx (i : ↥E) : rep i ∈ U i := by
    rw [hrepU i]
    exact mem_connectedComponentIn (hrepS i)
  have hgate (i : ↥E) {z c : X} (hz : z ∈ U i) (hc : c ∈ C) :
      dist z c = dist z (o i) + dist (o i) c := by
    obtain ⟨p, hp, hpc⟩ := exists_attachment_on_segment tree hS.isClosed hSconv hCclosed hCS
      (hUSub i hz) hc
    have hzi' : z ∈ connectedComponentIn (S \ C) (rep i) := by rwa [← hrepU i]
    have hUi : U i = connectedComponentIn (S \ C) z :=
      (hrepU i).trans (connectedComponentIn_eq hzi')
    have ho' := ho i
    rw [hUi] at ho'
    have heq := unique_attachment (x := z) (a := p) (b := o i) tree hCconv hp ho'
    have hd := mem_segment_iff.mp hpc
    rw [heq] at hd
    linarith
  have hinfDist (i : ↥E) {z : X} (hz : z ∈ U i) : infDist z C = dist (o i) z := by
    apply le_antisymm
    · simpa only [dist_comm] using infDist_le_dist_of_mem (ho i).2
    · obtain ⟨c, hc, hdist⟩ := hCcompact.exists_infDist_eq_dist ⟨r, hr⟩ z
      rw [hdist, hgate i hz hc, dist_comm z (o i)]
      linarith [dist_nonneg (x := o i) (y := c)]
  have hcover : S ⊆ C ∪ ⋃ i, U i := by
    intro z hz
    by_cases hzC : z ∈ C
    · exact Or.inl hzC
    · apply Or.inr
      let W := connectedComponentIn (S \ C) z
      have hW : W ∈ E := by
        change connectedComponentIn (S \ C) z ∈ E
        rw [← Finset.mem_coe, hE]
        exact ⟨z, ⟨hz, hzC⟩, rfl⟩
      exact mem_iUnion.mpr ⟨⟨W, hW⟩, mem_connectedComponentIn ⟨hz, hzC⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    apply hij
    apply Subtype.ext
    change U i = U j
    rw [hrepU i, hrepU j]
    have hzi' : z ∈ connectedComponentIn (S \ C) (rep i) := by rwa [← hrepU i]
    have hzj' : z ∈ connectedComponentIn (S \ C) (rep j) := by rwa [← hrepU j]
    have ei : connectedComponentIn (S \ C) (rep i) = connectedComponentIn (S \ C) z :=
      connectedComponentIn_eq hzi'
    have ej : connectedComponentIn (S \ C) (rep j) = connectedComponentIn (S \ C) z :=
      connectedComponentIn_eq hzj'
    exact ei.trans ej.symm
  have hdeepUnion : (⋃ i, ShortCoreDeepSets.deepSet (U i) (o i) τ) = deepRegion S C τ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨(hUSub i hi.1), by rw [hinfDist i hi.1]; exact hi.2⟩
    · intro hz
      have hW : connectedComponentIn (S \ C) z ∈ E := by
        rw [← Finset.mem_coe, hE]
        exact ⟨z, hz.1, rfl⟩
      let i : ↥E := ⟨connectedComponentIn (S \ C) z, hW⟩
      apply mem_iUnion.mpr
      refine ⟨i, mem_connectedComponentIn hz.1, ?_⟩
      rw [← hinfDist i (mem_connectedComponentIn hz.1)]
      exact hz.2
  have hdiamτ : Metric.diam C < τ / 4 := by
    dsimp [τ, C]
    convert hdiam using 1
    ring
  have houtside : σ.real (S \ ⋃ i, ShortCoreDeepSets.deepSet (U i) (o i) τ) ≤ 2 := by
    apply ShortCoreDeepSets.outside_deepSets_mass_le_two σ U o hr (fun i ↦ (ho i).2)
      (fun x hx y hy ↦ (Metric.dist_le_diam_of_mem hCcompact.isBounded hx hy).trans_lt hdiamτ)
      hτ hτle hcover hLpos hδ hscale hNmono (hNprice r hr.1 (1 - 3 * τ / 4)
        ⟨by dsimp [τ]; nlinarith, by dsimp [τ]; nlinarith⟩) hNbudget
    exact hNquad (1 - 3 * τ / 4) ⟨by dsimp [τ]; nlinarith, by dsimp [τ]; nlinarith⟩
  have houtDeep : σ.real (S \ deepRegion S C τ) ≤ 2 := by rwa [← hdeepUnion]
  refine ⟨houtDeep, fun hLlarge ↦ ?_⟩
  have hclosure (i : ↥E) : closure (U i) = insert (o i) (U i) := by
    ext z
    constructor
    · intro hz
      by_cases hzC : z ∈ C
      · apply mem_insert_iff.mpr (Or.inl ?_)
        apply unique_attachment (x := rep i) (a := z) (b := o i) tree hCconv
        · exact ⟨by rwa [← hrepU i], hzC⟩
        · exact hrepU i ▸ (ho i)
      · apply mem_insert_iff.mpr (Or.inr ?_)
        rw [hrepU i]
        have hzS : z ∈ S := closure_minimal ((hUSub i).trans sdiff_subset) hS.isClosed hz
        have hzmem := mem_connectedComponentIn_of_mem_closure (U := S \ C) (x := rep i) (y := z)
          (hrepS i) ⟨hzS, hzC⟩ (by rwa [← hrepU i])
        exact hzmem
    · intro hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · exact (ho i).1
      · exact subset_closure hz
  have hUmeas (i : ↥E) : MeasurableSet (U i) := by
    have heq : U i = closure (U i) \ {o i} := by
      rw [hclosure i]
      ext z
      constructor
      · intro hz
        exact ⟨mem_insert_iff.mpr (Or.inr hz), fun he ↦ (hUSub i hz).2 (he ▸ (ho i).2)⟩
      · rintro ⟨hz, hzo⟩
        rcases mem_insert_iff.mp hz with rfl | hz
        · exact (hzo rfl).elim
        · exact hz
    rw [heq]
    exact isClosed_closure.measurableSet.diff (measurableSet_singleton _)
  have hspanExists (i : ↥E) : ∃ y : Fin (n + 1) → X, closure (U i) = span y := by
    have hWconv : ∀ a ∈ U i, ∀ b ∈ U i, segment a b ⊆ U i := by
      intro a ha b hb
      rw [hrepU i] at ha hb ⊢
      exact segment_subset_of_isPreconnected tree isPreconnected_connectedComponentIn ha hb
    apply exists_span_eq_of_compact_convex_subset_span tree isClosed_closure.isCompact
      ⟨o i, (ho i).1⟩
      (fun _ ha _ hb ↦ segment_subset_closure_of_segment_closed tree.1 hWconv ha hb) sample
    rw [← hSpan]
    exact closure_minimal ((hUSub i).trans sdiff_subset) hS.isClosed
  choose componentSample hcomponentSample using hspanExists
  have hmeasureInsert (i : ↥E) : RealTree.lengthMeasure X (insert (o i) (U i)) =
      RealTree.lengthMeasure X (U i) := by
    rw [show insert (o i) (U i) = {o i} ∪ U i from rfl,
      measure_union (Set.disjoint_singleton_left.mpr fun hz ↦ (hUSub i hz).2 (ho i).2)
        (hUmeas i), skeletal_length_singleton tree, zero_add]
  have hlenSpan (i : ↥E) : spanLength (componentSample i) =
      (RealTree.lengthMeasure X (U i)).toReal := by
    have hl := length_span tree (componentSample i)
    rw [← hcomponentSample i, hclosure i, hmeasureInsert i] at hl
    have hnonneg : 0 ≤ spanLength (componentSample i) :=
      Finset.sum_nonneg fun _ _ ↦ infDist_nonneg
    calc
      _ = (ENNReal.ofReal (spanLength (componentSample i))).toReal :=
        (ENNReal.toReal_ofReal hnonneg).symm
      _ = _ := congrArg ENNReal.toReal hl.symm
  have hlenPos (i : ↥E) : 0 < spanLength (componentSample i) := by
    rw [hlenSpan i, hrepU i]
    exact exterior_component_length_pos tree hS.isClosed hSconv hCclosed hCS (hrepS i) hr hfin
  have hlenTwo (i : ↥E) : spanLength (componentSample i) ≤ 2 := by
    rw [hlenSpan i, hrepU i]
    exact ShortCoreDeepSets.lengthCore_exterior_length_le_two tree hS hSconv hL
      (by linarith) hr (hrepS i)
  have hYcompact (i : ↥E) : IsCompact (ShortCoreDeepSets.deepSet (U i) (o i) τ) := by
    have heq : ShortCoreDeepSets.deepSet (U i) (o i) τ =
        closure (U i) ∩ {z | 1 - τ ≤ dist (o i) z} := by
      ext z
      constructor
      · exact fun hz ↦ ⟨subset_closure hz.1, hz.2⟩
      · rintro ⟨hz, hzdeep⟩
        have hzU : z ∈ U i := by
          rw [hclosure i] at hz
          rcases mem_insert_iff.mp hz with rfl | hz
          · change 1 - τ ≤ dist (o i) (o i) at hzdeep
            rw [dist_self] at hzdeep
            linarith
          · exact hz
        exact ⟨hzU, hzdeep⟩
    rw [heq]
    exact isClosed_closure.isCompact.inter_right
      (isClosed_le continuous_const (continuous_const.dist continuous_id))
  let a : ↥E → ℝ := fun i ↦ spanLength (componentSample i)
  let V := ⋃ i, U i
  have hVmeas : MeasurableSet V := MeasurableSet.iUnion hUmeas
  have hVC : Disjoint C V := by
    apply Set.disjoint_left.mpr
    intro z hzC hzV
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzV
    exact (hUSub i hzi).2 hzC
  have hunion : C ∪ V = S := by
    apply Subset.antisymm
    · exact union_subset hCS (iUnion_subset fun i ↦ (hUSub i).trans sdiff_subset)
    · intro z hz
      rcases hcover hz with hzC | hzV
      · exact Or.inl hzC
      · exact Or.inr hzV
  have hmeasure : RealTree.lengthMeasure X C + RealTree.lengthMeasure X V =
      RealTree.lengthMeasure X S := by
    rw [← measure_union hVC hVmeas, hunion]
  have hCfin : RealTree.lengthMeasure X C ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono hCS)
  have hVfin : RealTree.lengthMeasure X V ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono (hunion ▸ subset_union_right))
  have hVsum : (RealTree.lengthMeasure X V).toReal = ∑ i, a i := by
    have hm : RealTree.lengthMeasure X V = ∑ i, RealTree.lengthMeasure X (U i) := by
      dsimp [V]
      rw [measure_iUnion hdisj hUmeas, tsum_fintype]
      rfl
    calc
      _ = (∑ i, RealTree.lengthMeasure X (U i)).toReal := congrArg ENNReal.toReal hm
      _ = ∑ i, (RealTree.lengthMeasure X (U i)).toReal := ENNReal.toReal_sum
        (fun i _ ↦ ne_top_of_le_ne_top hfin
          (measure_mono ((hUSub i).trans sdiff_subset)))
      _ = ∑ i, a i := Finset.sum_congr rfl fun i _ ↦ (hlenSpan i).symm
  have hLsum : L = (RealTree.lengthMeasure X C).toReal + ∑ i, a i := by
    rw [← hVsum, ← ENNReal.toReal_add hCfin hVfin, hmeasure, hL,
      ENNReal.toReal_ofReal hLpos.le]
  have hnonempty : Nonempty ↥E := by
    by_contra hn
    let _ : IsEmpty ↥E := not_nonempty_iff.mp hn
    have hVempty : V = ∅ := by
      dsimp [V]
      exact iUnion_of_empty _
    have hno : σ.real (S \ ⋃ i, ShortCoreDeepSets.deepSet (U i) (o i) τ) ≤ 2 := houtside
    simp only [iUnion_of_empty, Set.sdiff_empty] at hno
    change (σ S).toReal ≤ 2 at hno
    have hδ' := hδsmall
    norm_num [zpow_neg, zpow_natCast] at hδ'
    have hL' : (10 : ℝ) ^ (15 : ℕ) ≤ L := hLlarge
    norm_num at hL'
    linarith
  let i0 : ↥E := Classical.choice hnonempty
  let b : ↥E → ℝ := fun i ↦ a i + if i = i0 then L - ∑ j, a j else 0
  have hbsum : ∑ i, b i = L := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  obtain ⟨i, hi⟩ := ShortCoreDeepSets.exists_deepSet_mass (P := S) (L := L) (τ := τ) (δ := δ) σ
    (fun i ↦ ShortCoreDeepSets.deepSet (U i) (o i) τ) U b (fun j ↦ (hYcompact j).isClosed.measurableSet)
    (fun i ↦ fun _ hz ↦ hz.1) (fun i ↦ (hUSub i).trans sdiff_subset) hdisj hbsum hsat
    houtside (by
      have hδ' := hδsmall
      norm_num [zpow_neg, zpow_natCast] at hδ'
      linarith) (by
      have hL' : (10 : ℝ) ^ (15 : ℕ) ≤ L := hLlarge
      have hh' := hh
      norm_num [zpow_neg, zpow_natCast] at hh'
      norm_num at hL'
      have hp := mul_nonneg (sub_nonneg.mpr hL') (sub_nonneg.mpr hh')
      dsimp [τ]
      nlinarith)
  have hmass : (1 - τ) * spanLength (componentSample i) ≤
      σ.real (ShortCoreDeepSets.deepSet (U i) (o i) τ) := by
    have hab : a i ≤ b i := by
      dsimp [a, b]
      by_cases he : i = i0
      · subst i
        simp only [↓reduceIte]
        have hcnonneg : 0 ≤ (RealTree.lengthMeasure X C).toReal := ENNReal.toReal_nonneg
        change spanLength (componentSample i0) ≤ spanLength (componentSample i0) + (L - ∑ j, a j)
        rw [hLsum]
        linarith
      · simp [he]
    exact (mul_le_mul_of_nonneg_left hab (by linarith)).trans hi
  have hmasspos : 0 < σ.real (ShortCoreDeepSets.deepSet (U i) (o i) τ) :=
    (mul_pos (by linarith) (hlenPos i)).trans_le hmass
  have hYne : (ShortCoreDeepSets.deepSet (U i) (o i) τ).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at hmasspos
    simp at hmasspos
  obtain ⟨x, hx, y, hy, J, hxy, hJ, hslack, hcoverY, hJbound, hint⟩ :=
    ShortCoreDeepSets.shortCore_deepSet_conclusion tree σ (componentSample i)
      (hYcompact i) hYne
      (fun z hz ↦ by rw [← hcomponentSample i]; exact subset_closure hz.1)
      (by rw [← hcomponentSample i]; exact (ho i).1)
      (fun _ hz ↦ hz.2) (hlenTwo i) hmass hτ hτsmall hLpos hδ hscale hNmono hNnonneg
      (fun z hz q hq ↦ hNprice z ((closure_minimal ((hUSub i).trans sdiff_subset)
        hS.isClosed) (by rw [hcomponentSample i]; exact hz)) q hq)
      hNbudget hNquad
  rw [show (∫ s in (0 : ℝ)..1, max (1 - M s) 0) =
      ∫ s in (0 : ℝ)..1, max (1 - N s) 0 from
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun s hs ↦ by rw [hNM s hs])]
  exact hint

/-- Appendix B, Lemma `lem:price-short`, at either scale used in the source. -/
theorem price_short [MeasurableSpace X] [BorelSpace X]
    (tree : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {n : ℕ} (sample : Fin (n + 1) → X) {S : Set X} (hSpan : S = span sample)
    {L δ h : ℝ} (hL : RealTree.lengthMeasure X S = .ofReal L) (h8 : 8 < L)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 10 ^ (-35 : ℤ))
    (hsat : L - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (hh : h = 10 ^ (-7 : ℤ) ∨ h = 2 * 10 ^ (-15 : ℤ))
    (hdiam : Metric.diam (lengthCore S L) < h) :
    σ.real (S \ deepRegion S (lengthCore S L) (4 * h)) ≤ 2 ∧
      (10 ^ (15 : ℕ) ≤ L →
        (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * (4 * h)) := by
  apply price_short_general tree σ sample hSpan hL h8 hδ hδsmall hsat hmono hbudget hprice
  · rcases hh with rfl | rfl <;> norm_num [zpow_neg, zpow_natCast]
  · rcases hh with rfl | rfl <;> norm_num [zpow_neg, zpow_natCast]
  · exact hdiam

end Burning.PriceShort
