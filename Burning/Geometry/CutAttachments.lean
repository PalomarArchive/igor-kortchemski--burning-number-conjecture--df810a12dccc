module

public import Burning.Geometry.NearestCells
public import Burning.Geometry.BranchCounts

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]

/-- The part of the core within distance `R` of one of the selected centres. -/
@[expose] def cutRegion (S : Set X) (c : ι → X) (R : ℝ) : Set X :=
  S ∩ ⋃ i, closedBall (c i) R

omit [CompactSpace X] in
theorem isClosed_cutRegion [Finite ι] {S : Set X} (hS : IsClosed S) (c : ι → X) (R : ℝ) :
    IsClosed (cutRegion S c R) :=
  hS.inter (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)

omit [CompactSpace X] in
theorem mem_connectedComponentIn_of_mem_closure {U : Set X} {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (h : y ∈ closure (connectedComponentIn U x)) :
    y ∈ connectedComponentIn U x := by
  rw [connectedComponentIn_eq_image hx] at h ⊢
  have hy' : (⟨y, hy⟩ : U) ∈ closure (connectedComponent (⟨x, hx⟩ : U)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact h
  rw [isClosed_connectedComponent.closure_eq] at hy'
  exact ⟨⟨y, hy⟩, hy', rfl⟩

/-- Preconnected subsets of a real tree contain the segment between any two of their points. -/
theorem segment_subset_of_isPreconnected (h : TreeMetric X) {S : Set X}
    (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S) : segment a b ⊆ S := by
  intro p hp
  by_contra hpS
  have hpa : a ≠ p := fun he ↦ hpS (he ▸ ha)
  have hpb : b ≠ p := fun he ↦ hpS (he ▸ hb)
  have hsub : S ⊆ ({p} : Set X)ᶜ := by
    intro x hx he
    exact hpS ((mem_singleton_iff.mp he) ▸ hx)
  have hsub' := hS.subset_connectedComponentIn ha hsub
  have hb' : b ∈ openTreeDirection p a := by
    rw [treeDirection_eq_connectedComponentIn h hpa]
    exact hsub' hb
  exact openTreeDirection_ne_of_opposite hp hpb (treeDirection_eq_of_mem h.1 hb')

/-- The projection of one vertex onto the opposite segment is the common point of the
three pairwise segments. -/
theorem exists_triple_median (h : TreeMetric X) (a b c : X) :
    ∃ p, p ∈ segment a b ∧ p ∈ segment a c ∧ p ∈ segment b c := by
  have hc : IsCompact (segment a b) := (RealTree.isClosed_segment _ _).isCompact
  have hn : (segment a b).Nonempty := ⟨a, RealTree.left_mem_segment _ _⟩
  have hconv : ∀ x ∈ segment a b, ∀ y ∈ segment a b, segment x y ⊆ segment a b :=
    fun _ hx _ hy ↦ segment_closed_under_segments h.1 hx hy
  obtain ⟨p, ⟨hp, hg⟩, _⟩ := exists_unique_gate h hc hn hconv c
  refine ⟨p, hp, ?_, ?_⟩
  · rw [segment_comm]
    exact mem_segment_iff.mpr (hg a (RealTree.left_mem_segment _ _)).symm
  · rw [segment_comm]
    exact mem_segment_iff.mpr (hg b (RealTree.right_mem_segment _ _)).symm

/-- A component outside the cut region has at most two attachments if the exterior contains
no heavy vertex. The statement also works for any convex exterior subset. -/
theorem exists_two_cut_attachments (h : TreeMetric X) {S W : Set X} (c : ι → X) {b R : ℝ}
    (hb : 0 ≤ b) (hR : b ≤ R) (hW : W ⊆ S \ cutRegion S c R)
    (hconv : ∀ x ∈ W, ∀ y ∈ W, segment x y ⊆ W)
    (hno : ∀ x ∈ W, ¬ HeavyAt S b x) (hcentres : ∀ i, c i ∈ S) :
    ∃ V : Finset X, V.card ≤ 2 ∧ closure W ∩ cutRegion S c R ⊆ ↑V := by
  classical
  let A := closure W ∩ cutRegion S c R
  have noTriple (a e f : X) (ha : a ∈ A) (he : e ∈ A) (hf : f ∈ A)
      (hae : a ≠ e) (haf : a ≠ f) (hef : e ≠ f) : False := by
    obtain ⟨p, hpae, hpaf, hpef⟩ := exists_triple_median h a e f
    have hpa : p ≠ a := by
      intro hpa
      have haW := mem_of_interior_segment_closure h.1 hconv he.1 hf.1 (hpa ▸ hpef) hae haf
      exact (hW haW).2 ha.2
    have hpe : p ≠ e := by
      intro hpe
      have heW := mem_of_interior_segment_closure h.1 hconv ha.1 hf.1 (hpe ▸ hpaf)
        (Ne.symm hae) hef
      exact (hW heW).2 he.2
    have hpf : p ≠ f := by
      intro hpf
      have hfW := mem_of_interior_segment_closure h.1 hconv ha.1 he.1 (hpf ▸ hpae)
        (Ne.symm haf) (Ne.symm hef)
      exact (hW hfW).2 hf.2
    have hpW := mem_of_interior_segment_closure h.1 hconv ha.1 he.1 hpae hpa hpe
    have hpS := (hW hpW).1
    have hfar (i : ι) : R < dist p (c i) := by
      apply lt_of_not_ge
      intro hi
      exact (hW hpW).2 ⟨hpS, mem_iUnion.mpr ⟨i, hi⟩⟩
    have same {u : X} {i : ι} (hui : u ∈ closedBall (c i) R) :
        openTreeDirection p u = openTreeDirection p (c i) := by
      apply treeDirection_eq_of_mem h.1
      change 0 < gromovProduct p u (c i)
      apply lt_of_le_of_ne (gromovProduct_nonneg _ _ _)
      intro heq
      have hpseg : p ∈ segment u (c i) := by
        rw [mem_segment_iff, dist_comm u p]
        rw [gromovProduct_eq] at heq
        linarith
      have hpBall := segment_subset_closedBall h.1 hui
        (mem_closedBall_self (hb.trans hR)) hpseg
      exact (not_le_of_gt (hfar i)) (mem_closedBall.mp hpBall)
    have between {u v : X} {i j : ι} (hp : p ∈ segment u v) (hv : v ≠ p)
        (huBall : u ∈ closedBall (c i) R) (hvBall : v ∈ closedBall (c j) R) :
        p ∈ segment (c i) (c j) := by
      have hd := openTreeDirection_ne_of_opposite hp hv
      rw [same huBall, same hvBall] at hd
      have hz : gromovProduct p (c i) (c j) = 0 := by
        apply le_antisymm ?_ (gromovProduct_nonneg _ _ _)
        by_contra! hpos
        exact hd (treeDirection_eq_of_mem h.1 hpos)
      rw [mem_segment_iff, dist_comm (c i) p]
      rw [gromovProduct_eq] at hz
      linarith
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha.2.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp he.2.2
    obtain ⟨k, hk⟩ := mem_iUnion.mp hf.2.2
    exact hno p hpW ⟨hpS, c i, hcentres i, c j, hcentres j, c k, hcentres k,
      hR.trans (hfar i).le, hR.trans (hfar j).le, hR.trans (hfar k).le,
      between hpae (Ne.symm hpe) hi hj, between hpef (Ne.symm hpf) hj hk,
      between hpaf (Ne.symm hpf) hi hk⟩
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    by_cases hsingle : A ⊆ {a}
    · exact ⟨{a}, by simp, by simpa only [Finset.coe_singleton] using hsingle⟩
    · obtain ⟨e, he, hea⟩ : ∃ e ∈ A, e ≠ a := by
        by_contra! h
        exact hsingle (fun x hx ↦ h x hx)
      refine ⟨{a, e}, ?_, ?_⟩
      · simp [hea.symm]
      · intro f hf
        by_cases hfa : f = a
        · simp [hfa]
        · by_cases hfe : f = e
          · simp [hfe]
          · exact (noTriple a e f ha he hf hea.symm (Ne.symm hfa) (Ne.symm hfe)).elim
  · exact ⟨∅, by simp, fun a ha ↦ (hn ⟨a, ha⟩).elim⟩

/-- Every exterior component attaches to the nonempty cut region: follow a segment to
one of its points and take the first point of the closed region along the segment. -/
theorem exists_cut_attachment [Finite ι] (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (hconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    (c : ι → X) (R : ℝ) {x : X} (hx : x ∈ S \ cutRegion S c R)
    (hne : (cutRegion S c R).Nonempty) :
    (closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R).Nonempty := by
  let U := cutRegion S c R
  have hU : IsClosed U := isClosed_cutRegion hS c R
  obtain ⟨e, he⟩ := hne
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x e).1
  let I := Icc (0 : ℝ) (dist x e)
  let : CompactSpace ↥I := isCompact_iff_compactSpace.mp isCompact_Icc
  let γI (t : I) := γ t.val
  have hγI : Continuous γI := continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  let J := γI ⁻¹' U
  have hJ : IsCompact J := (hU.preimage hγI).isCompact
  have hJne : J.Nonempty := by
    refine ⟨⟨dist x e, right_mem_Icc.mpr dist_nonneg⟩, ?_⟩
    change γ (dist x e) ∈ U
    simpa only [hγ.2.1] using he
  obtain ⟨t, htJ, htmin⟩ := hJ.exists_isMinOn hJne continuous_subtype_val.continuousOn
  have htpos : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro heq
    have htU : γ (t : ℝ) ∈ U := htJ
    rw [← heq, hγ.1] at htU
    exact hx.2 htU
  have hpath (s : ℝ) (hs : s ∈ I) : γ s ∈ S := by
    apply hconv x hx.1 e he.1
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨s, hs, rfl⟩
  have hbefore (s : ℝ) (hs₀ : 0 ≤ s) (hst : s < (t : ℝ)) :
      γ s ∈ connectedComponentIn (S \ U) x := by
    have hsI : s ∈ I := ⟨hs₀, hst.le.trans t.property.2⟩
    have hpc : IsPreconnected (γ '' Icc (0 : ℝ) s) :=
      isPreconnected_Icc.image γ (hγ.continuousOn.mono (Icc_subset_Icc_right hsI.2))
    have hxImg : x ∈ γ '' Icc (0 : ℝ) s := ⟨0, left_mem_Icc.mpr hs₀, hγ.1⟩
    have hsub : γ '' Icc (0 : ℝ) s ⊆ S \ U := by
      rintro y ⟨w, hw, rfl⟩
      have hwI : w ∈ I := ⟨hw.1, hw.2.trans hsI.2⟩
      refine ⟨hpath w hwI, fun hwU ↦ ?_⟩
      have hmin : (t : ℝ) ≤ w := htmin (show (⟨w,hwI⟩ : I) ∈ J from hwU)
      exact (not_le_of_gt (hw.2.trans_lt hst)) hmin
    exact hpc.subset_connectedComponentIn hxImg hsub
      ⟨s, right_mem_Icc.mpr hs₀, rfl⟩
  refine ⟨γ (t : ℝ), ?_, htJ⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (t / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδt : δ ≤ t / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  let s : ℝ := t - δ
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith
  have hst : s < (t : ℝ) := by dsimp [s]; linarith
  refine ⟨γ s, hbefore s hs₀ hst, ?_⟩
  rw [hγ.2.2 _ t.property _ ⟨hs₀, hst.le.trans t.property.2⟩, abs_of_nonneg (by linarith)]
  dsimp [s]
  linarith

/-- Every exterior component with just one attachment contains a leaf of the core. -/
theorem exists_leaf_of_single_cut_attachment [Finite ι] (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) {x a : X} (hx : x ∈ S \ cutRegion S c R)
    (ha : a ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R)
    (honly : closure (connectedComponentIn (S \ cutRegion S c R) x) ∩
      cutRegion S c R ⊆ {a}) :
    ∃ y ∈ connectedComponentIn (S \ cutRegion S c R) x, y ∈ leaves S := by
  let U := cutRegion S c R
  let W := connectedComponentIn (S \ U) x
  have hU : IsClosed U := isClosed_cutRegion hS c R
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
  have hyU : y ∉ U := fun h ↦ hya (mem_singleton_iff.mp (honly ⟨hy, h⟩))
  have hyW : y ∈ W := mem_connectedComponentIn_of_mem_closure hx ⟨hyS, hyU⟩ hy
  have endpoint_eq {z : X} (hz : z ∈ S) (hyaz : y ∈ segment z a) : y = z := by
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl y hyU
    let t := min (dist y z) δ / 2
    have hdpos : 0 < dist y z := dist_pos.mpr hne
    have ht₀ : 0 < t := by dsimp [t]; positivity
    have ht : t ≤ dist y z := by
      dsimp [t]
      linarith [min_le_left (dist y z) δ, dist_nonneg (x := y) (y := z)]
    have htδ : t < δ := by dsimp [t]; linarith [min_le_right (dist y z) δ]
    obtain ⟨p, hp, hyp, hpz⟩ := exists_point_on_segment_at_dist h ht₀.le ht
    have hpS := hSconv y hyS z hz hp
    have hpre : IsPreconnected (segment y p) := by
      obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h y p).1
      rw [RealTree.segment_eq_image h.1 hγ]
      exact isPreconnected_Icc.image _ hγ.continuousOn
    have hseg : segment y p ⊆ S \ U := by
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
    linarith [dist_triangle a y p, dist_triangle a p z, dist_comm a y, dist_comm a z, dist_comm z y]
  refine ⟨y, hyW, hyS, fun p hp q hq hseg ↦ ?_⟩
  rcases one_endpoint_beyond h.1 hseg a with hp' | hq'
  · exact Or.inl (endpoint_eq hp hp')
  · exact Or.inr (endpoint_eq hq hq')

end Burning
