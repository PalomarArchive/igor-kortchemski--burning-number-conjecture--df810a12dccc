module

public import Burning.Geometry.CorePartition

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]

/-- Points in the same open direction share an interior point of their root segments. -/
theorem exists_internal_shared_prefix (h : TreeMetric X) {p x y : X}
    (hy : y ∈ openTreeDirection p x) :
    ∃ z, z ∈ segment p x ∧ z ∈ segment p y ∧ z ≠ p ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨m, hmx, hmy, hxy⟩ := exists_triple_median h p x y
  have hm : m ≠ p := by
    intro he
    have hc : 0 < gromovProduct p x y := hy
    rw [gromovProduct_eq] at hc
    rw [he, mem_segment_iff] at hxy
    linarith [dist_comm p x]
  have hdpos : 0 < dist p m := dist_pos.mpr hm.symm
  obtain ⟨z, hz, hpz, _⟩ := exists_point_on_segment_at_dist h
    (a := p) (b := m) (t := dist p m / 2) (by linarith) (by linarith)
  refine ⟨z, mem_segment_trans_left hz hmx, mem_segment_trans_left hz hmy, ?_, ?_, ?_⟩
  · intro he
    rw [he, dist_self] at hpz
    linarith
  · intro he
    rw [he] at hpz
    linarith [mem_segment_iff.mp hmx, dist_nonneg (x := m) (y := x)]
  · intro he
    rw [he] at hpz
    linarith [mem_segment_iff.mp hmy, dist_nonneg (x := m) (y := y)]

omit [CompactSpace X] in
theorem mem_segment_of_openTreeDirection_ne (h4 : RealTree.FourPoint X) {p x y : X}
    (hne : openTreeDirection p x ≠ openTreeDirection p y) : p ∈ segment x y := by
  have hg : gromovProduct p x y = 0 := by
    apply le_antisymm ?_ (gromovProduct_nonneg _ _ _)
    by_contra! hpos
    exact hne (treeDirection_eq_of_mem h4 hpos)
  rw [mem_segment_iff, dist_comm x p]
  rw [gromovProduct_eq] at hg
  linarith

private theorem componentIn_convex (h : TreeMetric X) (U : Set X) (x : X) :
    ∀ a ∈ connectedComponentIn U x, ∀ b ∈ connectedComponentIn U x,
      segment a b ⊆ connectedComponentIn U x :=
  fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb

/-- Interior points of a retained exterior component and points of its adjacent cut
component lie in different directions at the attachment. -/
theorem openTreeDirection_ne_between_adjacent_cut_components (h : TreeMetric X)
    {S U : Set X} {r p z : X} (hr : r ∈ S \ U)
    (hp : p ∈ closure (connectedComponentIn (S \ U) r) ∩ U)
    (hz : z ∈ connectedComponentIn U p) (hzp : z ≠ p) :
    openTreeDirection p r ≠ openTreeDirection p z := by
  intro hd
  have hzdir : z ∈ openTreeDirection p r := hd.symm ▸ mem_own_treeDirection hzp
  obtain ⟨q, hqr, hqz, hqp, hqnr, _⟩ := exists_internal_shared_prefix h hzdir
  have hqW := mem_of_interior_segment_closure h.1 (componentIn_convex h _ _)
    hp.1 (subset_closure (mem_connectedComponentIn hr)) hqr hqp hqnr
  have hqU := componentIn_convex h U p p (mem_connectedComponentIn hp.2) z hz hqz
  exact (connectedComponentIn_subset _ _ hqW).2 (connectedComponentIn_subset _ _ hqU)

omit [CompactSpace X] in
/-- At an exterior attachment the forward direction contains the closure of that
component away from the attachment itself. -/
theorem openTreeDirection_eq_of_mem_closure_at_exterior_attachment (h : TreeMetric X)
    {W : Set X} (hconv : ∀ a ∈ W, ∀ b ∈ W, segment a b ⊆ W)
    {p a b : X} (hp : p ∉ W) (ha : a ∈ closure W) (hb : b ∈ closure W)
    (hap : a ≠ p) (hbp : b ≠ p) : openTreeDirection p a = openTreeDirection p b := by
  by_contra hne
  have hzero : gromovProduct p a b = 0 := by
    apply le_antisymm ?_ (gromovProduct_nonneg _ _ _)
    by_contra! hpos
    exact hne (treeDirection_eq_of_mem h.1 hpos)
  have hpab : p ∈ segment a b := by
    rw [mem_segment_iff, dist_comm a p]
    rw [gromovProduct_eq] at hzero
    linarith
  exact hp (mem_of_interior_segment_closure h.1 hconv ha hb hpab (Ne.symm hap) (Ne.symm hbp))

/-- At a nonbranching attachment, the cut-region component has a leaf. -/
theorem leaf_cutRegion_component_of_nonbranching_attachment (h : TreeMetric X)
    {S U : Set X} {r p : X} (hr : r ∈ S \ U)
    (hp : p ∈ closure (connectedComponentIn (S \ U) r) ∩ U)
    (hUS : U ⊆ S) (hnb : ¬ BranchingAt S p) : p ∈ leaves (connectedComponentIn U p) := by
  let W := connectedComponentIn (S \ U) r
  let V := connectedComponentIn U p
  have hrW : r ∈ W := mem_connectedComponentIn hr
  have hrp : r ≠ p := fun he ↦ hr.2 (he.symm ▸ hp.2)
  have hdiff {z : X} (hz : z ∈ V) (hne : z ≠ p) :
      openTreeDirection p r ≠ openTreeDirection p z := by
    intro hdz
    have hzdir : z ∈ openTreeDirection p r := hdz.symm ▸ mem_own_treeDirection hne
    obtain ⟨q, hqr, hqz, hqp, hqnr, _⟩ := exists_internal_shared_prefix h hzdir
    have hqW : q ∈ W := mem_of_interior_segment_closure h.1 (componentIn_convex h _ _)
      hp.1 (subset_closure hrW) hqr hqp hqnr
    have hqV : q ∈ V := componentIn_convex h U p p (mem_connectedComponentIn hp.2) z hz hqz
    exact (connectedComponentIn_subset _ _ hqW).2 (connectedComponentIn_subset _ _ hqV)
  refine ⟨mem_connectedComponentIn hp.2, fun x hx y hy hxy ↦ ?_⟩
  by_contra! he
  have hxp : x ≠ p := Ne.symm he.1
  have hyp : y ≠ p := Ne.symm he.2
  exact hnb ⟨hUS hp.2, r, hr.1,
    x, hUS (connectedComponentIn_subset _ _ hx),
    y, hUS (connectedComponentIn_subset _ _ hy), hrp, hxp, hyp,
    hdiff hx hxp, openTreeDirection_ne_of_opposite hxy hyp, hdiff hy hyp⟩

/-- A nonbranching attachment incident to a nontrivial cut-region component belongs
to the closure of only one exterior component. -/
theorem exterior_components_eq_of_shared_nonbranching_attachment (h : TreeMetric X)
    {S U : Set X} {r s p u : X} (hr : r ∈ S \ U) (hs : s ∈ S \ U)
    (hp : p ∈ closure (connectedComponentIn (S \ U) r) ∩ U)
    (hp' : p ∈ closure (connectedComponentIn (S \ U) s) ∩ U)
    (hu : u ∈ connectedComponentIn U p) (hup : u ≠ p)
    (hUS : U ⊆ S) (hnb : ¬ BranchingAt S p) :
    connectedComponentIn (S \ U) r = connectedComponentIn (S \ U) s := by
  let W := connectedComponentIn (S \ U) r
  let W' := connectedComponentIn (S \ U) s
  have hrW : r ∈ W := mem_connectedComponentIn hr
  have hsW : s ∈ W' := mem_connectedComponentIn hs
  have hrp : r ≠ p := fun he ↦ hr.2 (he.symm ▸ hp.2)
  have hsp : s ≠ p := fun he ↦ hs.2 (he.symm ▸ hp.2)
  have hdiff (t : X) (ht : t ∈ S \ U)
      (hpW : p ∈ closure (connectedComponentIn (S \ U) t)) :
      openTreeDirection p t ≠ openTreeDirection p u := by
    intro hd
    have hudir : u ∈ openTreeDirection p t := hd.symm ▸ mem_own_treeDirection hup
    obtain ⟨q, hqt, hqu, hqp, hqnt, _⟩ := exists_internal_shared_prefix h hudir
    have hqW := mem_of_interior_segment_closure h.1 (componentIn_convex h _ _)
      hpW (subset_closure (mem_connectedComponentIn ht)) hqt hqp hqnt
    have hqU := componentIn_convex h U p p (mem_connectedComponentIn hp.2) u hu hqu
    exact (connectedComponentIn_subset _ _ hqW).2 (connectedComponentIn_subset _ _ hqU)
  have hrs : openTreeDirection p r = openTreeDirection p s := by
    by_contra hrs
    exact hnb ⟨hUS hp.2, r, hr.1, s, hs.1, u, hUS (connectedComponentIn_subset _ _ hu),
      hrp, hsp, hup, hrs, hdiff s hs hp'.1, hdiff r hr hp.1⟩
  have hsdir : s ∈ openTreeDirection p r := hrs.symm ▸ mem_own_treeDirection hsp
  obtain ⟨q, hqr, hqs, hqp, hqnr, hqns⟩ := exists_internal_shared_prefix h hsdir
  have hqW := mem_of_interior_segment_closure h.1 (componentIn_convex h _ _)
    hp.1 (subset_closure hrW) hqr hqp hqnr
  have hqW' := mem_of_interior_segment_closure h.1 (componentIn_convex h _ _)
    hp'.1 (subset_closure hsW) hqs hqp hqns
  exact (connectedComponentIn_eq hqW).trans (connectedComponentIn_eq hqW').symm

/-- The outward direction of every retained boundary extends at least length `b`
inside the core. -/
theorem CoreCutPartition.exists_long_outward [LinearOrder ι]
    (h : TreeMetric X) {S : Set X} (hconv : ∀ a ∈ S, ∀ b' ∈ S, segment a b' ⊆ S)
    {c : ι → X} (hc : ∀ i, c i ∈ S) {b R : ℝ} (hb : 0 < b) (hR : b ≤ R) {q : ℕ}
    (P : CoreCutPartition S c b R q) (W : ↥P.retained) {a : X}
    (ha : a ∈ closure (W : Set X) ∩ cutRegion S c R) :
    ∃ y ∈ S, b ≤ dist a y ∧
      ∀ z ∈ closure (W : Set X), z ≠ a → openTreeDirection a y = openTreeDirection a z := by
  let U := cutRegion S c R
  obtain ⟨r, hr, hW⟩ := P.retained_component W
  have haW : a ∉ (W : Set X) := by
    rw [hW]
    exact fun h ↦ (connectedComponentIn_subset _ _ h).2 ha.2
  have hconvW : ∀ x ∈ (W : Set X), ∀ y ∈ (W : Set X), segment x y ⊆ (W : Set X) := by
    rw [hW]
    exact componentIn_convex h _ _
  have hS (z : X) (hz : z ∈ closure (W : Set X)) : z ∈ S := by
    rw [← P.retained_is_closure W] at hz
    exact P.pieces_subset (.inr W) hz
  by_cases hOnly : closure (W : Set X) ∩ U ⊆ {a}
  · obtain ⟨y, hy, hyd⟩ := P.retained_not_small W a ha hOnly
    have hyne : y ≠ a := by
      intro he
      rw [he, dist_self] at hyd
      exact (not_le_of_gt hb) hyd
    exact ⟨y, hS y hy, hyd, fun z hz hzn ↦
      openTreeDirection_eq_of_mem_closure_at_exterior_attachment h hconvW haW hy hz hyne hzn⟩
  · obtain ⟨e, he, hea⟩ : ∃ e ∈ closure (W : Set X) ∩ U, e ≠ a := by
      by_contra! h
      exact hOnly fun x hx ↦ h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp he.2.2
    have hfar := cutoff_le_dist_of_mem_exterior_closure (W := (W : Set X))
      (by rw [hW]; exact connectedComponentIn_subset _ _) ha.1 i
    have hciBall : c i ∈ closedBall (c i) R := mem_closedBall_self (hb.le.trans hR)
    have hsub : segment e (c i) ⊆ U := fun z hz ↦
      ⟨hconv e he.2.1 (c i) (hc i) hz,
        mem_iUnion.mpr ⟨i, segment_subset_closedBall h.1 hi hciBall hz⟩⟩
    have hci : c i ∈ connectedComponentIn U e := (isPreconnected_segment h e (c i)).subset_connectedComponentIn
      (RealTree.left_mem_segment _ _) hsub (RealTree.right_mem_segment _ _)
    have heSeg : e ∈ segment a (c i) := exit_gate_to_region_component h he.2
      (hW ▸ ha.1) (hW ▸ he.1) (RealTree.left_mem_segment a e) hea.symm _ hci
    have hdir := openTreeDirection_eq_of_mem_segment h.1 heSeg hea
    exact ⟨c i, hc i, hR.trans hfar, fun z hz hzne ↦
      hdir.trans (openTreeDirection_eq_of_mem_closure_at_exterior_attachment h hconvW haW he.1 hz hea hzne)⟩

/-- The outward directions based one arm-length before two distinct retained boundary
points in one cut component are disjoint. An overlap would produce a heavy point
within one arm-length of a boundary point. -/
theorem inward_boundary_directions_disjoint (h : TreeMetric X) {S : Set X}
    (c : ι → X) {b R : ℝ} (hb : 0 < b) (hR : 3 * b < R)
    (hheavy : ∀ x, HeavyAt S b x → ∃ i, dist x (c i) ≤ 2 * b)
    {r : X} {i₀ : ι} (hr : r = c i₀) (hrU : r ∈ cutRegion S c R)
    {x y px py u v : X} (hxy : x ≠ y)
    (hx : x ∈ leaves (connectedComponentIn (cutRegion S c R) r))
    (hy : y ∈ leaves (connectedComponentIn (cutRegion S c R) r))
    (hfx : ∀ i, R ≤ dist x (c i)) (hfy : ∀ i, R ≤ dist y (c i))
    (hpx : px ∈ segment r x) (hpy : py ∈ segment r y)
    (hbx : dist px x = b) (hby : dist py y = b)
    (hu : u ∈ S) (hv : v ∈ S) (hux : x ∈ segment r u) (hvy : y ∈ segment r v)
    (hxu : b ≤ dist x u) (hyv : b ≤ dist y v) :
    Disjoint (openTreeDirection px x) (openTreeDirection py y) := by
  let V := connectedComponentIn (cutRegion S c R) r
  have hrV : r ∈ V := mem_connectedComponentIn hrU
  have hrS : r ∈ S := hrU.1
  have hleadX : R ≤ dist r x := by rw [hr, dist_comm]; exact hfx i₀
  have hleadY : R ≤ dist r y := by rw [hr, dist_comm]; exact hfy i₀
  have hrx : r ≠ x := fun he ↦ by rw [he, dist_self] at hleadX; linarith
  have hry : r ≠ y := fun he ↦ by rw [he, dist_self] at hleadY; linarith
  obtain ⟨m, hmrx, hmry, hmxy⟩ := exists_triple_median h r x y
  have hmx : m ≠ x := by
    intro he
    rcases hx.2 r hrV y hy.1 (he ▸ hmry) with hh | hh
    · exact hrx hh.symm
    · exact hxy hh
  have hmy : m ≠ y := by
    intro he
    rcases hy.2 r hrV x hx.1 (he ▸ hmrx) with hh | hh
    · exact hry hh.symm
    · exact hxy hh.symm
  have hmV : m ∈ V := componentIn_convex h _ _ r hrV x hx.1 hmrx
  have hmS : m ∈ S := (connectedComponentIn_subset _ _ hmV).1
  have hmxu : x ∈ segment m u := mem_segment_trans_right hmrx hux
  have hmyv : y ∈ segment m v := mem_segment_trans_right hmry hvy
  have hmru : m ∈ segment r u := mem_segment_trans_left hmrx hux
  have hmrv : m ∈ segment r v := mem_segment_trans_left hmry hvy
  have hmu : b ≤ dist m u := by linarith [mem_segment_iff.mp hmxu, dist_nonneg (x := m) (y := x)]
  have hmv : b ≤ dist m v := by linarith [mem_segment_iff.mp hmyv, dist_nonneg (x := m) (y := y)]
  have hmuv : m ∈ segment u v := mem_segment_of_openTreeDirection_ne h.1 (fun he ↦
    openTreeDirection_ne_of_opposite hmxy (Ne.symm hmy)
      ((openTreeDirection_eq_of_mem_segment h.1 hmxu (Ne.symm hmx)).symm.trans
        (he.trans (openTreeDirection_eq_of_mem_segment h.1 hmyv (Ne.symm hmy)))))
  have near_of_prefix' {z p : X} (hz : z = x ∨ z = y) (hp : p ∈ segment r z)
      (hpz : dist p z = b) (hpX : p ∈ segment r x) (hpY : p ∈ segment r y) : dist z m ≤ b := by
    have hdepth : dist r p ≤ dist r m := by
      linarith [mem_segment_iff.mp hpX, mem_segment_iff.mp hpY, mem_segment_iff.mp hmrx,
        mem_segment_iff.mp hmry, mem_segment_iff.mp hmxy, dist_triangle x p y, dist_comm x p,
        dist_comm x m]
    rcases hz with hzx | hzy
    · rw [hzx] at hp hpz ⊢
      linarith [mem_segment_iff.mp hp, mem_segment_iff.mp hmrx, dist_comm x m]
    · rw [hzy] at hp hpz ⊢
      linarith [mem_segment_iff.mp hp, mem_segment_iff.mp hmry, dist_comm y m]
  have cannot_near {z : X} (hzfar : ∀ i, R ≤ dist z (c i))
      (hdepth : R ≤ dist r z) (hclose : dist z m ≤ b) : False := by
    have hrm : b ≤ dist m r := by
      linarith [dist_triangle r m z, dist_comm m r, dist_comm m z]
    obtain ⟨i, hi⟩ := hheavy m ⟨hmS, r, hrS, u, hu, v, hv, hrm, hmu, hmv, hmru, hmuv, hmrv⟩
    linarith [dist_triangle z m (c i), hzfar i]
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  have hpr {p w : X} (hw : p ∈ segment r w)
      (hpb : dist p w = b) (hzp : z ∈ openTreeDirection p w) : p ∈ segment r z := by
    have he := openTreeDirection_ne_of_opposite hw (by
      intro he; rw [he, dist_self] at hpb; linarith)
    exact mem_segment_of_openTreeDirection_ne h.1
      (fun heq ↦ he (heq.trans (treeDirection_eq_of_mem h.1 hzp).symm))
  have hpxz := hpr hpx hbx hzx
  have hpyz := hpr hpy hby hzy
  rcases le_total (dist r px) (dist r py) with hd | hd
  · have hpxy := mem_segment_trans_left (mem_prefix_segment h.1 hpxz hpyz hd) hpy
    exact cannot_near hfx hleadX (near_of_prefix' (Or.inl rfl) hpx hbx hpx hpxy)
  · have hpyx := mem_segment_trans_left (mem_prefix_segment h.1 hpyz hpxz hd) hpx
    exact cannot_near hfy hleadY (near_of_prefix' (Or.inr rfl) hpy hby hpyx hpy)

end Burning
