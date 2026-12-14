module

public import Burning.Geometry.CutAttachments

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X]

theorem isPreconnected_segment (h : TreeMetric X) (x y : X) :
    IsPreconnected (segment x y) := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x y).1
  rw [RealTree.segment_eq_image h.1 hγ]
  exact isPreconnected_Icc.image _ hγ.continuousOn

/-- Each component of the cut region contains one of the selected centres. -/
theorem exists_center_mem_cutRegion_component (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (c : ι → X) (hc : ∀ i, c i ∈ S)
    {R : ℝ} (hR : 0 ≤ R) {x : X} (hx : x ∈ cutRegion S c R) :
    ∃ i, c i ∈ connectedComponentIn (cutRegion S c R) x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
  have hself : c i ∈ closedBall (c i) R := mem_closedBall_self hR
  have hsub : segment x (c i) ⊆ cutRegion S c R :=
    fun z hz ↦ ⟨hconv x hx.1 (c i) (hc i) hz,
      mem_iUnion.mpr ⟨i, segment_subset_closedBall h.1 hi hself hz⟩⟩
  exact ⟨i, (isPreconnected_segment h x (c i)).subset_connectedComponentIn
    (RealTree.left_mem_segment _ _) hsub (RealTree.right_mem_segment _ _)⟩

/-- The cut region has a finite collection of components, with at most as many components
as centres. -/
theorem exists_cutRegion_components_finset [Fintype ι] (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (c : ι → X) (hc : ∀ i, c i ∈ S)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : Finset (Set X), C.card ≤ Fintype.card ι ∧
      (↑C : Set (Set X)) = (connectedComponentIn (cutRegion S c R)) '' (cutRegion S c R) := by
  classical
  let U := cutRegion S c R
  let C := (Finset.univ : Finset ι).image fun i ↦ connectedComponentIn U (c i)
  refine ⟨C, (Finset.card_image_le).trans (Finset.card_univ.le), ?_⟩
  ext W
  constructor
  · intro hW
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨c i, ⟨hc i, mem_iUnion.mpr ⟨i, mem_closedBall_self hR⟩⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := exists_center_mem_cutRegion_component h hconv c hc hR hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (connectedComponentIn_eq hi).symm⟩

/-- Any finite bound on the leaves of the core also bounds the exterior components
having a single attachment. -/
theorem exists_single_attachment_components_bound [Finite ι] (h : TreeMetric X)
    {S : Set X} (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) (L : Finset X) (hL : leaves S ⊆ ↑L) :
    ∃ C : Finset (Set X), C.card ≤ L.card ∧
      ∀ x ∈ S \ cutRegion S c R, ∀ a ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
        closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R ⊆ {a} →
          connectedComponentIn (S \ cutRegion S c R) x ∈ C := by
  classical
  refine ⟨L.image (connectedComponentIn (S \ cutRegion S c R)), Finset.card_image_le, ?_⟩
  intro x hx a ha ha'
  obtain ⟨y, hy, hyL⟩ := exists_leaf_of_single_cut_attachment h hS hSconv c R hx ha ha'
  exact Finset.mem_image.mpr ⟨y, hL hyL, (connectedComponentIn_eq hy).symm⟩

private theorem exists_point_near_along_segment_in_complement_component
    (h : TreeMetric X) {S U : Set X} (hU : IsClosed U)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {x z : X} (hx : x ∈ S \ U) (hz : z ∈ S) (hxz : x ≠ z) :
    ∃ y ∈ connectedComponentIn (S \ U) x, y ∈ segment x z ∧ y ≠ x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl x hx.2
  let t := min (dist x z) δ / 2
  have hxz' : 0 < dist x z := dist_pos.mpr hxz
  have htpos : 0 < t := by dsimp [t]; positivity
  have ht : t ≤ dist x z := by dsimp [t]; linarith [min_le_left (dist x z) δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right (dist x z) δ]
  obtain ⟨y, hy, hxy, _⟩ := exists_point_on_segment_at_dist h htpos.le ht
  have hyS := hSconv x hx.1 z hz hy
  have hq : segment x y ⊆ S \ U := by
    intro w hw
    refine ⟨hSconv x hx.1 y hyS hw, hball (mem_ball.mpr ?_)⟩
    linarith [mem_segment_iff.mp hw, dist_nonneg (x := w) (y := y), dist_comm w x]
  refine ⟨y, (isPreconnected_segment h x y).subset_connectedComponentIn
    (RealTree.left_mem_segment _ _) hq (RealTree.right_mem_segment _ _), hy, ?_⟩
  intro he
  rw [he, dist_self] at hxy
  exact (ne_of_gt htpos) hxy.symm

/-- The projection of a point in the cut region to the closure of an exterior component
is an attachment to the region. -/
theorem exists_entrance_of_cut_component [Finite ι] (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) {o x : X} (ho : o ∈ cutRegion S c R)
    (hx : x ∈ S \ cutRegion S c R) :
    ∃ a ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
      ∀ b ∈ closure (connectedComponentIn (S \ cutRegion S c R) x), a ∈ segment o b := by
  let U := cutRegion S c R
  let W := connectedComponentIn (S \ U) x
  have hU : IsClosed U := isClosed_cutRegion hS c R
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hW : ∀ a ∈ W, ∀ b ∈ W, segment a b ⊆ W :=
    fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb
  have hconv : ∀ a ∈ closure W, ∀ b ∈ closure W, segment a b ⊆ closure W :=
    fun _ ha _ hb ↦ segment_subset_closure_of_segment_closed h.1 hW ha hb
  obtain ⟨a, ⟨ha, hgate⟩, _⟩ :=
    exists_unique_gate h isClosed_closure.isCompact ⟨x, subset_closure hxW⟩ hconv o
  have haS : a ∈ S := closure_minimal
    (fun _ hw ↦ (connectedComponentIn_subset _ _ hw).1) hS ha
  have haU : a ∈ U := by
    by_contra hnot
    have haW : a ∈ W := mem_connectedComponentIn_of_mem_closure hx ⟨haS, hnot⟩ ha
    have hne : a ≠ o := fun he ↦ hnot (he ▸ ho)
    obtain ⟨y, hy, hyao, hyne⟩ :=
      exists_point_near_along_segment_in_complement_component h hU hSconv ⟨haS, hnot⟩ ho.1 hne
    rw [← connectedComponentIn_eq haW] at hy
    have hgy := hgate y (subset_closure hy)
    linarith [mem_segment_iff.mp hyao, dist_comm a o, dist_comm y o, dist_pos.mpr hyne, dist_comm y a]
  exact ⟨a, ⟨ha, haU⟩, fun b hb ↦ mem_segment_iff.mpr (hgate b hb).symm⟩

private theorem two_component_exits_unique {S U : Set X} (h : TreeMetric X) {o x y a b p q : X}
    (ha : a ∈ closure (connectedComponentIn (S \ U) x))
    (hb : b ∈ closure (connectedComponentIn (S \ U) y))
    (hp : p ∈ closure (connectedComponentIn (S \ U) x))
    (hq : q ∈ closure (connectedComponentIn (S \ U) y))
    (hao : a ∈ segment o p) (hbo : b ∈ segment o q) (hap : a ≠ p) (hbq : b ≠ q)
    (hpq : p = q) : connectedComponentIn (S \ U) x = connectedComponentIn (S \ U) y := by
  subst q
  let t := min (dist p a) (dist p b) / 2
  have hpa : 0 < dist p a := dist_pos.mpr hap.symm
  have hpb : 0 < dist p b := dist_pos.mpr hbq.symm
  have htpos : 0 < t := by dsimp [t]; positivity
  have hta : t < dist p a := by dsimp [t]; linarith [min_le_left (dist p a) (dist p b)]
  have htb : t < dist p b := by dsimp [t]; linarith [min_le_right (dist p a) (dist p b)]
  have hao' : a ∈ segment p o := segment_comm o p ▸ hao
  have hbo' : b ∈ segment p o := segment_comm o p ▸ hbo
  have ht : t ≤ dist p o := by linarith [mem_segment_iff.mp hao', dist_nonneg (x := a) (y := o)]
  obtain ⟨v, hv, hpv, _⟩ := exists_point_on_segment_at_dist h htpos.le ht
  have hva : v ∈ segment p a := mem_prefix_segment h.1 hv hao' (hpv ▸ hta.le)
  have hvb : v ∈ segment p b := mem_prefix_segment h.1 hv hbo' (hpv ▸ htb.le)
  have hvp : v ≠ p := by
    intro he
    rw [he, dist_self] at hpv
    exact (ne_of_gt htpos) hpv.symm
  have hvx : v ∈ connectedComponentIn (S \ U) x :=
    mem_of_interior_segment_closure h.1
      (fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb)
      hp ha hva hvp (fun he ↦ (ne_of_lt hta) (he ▸ hpv).symm)
  have hvy : v ∈ connectedComponentIn (S \ U) y :=
    mem_of_interior_segment_closure h.1
      (fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb)
      hq hb hvb hvp (fun he ↦ (ne_of_lt htb) (he ▸ hpv).symm)
  exact (connectedComponentIn_eq hvx).trans (connectedComponentIn_eq hvy).symm

theorem exit_gate_to_region_component (h : TreeMetric X) {S U : Set X}
    {o x a b : X} (hU : b ∈ U) (ha : a ∈ closure (connectedComponentIn (S \ U) x))
    (hb : b ∈ closure (connectedComponentIn (S \ U) x))
    (hao : a ∈ segment o b) (hne : a ≠ b) :
    ∀ z ∈ connectedComponentIn U b, b ∈ segment o z := by
  intro z hz
  by_contra hbz
  obtain ⟨m, hmbo, hmbz, hmoz⟩ := exists_triple_median h b o z
  have hmb : m ≠ b := fun he ↦ hbz (he ▸ hmoz)
  let t := min (dist b m) (dist b a) / 2
  have hmpos : 0 < dist b m := dist_pos.mpr hmb.symm
  have hapos : 0 < dist b a := dist_pos.mpr hne.symm
  have htpos : 0 < t := by dsimp [t]; positivity
  have htm : t < dist b m := by dsimp [t]; linarith [min_le_left (dist b m) (dist b a)]
  have hta : t < dist b a := by dsimp [t]; linarith [min_le_right (dist b m) (dist b a)]
  have htab : t ≤ dist b o := by
    linarith [mem_segment_iff.mp hmbo, dist_nonneg (x := m) (y := o)]
  obtain ⟨q, hqbo, hbq, _⟩ := exists_point_on_segment_at_dist h htpos.le htab
  have ha' : a ∈ segment b o := segment_comm o b ▸ hao
  have hqa : q ∈ segment b a := mem_prefix_segment h.1 hqbo ha' (hbq ▸ hta.le)
  have hqm : q ∈ segment b m := mem_prefix_segment h.1 hqbo hmbo (hbq ▸ htm.le)
  have hqz : q ∈ segment b z := mem_segment_trans_left hqm hmbz
  have hqb : q ≠ b := by
    intro he
    rw [he, dist_self] at hbq
    exact (ne_of_gt htpos) hbq.symm
  have hqW : q ∈ connectedComponentIn (S \ U) x :=
    mem_of_interior_segment_closure h.1
      (fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb)
      hb ha hqa hqb (fun hqa ↦ (ne_of_lt hta) (hqa ▸ hbq).symm)
  have hqU : q ∈ U :=
    connectedComponentIn_subset _ _ (segment_subset_of_isPreconnected h
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hU) hz hqz)
  exact (connectedComponentIn_subset _ _ hqW).2 hqU

/-- A component with two distinct attachments exits into a cut-region component other
than the root component. The exit is the gate from the root to that component. -/
theorem exists_exit_of_cut_component [Finite ι] (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) {o x : X} (ho : o ∈ cutRegion S c R) (hx : x ∈ S \ cutRegion S c R)
    (hTwo : ∃ a ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
      ∃ b ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R, a ≠ b) :
    ∃ a ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
      ∃ b ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
        a ≠ b ∧ a ∈ segment o b ∧
        (∀ z ∈ connectedComponentIn (cutRegion S c R) b, b ∈ segment o z) ∧
        connectedComponentIn (cutRegion S c R) b ≠ connectedComponentIn (cutRegion S c R) o := by
  obtain ⟨a, ha, hagate⟩ := exists_entrance_of_cut_component h hS hSconv c R ho hx
  obtain ⟨p, hp, q, hq, hpq⟩ := hTwo
  have hOther : ∃ b ∈ closure (connectedComponentIn (S \ cutRegion S c R) x) ∩ cutRegion S c R,
      a ≠ b := by
    by_cases hap : a = p
    · exact ⟨q, hq, hap.symm ▸ hpq⟩
    · exact ⟨p, hp, hap⟩
  obtain ⟨b, hb, hab⟩ := hOther
  have hao := hagate b hb.1
  have hbgate := exit_gate_to_region_component h hb.2 ha.1 hb.1 hao hab
  refine ⟨a, ha, b, hb, hab, hao, hbgate, fun he ↦ ?_⟩
  have hoe : o ∈ connectedComponentIn (cutRegion S c R) b := he.symm ▸ mem_connectedComponentIn ho
  have hob := mem_segment_iff.mp (hbgate o hoe)
  rw [dist_self] at hob
  have hoba := mem_segment_iff.mp hao
  have hzero : dist a b = 0 := by
    linarith [dist_nonneg (x := o) (y := b), dist_nonneg (x := o) (y := a), dist_comm b o,
      dist_nonneg (x := a) (y := b)]
  exact (ne_of_gt (dist_pos.mpr hab)) hzero

/-- Exterior components with at least two attachments. The orientation theorem and the
no-heavy condition identify these with the two-attachment components of the cut. -/
@[expose] def multiAttachmentComponents (S U : Set X) : Set (Set X) :=
  {W | ∃ x ∈ S \ U, W = connectedComponentIn (S \ U) x ∧
    ∃ a ∈ closure W ∩ U, ∃ b ∈ closure W ∩ U, a ≠ b}

/-- The components with at least two attachments inject into the nonroot components
of the cut region, giving the count needed for the total number of pieces. -/
theorem exists_multiAttachment_components_finset [Finite ι] (h : TreeMetric X)
    {S : Set X} (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) {o : X} (ho : o ∈ cutRegion S c R) (C : Finset (Set X))
    (hC : (↑C : Set (Set X)) = (connectedComponentIn (cutRegion S c R)) '' (cutRegion S c R)) :
    ∃ D : Finset (Set X), (↑D : Set (Set X)) = multiAttachmentComponents S (cutRegion S c R) ∧
      D.card ≤ C.card - 1 := by
  classical
  let U := cutRegion S c R
  let F := multiAttachmentComponents S U
  let : Nonempty X := ⟨o⟩
  have hex (W : Set X) (hW : W ∈ F) :
      ∃ x ∈ S \ U, W = connectedComponentIn (S \ U) x ∧
        ∃ a ∈ closure W ∩ U, ∃ b ∈ closure W ∩ U, a ≠ b ∧ a ∈ segment o b ∧
          (∀ z ∈ connectedComponentIn U b, b ∈ segment o z) ∧
          connectedComponentIn U b ≠ connectedComponentIn U o := by
    obtain ⟨x, hx, rfl, hTwo⟩ := hW
    exact ⟨x, hx, rfl, exists_exit_of_cut_component h hS hSconv c R ho hx hTwo⟩
  choose! x hx hxeq a ha b hb hne hab hgate hnot using hex
  let target (W : Set X) := connectedComponentIn U (b W)
  let C' := C.erase (connectedComponentIn U o)
  have hmap : Set.MapsTo target F (↑C' : Set (Set X)) := by
    intro W hW
    apply Finset.mem_erase.mpr
    refine ⟨hnot W hW, ?_⟩
    change target W ∈ (↑C : Set (Set X))
    rw [hC]
    exact ⟨b W, (hb W hW).2, rfl⟩
  have hinj : Set.InjOn target F := by
    intro W hW V hV he
    have hbW : b W ∈ target V := he ▸ mem_connectedComponentIn (hb W hW).2
    have hbV : b V ∈ target W := he.symm ▸ mem_connectedComponentIn (hb V hV).2
    have hWg := mem_segment_iff.mp (hgate W hW (b V) hbV)
    have hVg := mem_segment_iff.mp (hgate V hV (b W) hbW)
    have hbe : b W = b V := dist_eq_zero.mp (le_antisymm
      (by linarith [dist_comm (b V) (b W)]) dist_nonneg)
    have hxW := hxeq W hW
    have hxV := hxeq V hV
    rw [hxW, hxV]
    exact two_component_exits_unique h
      (by simpa only [← hxW] using (ha W hW).1)
      (by simpa only [← hxV] using (ha V hV).1)
      (by simpa only [← hxW] using (hb W hW).1)
      (by simpa only [← hxV] using (hb V hV).1)
      (hab W hW) (hab V hV) (hne W hW) (hne V hV) hbe
  have hfinite : F.Finite := Set.Finite.of_injOn hmap hinj C'.finite_toSet
  refine ⟨hfinite.toFinset, hfinite.coe_toFinset, ?_⟩
  have hoC : connectedComponentIn U o ∈ C := by
    change connectedComponentIn U o ∈ (↑C : Set (Set X))
    rw [hC]
    exact mem_image_of_mem _ ho
  have hcard : hfinite.toFinset.card ≤ C'.card := Finset.card_le_card_of_injOn target
    (by simpa only [hfinite.coe_toFinset] using hmap)
    (by simpa only [hfinite.coe_toFinset] using hinj)
  exact hcard.trans_eq (Finset.card_erase_of_mem hoC)

/-- Every exterior component is counted either by a distinct core leaf or by a
nonroot component of the cut region. -/
theorem exists_exterior_components_finset [Finite ι] (h : TreeMetric X)
    {S : Set X} (hS : IsClosed S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (R : ℝ) {o : X} (ho : o ∈ cutRegion S c R) (C : Finset (Set X))
    (hC : (↑C : Set (Set X)) = (connectedComponentIn (cutRegion S c R)) '' (cutRegion S c R))
    (L : Finset X) (hL : leaves S ⊆ ↑L) :
    ∃ E : Finset (Set X), (↑E : Set (Set X)) =
      (connectedComponentIn (S \ cutRegion S c R)) '' (S \ cutRegion S c R) ∧
      E.card ≤ L.card + (C.card - 1) := by
  classical
  let U := cutRegion S c R
  let F := (connectedComponentIn (S \ U)) '' (S \ U)
  obtain ⟨C₁, hC₁, hC₁mem⟩ := exists_single_attachment_components_bound h hS hSconv c R L hL
  obtain ⟨C₂, hC₂mem, hC₂⟩ := exists_multiAttachment_components_finset h hS hSconv c R ho C hC
  have hsub : F ⊆ (↑(C₁ ∪ C₂) : Set (Set X)) := by
    rintro W ⟨x, hx, rfl⟩
    let W := connectedComponentIn (S \ U) x
    obtain ⟨a, ha⟩ := exists_cut_attachment h hS hSconv c R hx ⟨o, ho⟩
    by_cases hOnly : closure W ∩ U ⊆ {a}
    · exact Finset.mem_union.mpr (Or.inl (hC₁mem x hx a ha hOnly))
    · obtain ⟨b, hb, hba⟩ : ∃ b ∈ closure W ∩ U, b ≠ a := by
        by_contra! h
        exact hOnly fun p hp ↦ h p hp
      apply Finset.mem_union.mpr
      right
      change W ∈ (↑C₂ : Set (Set X))
      rw [hC₂mem]
      exact ⟨x, hx, rfl, a, ha, b, hb, Ne.symm hba⟩
  have hFinite : F.Finite := (C₁ ∪ C₂).finite_toSet.subset hsub
  refine ⟨hFinite.toFinset, hFinite.coe_toFinset, ?_⟩
  have hcard : hFinite.toFinset.card ≤ (C₁ ∪ C₂).card := Finset.card_le_card (by
    intro W hW
    exact hsub (hFinite.mem_toFinset.mp hW))
  exact hcard.trans ((Finset.card_union_le _ _).trans (add_le_add hC₁ hC₂))

end Burning
