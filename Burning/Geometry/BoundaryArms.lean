module

public import Burning.Geometry.BoundaryGeometry
public import Burning.Geometry.CutGain

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment openSegment segment_comm mem_segment_iff mem_openSegment_iff)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [LinearOrder ι]

/-- The length-`b` open rootward segments at the retained boundary points. -/
structure RetainedBoundaryArms {S : Set X} {c : ι → X} {b R : ℝ} {q : ℕ}
    (P : CoreCutPartition S c b R q) where
  points : Finset X
  card_ge : P.retained.card ≤ points.card
  armStart : ↥points → X
  armLength : ∀ x : ↥points, dist (armStart x) x.val = b
  core : ∀ x : ↥points, openSegment (armStart x) x.val ⊆ cutRegion S c R
  far : ∀ x : ↥points, ∀ z ∈ openSegment (armStart x) x.val, ∀ i, b < dist z (c i)
  pairwise : ∀ x y : ↥points, x ≠ y →
    Disjoint (openSegment (armStart x) x.val) (openSegment (armStart y) y.val)
  cut_hits_two : ∀ i x y, (segment x y ∩ cutRegion S c R ⊆ closure (nearestCell S c R i)) →
    ∃ B : Finset ↥points, B.card ≤ 2 ∧
      ∀ p : ↥points, p ∈ B ↔ ((openSegment (armStart p) p.val) ∩ segment x y).Nonempty

/-- At a regular cut radius the retained boundary arms are disjoint, avoid the
centre tripods, and each cut diameter can meet at most two of them. -/
theorem CoreCutPartition.exists_retainedBoundaryArms [Fintype ι] (h : TreeMetric X)
    {S : Set X} (hS : IsClosed S) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {c : ι → X} (hc : ∀ i, c i ∈ S) {b R : ℝ} (hb : 0 < b) (hR : 3 * b < R)
    (hsep : ∀ i j, i ≠ j → 2 * b < dist (c i) (c j))
    (hheavy : ∀ x, HeavyAt S b x → ∃ i, dist x (c i) ≤ 2 * b)
    (hreg : ∀ x, BranchingAt S x → ∀ i, R ≠ dist x (c i))
    {q : ℕ} (P : CoreCutPartition S c b R q) {o : X} (ho : o ∈ cutRegion S c R) :
    Nonempty (RetainedBoundaryArms P) := by
  classical
  let U := cutRegion S c R
  let A (W : ↥P.retained) := closure (W : Set X) ∩ U
  have hRb : b ≤ R := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hWsub (W : ↥P.retained) : (W : Set X) ⊆ S \ U := by
    obtain ⟨x, _, he⟩ := P.retained_component W
    rw [he]
    exact connectedComponentIn_subset _ _
  have hAfinite (W : ↥P.retained) : (A W).Finite := by
    obtain ⟨x, _, he⟩ := P.retained_component W
    have hsub : (W : Set X) ⊆ S \ U := hWsub W
    have hwconv : ∀ a ∈ (W : Set X), ∀ b' ∈ (W : Set X), segment a b' ⊆ (W : Set X) := by
      rw [he]
      exact fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb
    obtain ⟨V, _, hV⟩ := exists_two_cut_attachments h c hb.le hRb hsub hwconv
      (fun z hz ↦ P.retained_no_heavy W z (P.retained_is_closure W ▸ subset_closure hz)) hc
    exact V.finite_toSet.subset hV
  let allBoundary := ⋃ W, A W
  have hfin : allBoundary.Finite := finite_iUnion hAfinite
  let E := hfin.toFinset
  have hE (x : X) : x ∈ E ↔ ∃ W, x ∈ A W :=
    hfin.mem_toFinset.trans mem_iUnion
  have hEvery (W : ↥P.retained) : (A W).Nonempty := by
    obtain ⟨r, hr, hW⟩ := P.retained_component W
    change (closure (W : Set X) ∩ U).Nonempty
    rw [hW]
    exact exists_cut_attachment h hS hSconv c R hr ⟨o, ho⟩
  have hfarA {W : ↥P.retained} {x : X} (hx : x ∈ A W) (i : ι) : R ≤ dist x (c i) :=
    cutoff_le_dist_of_mem_exterior_closure (hWsub W) hx.1 i
  have hnbA {W : ↥P.retained} {x : X} (hx : x ∈ A W) : ¬ BranchingAt S x := by
    intro hbranch
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2.2
    exact hreg x hbranch i (le_antisymm (hfarA hx i) hi)
  have hcComp {x : X} (hx : x ∈ U) : ∃ i, c i ∈ connectedComponentIn U x :=
    exists_center_mem_cutRegion_component h hSconv c hc hR₀ hx
  have hCard : P.retained.card ≤ E.card := by
    let pick (W : ↥P.retained) := (hEvery W).choose
    have hpick (W : ↥P.retained) : pick W ∈ A W := (hEvery W).choose_spec
    have hinj : Function.Injective pick := by
      intro W W' he
      obtain ⟨r, hr, hW⟩ := P.retained_component W
      obtain ⟨s, hs, hW'⟩ := P.retained_component W'
      have hp := hpick W
      have hp' : pick W ∈ A W' := he.symm ▸ hpick W'
      obtain ⟨i, hi⟩ := hcComp hp.2
      have hne : c i ≠ pick W := by
        intro he
        have hfar := hfarA hp i
        rw [he, dist_self] at hfar
        linarith
      have hec := exterior_components_eq_of_shared_nonbranching_attachment h hr hs
        (hW ▸ hp) (hW' ▸ hp') hi hne (fun _ hx ↦ hx.1) (hnbA hp)
      exact Subtype.ext (hW.trans (hec.trans hW'.symm))
    have hcard : (Finset.univ : Finset ↥P.retained).card ≤ E.card :=
      Finset.card_le_card_of_injOn pick (fun W _ ↦ (hE _).mpr ⟨W, hpick W⟩) hinj.injOn
    simpa using hcard
  let V (x : X) := connectedComponentIn U x
  have hex (p : ↥E) : ∃ W : ↥P.retained, (p : X) ∈ A W := (hE _).mp p.property
  choose W hW using hex
  obtain ⟨i₀, _⟩ := hcComp ho
  let rootIndex (V : Set X) : ι := if h : ∃ i, c i ∈ V then h.choose else i₀
  let r (p : ↥E) := c (rootIndex (V p))
  have hrV (p : ↥E) : r p ∈ V p := by
    have he : ∃ i, c i ∈ V p := hcComp (hW p).2
    change c (if h : ∃ i, c i ∈ V p then h.choose else i₀) ∈ V p
    rw [dite_eq_left he]
    exact he.choose_spec
  have hrU (p : ↥E) : r p ∈ U := connectedComponentIn_subset _ _ (hrV p)
  have hVr (p : ↥E) : V p = connectedComponentIn U (r p) := connectedComponentIn_eq (hrV p)
  have hleaf (p : ↥E) : (p : X) ∈ leaves (connectedComponentIn U (r p)) := by
    obtain ⟨root, hroot, he⟩ := P.retained_component (W p)
    rw [← hVr p]
    exact leaf_cutRegion_component_of_nonbranching_attachment h hroot
      (he ▸ hW p) (fun _ hx ↦ hx.1) (hnbA (hW p))
  have hfar (p : ↥E) (i : ι) : R ≤ dist (p : X) (c i) := hfarA (hW p) i
  have hroot_dist (p : ↥E) : R ≤ dist (r p) (p : X) := by
    rw [dist_comm]
    exact hfar p _
  have hArm (p : ↥E) : ∃ z ∈ segment (r p) (p : X), dist z (p : X) = b := by
    obtain ⟨z, hz, _, hzp⟩ := exists_point_on_segment_at_dist h
      (a := r p) (b := (p : X)) (t := dist (r p) (p : X) - b)
      (by linarith [hroot_dist p]) (by linarith)
    exact ⟨z, hz, by linarith⟩
  choose arm harm hlen using hArm
  have htip (p : ↥E) : ∃ y ∈ S, b ≤ dist (p : X) y ∧ (p : X) ∈ segment (r p) y := by
    obtain ⟨y, hy, hdy, hdir⟩ := P.exists_long_outward h hSconv hc hb hRb (W p) (hW p)
    obtain ⟨x, hx, hxc⟩ := P.retained_component (W p)
    have hxp : x ≠ (p : X) := fun he ↦ hx.2 (he.symm ▸ (hW p).2)
    have hrp : r p ≠ (p : X) := fun he ↦ by
      have hh := hroot_dist p
      rw [he, dist_self] at hh
      linarith
    have hxcl : x ∈ closure (W p : Set X) := hxc.symm ▸ subset_closure (mem_connectedComponentIn hx)
    have hdirx := hdir x hxcl hxp
    have hd := openTreeDirection_ne_between_adjacent_cut_components h hx
      (hxc ▸ hW p) (hrV p) hrp
    refine ⟨y, hy, hdy, mem_segment_of_openTreeDirection_ne h.1 ?_⟩
    exact fun he ↦ hd (hdirx.symm.trans he.symm)
  choose tip htipS htipDist htipPath using htip
  let arc (p : ↥E) := openSegment (arm p) (p : X)
  let dir (p : ↥E) := openTreeDirection (arm p) (p : X)
  have hVseg (p : ↥E) : segment (arm p) (p : X) ⊆ V p := by
    have hconvV {x y : X} (hx : x ∈ V p) (hy : y ∈ V p) : segment x y ⊆ V p :=
      segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn hx hy
    have hpV : (p : X) ∈ V p := mem_connectedComponentIn (hW p).2
    exact hconvV (hconvV (hrV p) hpV (harm p)) hpV
  have harcV (p : ↥E) : arc p ⊆ V p := fun _ hx ↦ hVseg p (mem_openSegment_iff.mp hx).1
  have harcDir (p : ↥E) : arc p ⊆ dir p := by
    intro z hz
    obtain ⟨hzseg, hzna, _⟩ := mem_openSegment_iff.mp hz
    change 0 < gromovProduct (arm p) (p : X) z
    rw [gromovProduct_eq]
    linarith [mem_segment_iff.mp hzseg, dist_pos.mpr hzna, dist_comm (arm p) z, dist_comm (p : X) z]
  have hdirDisj (p p' : ↥E) (hne : p ≠ p') (he : V p = V p') : Disjoint (dir p) (dir p') := by
    have hroot : r p = r p' := congrArg (fun U : Set X ↦ c (rootIndex U)) he
    have hpLeaf : (p' : X) ∈ leaves (connectedComponentIn U (r p)) := by
      rw [hroot]
      exact hleaf p'
    have hpArm : arm p' ∈ segment (r p) (p' : X) := by
      rw [hroot]
      exact harm p'
    have hpTip : (p' : X) ∈ segment (r p) (tip p') := by
      rw [hroot]
      exact htipPath p'
    exact inward_boundary_directions_disjoint h c hb hR hheavy rfl (hrU p)
      (Subtype.coe_injective.ne hne) (hleaf p) hpLeaf (hfar p) (hfar p')
      (harm p) hpArm (hlen p) (hlen p') (htipS p) (htipS p')
      (htipPath p) hpTip (htipDist p) (htipDist p')
  have harcDisj (p p' : ↥E) (hne : p ≠ p') : Disjoint (arc p) (arc p') := by
    by_cases he : V p = V p'
    · exact (hdirDisj p p' hne he).mono (harcDir p) (harcDir p')
    · exact Set.disjoint_left.mpr fun z hz hz' ↦
        he ((connectedComponentIn_eq (harcV p hz)).trans (connectedComponentIn_eq (harcV p' hz')).symm)
  have hfarArc (p : ↥E) (z : X) (hz : z ∈ arc p) (i : ι) : b < dist z (c i) := by
    have hh := mem_segment_iff.mp (mem_openSegment_iff.mp hz).1
    linarith [hlen p, hfar p i, dist_triangle (p : X) z (c i),
      dist_comm (p : X) z, dist_nonneg (x := arm p) (y := z)]
  refine ⟨⟨E, hCard, arm, hlen, fun p _ hx ↦ connectedComponentIn_subset _ _ (harcV p hx),
    hfarArc, harcDisj, ?_⟩⟩
  intro i x y hD
  let hits := (Finset.univ : Finset ↥E).filter (fun p ↦ (arc p ∩ segment x y).Nonempty)
  have hhit (p : ↥E) : p ∈ hits ↔ (arc p ∩ segment x y).Nonempty := by simp [hits]
  have hCell (z : X) (hz : z ∈ closure (nearestCell S c R i)) :
      z ∈ connectedComponentIn U (c i) := by
    have hbc : c i ∈ closure (nearestCell S c R i) := subset_closure
      (ball_inter_subset_nearestCell hRb hsep i ⟨hc i, mem_closedBall_self hb.le⟩)
    -- The convexity and inclusion of the actual closed cell give the desired segment in U.
    have hcv : ∀ a ∈ closure (nearestCell S c R i), ∀ b' ∈ closure (nearestCell S c R i),
        segment a b' ⊆ closure (nearestCell S c R i) :=
      fun _ ha _ hb ↦ segment_subset_closure_of_segment_closed h.1
        (fun _ ha _ hb ↦ nearestCell_segment_closed h.1 hSconv (hc i) ha hb) ha hb
    have hsub : segment (c i) z ⊆ U := by
      intro w hw
      have hh := closure_nearestCell_subset hS (hcv _ hbc _ hz hw)
      exact ⟨hh.1.1, mem_iUnion.mpr ⟨i, hh.1.2⟩⟩
    exact (isPreconnected_segment h (c i) z).subset_connectedComponentIn
      (RealTree.left_mem_segment _ _) hsub (RealTree.right_mem_segment _ _)
  have hhitV (p : ↥E) (hp : p ∈ hits) :
      V p = connectedComponentIn U (c i) := by
    obtain ⟨z, hza, hz⟩ := (hhit p).mp hp
    have hzV := harcV p hza
    have hzU := connectedComponentIn_subset _ _ hzV
    exact (connectedComponentIn_eq hzV).trans (connectedComponentIn_eq (hCell z (hD ⟨hz,hzU⟩))).symm
  have hendpoint (p : ↥E) (hp : p ∈ hits) : x ∈ dir p ∨ y ∈ dir p := by
    obtain ⟨z, hza, hz⟩ := (hhit p).mp hp
    exact mem_openTreeDirection_endpoint_of_segment h.1 (harcDir p hza) hz
  let choice (p : ↥E) : Bool := if x ∈ dir p then true else false
  have hinj : Set.InjOn choice (↑hits : Set ↥E) := by
    intro p hp p' hp' he
    by_contra hn
    have hd := Set.disjoint_left.mp (hdirDisj p p' hn ((hhitV p hp).trans (hhitV p' hp').symm))
    by_cases hx : x ∈ dir p
    · have hx' : x ∈ dir p' := by
        by_contra hn
        simp [choice, hx, hn] at he
      exact hd hx hx'
    · have hx' : x ∉ dir p' := by
        intro hx'
        simp [choice, hx, hx'] at he
      exact hd ((hendpoint p hp).resolve_left hx) ((hendpoint p' hp').resolve_left hx')
  have hcard := Finset.card_le_card_of_injOn choice
    (t := (Finset.univ : Finset Bool)) (fun _ _ ↦ Finset.mem_univ _) hinj
  exact ⟨hits, by simpa using hcard, hhit⟩

end Burning
