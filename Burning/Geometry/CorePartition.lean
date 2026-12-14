module

public import Burning.Geometry.CutCounts

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm)

variable {X ι : Type*} [MetricSpace X]

omit [MetricSpace X] in
private def regroup {J I : Type*} (A : J → Set X) (target : J → I) (i : I) : Set X :=
  ⋃ j, ⋃ _ : target j = i, A j

omit [MetricSpace X] in
private theorem mem_regroup {J I : Type*} {A : J → Set X} {target : J → I} {i : I} {x : X} :
    x ∈ regroup A target i ↔ ∃ j, target j = i ∧ x ∈ A j := by
  simp only [regroup, mem_iUnion]
  constructor <;> rintro ⟨j, hj, hx⟩ <;> exact ⟨j, hj, hx⟩

omit [MetricSpace X] in
private theorem regroup_inter_finite {J I : Type*} [Finite J]
    {A : J → Set X} {target : J → I}
    (hpair : ∀ j k, j ≠ k → (A j ∩ A k).Finite) {i i' : I} (hne : i ≠ i') :
    (regroup A target i ∩ regroup A target i').Finite := by
  classical
  let B (p : J × J) := if p.1 ≠ p.2 then A p.1 ∩ A p.2 else ∅
  have hB (p : J × J) : (B p).Finite := by
    by_cases h : p.1 ≠ p.2
    · simpa only [B, ite_eq_left h] using hpair p.1 p.2 h
    · simpa only [B, ite_eq_right h] using (finite_empty : (∅ : Set X).Finite)
  refine (finite_iUnion hB).subset fun x hx ↦ ?_
  obtain ⟨j, hj, hxj⟩ := mem_regroup.mp hx.1
  obtain ⟨k, hk, hxk⟩ := mem_regroup.mp hx.2
  have hjk : j ≠ k := fun he ↦ hne (hj.symm.trans (he ▸ hk))
  exact mem_iUnion.mpr ⟨(j,k), by simpa only [B, ite_eq_left hjk] using
    (show x ∈ A j ∩ A k from ⟨hxj, hxk⟩)⟩

private theorem regroup_compact {J I : Type*} [Finite J] {A : J → Set X} {target : J → I}
    (hA : ∀ j, IsCompact (A j)) (i : I) : IsCompact (regroup A target i) := by
  classical
  unfold regroup
  apply isCompact_iUnion
  intro j
  by_cases h : target j = i
  · have hs : (⋃ _ : target j = i, A j) = A j := by ext x; simp [h]
    rw [hs]
    exact hA j
  · simp [h]

/-- Points in the closure of a cut exterior subset are at least the cutoff radius
from each centre. -/
theorem cutoff_le_dist_of_mem_exterior_closure {S W : Set X} {c : ι → X} {R : ℝ}
    (hW : W ⊆ S \ cutRegion S c R) {p : X} (hp : p ∈ closure W) (i : ι) :
    R ≤ dist p (c i) := by
  by_contra! h
  have hopen := isOpen_ball.mem_nhds (mem_ball.mpr h : p ∈ ball (c i) R)
  obtain ⟨q, hqB, hq⟩ := mem_closure_iff_nhds.mp hp _ hopen
  have hqS := (hW hq).1
  exact (hW hq).2 ⟨hqS, mem_iUnion.mpr ⟨i, mem_closedBall.mpr (mem_ball.mp hqB).le⟩⟩

/-- Finite core partition from the separated-radius cuts. A retained outside component
is indexed separately; every other exterior component is attached to one cut cell. -/
structure CoreCutPartition [LinearOrder ι] (S : Set X) (c : ι → X) (b R : ℝ) (q : ℕ) where
  regionComponents : Finset (Set X)
  regionComponents_eq : (↑regionComponents : Set (Set X)) =
    (connectedComponentIn (cutRegion S c R)) '' (cutRegion S c R)
  retained : Finset (Set X)
  retained_card : retained.card ≤ q + (regionComponents.card - 1)
  pieces : (ι ⊕ ↥retained) → Set X
  pieces_subset : ∀ i, pieces i ⊆ S
  compact : ∀ i, IsCompact (pieces i)
  nonempty : ∀ i, (pieces i).Nonempty
  segment_closed : ∀ i, ∀ a ∈ pieces i, ∀ b' ∈ pieces i, segment a b' ⊆ pieces i
  cover : (⋃ i, pieces i) = S
  finite_inter : ∀ i j, i ≠ j → (pieces i ∩ pieces j).Finite
  cut_radius : ∀ i, pieces (.inl i) ⊆ closedBall (c i) (R + b)
  cut_ball : ∀ i, S ∩ closedBall (c i) b ⊆ pieces (.inl i)
  cut_on_region : ∀ i, pieces (.inl i) ∩ cutRegion S c R = closure (nearestCell S c R i)
  retained_component : ∀ i : ↥retained, ∃ x ∈ S \ cutRegion S c R,
    (i : Set X) = connectedComponentIn (S \ cutRegion S c R) x
  retained_is_closure : ∀ i : ↥retained, pieces (.inr i) = closure (i : Set X)
  retained_not_small : ∀ i : ↥retained, ∀ a ∈ closure (i : Set X) ∩ cutRegion S c R,
    (closure (i : Set X) ∩ cutRegion S c R ⊆ {a}) →
      ∃ x ∈ closure (i : Set X), b ≤ dist a x
  retained_no_heavy : ∀ i : ↥retained, ∀ x ∈ pieces (.inr i), ¬ HeavyAt S b x

/-- Construct the core pieces by assigning each short one-attachment component to
a closed nearest-centre cell containing its attachment and retaining the rest. -/
theorem nonempty_coreCutPartition [CompactSpace X] [Fintype ι] [LinearOrder ι]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (c : ι → X) (hc : ∀ i, c i ∈ S) {b R : ℝ} (hb : 0 ≤ b) (hR : 2 * b < R)
    (hsep : ∀ i j, i ≠ j → 2 * b < dist (c i) (c j))
    (hheavy : ∀ x, HeavyAt S b x → ∃ i, dist x (c i) ≤ 2 * b)
    {o : X} (ho : o ∈ cutRegion S c R) (L : Finset X) (hL : leaves S ⊆ ↑L) :
    ∃ P : CoreCutPartition S c b R L.card, P.regionComponents.card ≤ Fintype.card ι := by
  classical
  let U := cutRegion S c R
  let base (i : ι) := closure (nearestCell S c R i)
  have hR₀ : 0 ≤ R := by linarith
  have hRb : b ≤ R := by linarith
  have hbaseU (i : ι) : base i ⊆ U := fun _ hx ↦
    ⟨(closure_nearestCell_subset hS.isClosed hx).1.1,
      mem_iUnion.mpr ⟨i, (closure_nearestCell_subset hS.isClosed hx).1.2⟩⟩
  have hUbase : U ⊆ ⋃ i, base i := by
    intro x hx
    change x ∈ S ∩ ⋃ i, closedBall (c i) R at hx
    rw [← iUnion_nearestCell] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩
  have hbaseConv (i : ι) : IsCompact (base i) ∧
      ∀ a ∈ base i, ∀ b' ∈ base i, segment a b' ⊆ base i :=
    closure_nearestCell_compact_convex h.1 hS hconv (hc i)
  have hbaseR (i : ι) : base i ⊆ closedBall (c i) R :=
    fun _ hx ↦ (closure_nearestCell_subset hS.isClosed hx).1.2
  obtain ⟨C, hCcard, hC⟩ := exists_cutRegion_components_finset h hconv c hc hR₀
  obtain ⟨E, hE, hEcard⟩ := exists_exterior_components_finset h hS.isClosed hconv c R ho C hC L hL
  have hcomponent {W : Set X} (hW : W ∈ E) :
      ∃ x ∈ S \ U, W = connectedComponentIn (S \ U) x := by
    change W ∈ (↑E : Set (Set X)) at hW
    rw [hE] at hW
    obtain ⟨x, hx, he⟩ := hW
    exact ⟨x, hx, he.symm⟩
  have hexSub {W : Set X} (hW : W ∈ E) : W ⊆ S \ U := by
    obtain ⟨x, _, rfl⟩ := hcomponent hW
    exact connectedComponentIn_subset _ _
  have hexSubC {W : Set X} (hW : W ∈ E) : closure W ⊆ S :=
    closure_minimal (fun _ hx ↦ (hexSub hW hx).1) hS.isClosed
  have hexConv {W : Set X} (hW : W ∈ E) :
      ∀ a ∈ closure W, ∀ b' ∈ closure W, segment a b' ⊆ closure W := by
    obtain ⟨x, _, rfl⟩ := hcomponent hW
    exact fun _ ha _ hb ↦ segment_subset_closure_of_segment_closed h.1
      (fun _ hu _ hv ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn hu hv)
      ha hb
  have hexNoHeavy {W : Set X} (hW : W ∈ E) (x : X) (hx : x ∈ closure W) :
      ¬ HeavyAt S b x := by
    intro hh
    obtain ⟨i, hi⟩ := hheavy x hh
    exact (not_le_of_gt (hi.trans_lt hR)) (cutoff_le_dist_of_mem_exterior_closure (hexSub hW) hx i)
  have hattachFinite {W : Set X} (hW : W ∈ E) : (closure W ∩ U).Finite := by
    obtain ⟨x, _, rfl⟩ := hcomponent hW
    obtain ⟨V, _, hsub⟩ := exists_two_cut_attachments h c hb hRb
      (connectedComponentIn_subset _ _)
      (fun _ ha _ hb ↦ segment_subset_of_isPreconnected h isPreconnected_connectedComponentIn ha hb)
      (fun x hx ↦ hexNoHeavy hW x (subset_closure hx)) hc
    exact V.finite_toSet.subset hsub
  let shallow (W : Set X) := ∃ a ∈ closure W ∩ U, ∃ i : ι, a ∈ base i ∧
    closure W ∩ U ⊆ {a} ∧ ∀ x ∈ closure W, dist a x < b
  let E' := E.filter (fun W ↦ ¬shallow W)
  have nonemptyI : Nonempty ι := by
    obtain ⟨i, _⟩ := mem_iUnion.mp ho.2
    exact ⟨i⟩
  choose! a ha j haj hOne hshort using fun W (hW : shallow W) ↦ hW
  let J := ι ⊕ ↥E
  let K := ι ⊕ ↥E'
  let atomic : J → Set X := fun j ↦ match j with
    | .inl i => base i
    | .inr W => closure (W : Set X)
  let target : J → K := fun k ↦ match k with
    | .inl i => .inl i
    | .inr W => if h : shallow W then .inl (j W)
      else .inr ⟨W, Finset.mem_filter.mpr ⟨W.property, h⟩⟩
  let P := regroup atomic target
  have hAtomicSub (j : J) : atomic j ⊆ S := by
    rcases j with i | W
    · exact fun _ hx ↦ (hbaseU i hx).1
    · exact hexSubC W.property
  have hAtomicComp (j : J) : IsCompact (atomic j) := by
    rcases j with i | W
    · exact (hbaseConv i).1
    · exact isClosed_closure.isCompact
  have hAtomicFinite (j k : J) (hne : j ≠ k) : (atomic j ∩ atomic k).Finite := by
    rcases j with i | W <;> rcases k with j | V
    · have hne' : i ≠ j := fun he ↦ hne (congrArg Sum.inl he)
      obtain ⟨m, _, _, hsub⟩ := closure_nearestCell_inter_subset_midpoint
        h hS.isClosed c R hne'
      exact (finite_singleton m).subset hsub
    · exact (hattachFinite V.property).subset (fun _ hx ↦ ⟨hx.2, hbaseU i hx.1⟩)
    · exact (hattachFinite W.property).subset (fun _ hx ↦ ⟨hx.1, hbaseU j hx.2⟩)
    · refine (hattachFinite W.property).subset fun x hx ↦ ⟨hx.1, ?_⟩
      by_contra hxu
      obtain ⟨w, hw, hW⟩ := hcomponent W.property
      obtain ⟨v, hv, hV⟩ := hcomponent V.property
      have hxQ : x ∈ S \ U := ⟨hexSubC W.property hx.1, hxu⟩
      have hxW : x ∈ connectedComponentIn (S \ U) w :=
        mem_connectedComponentIn_of_mem_closure hw hxQ (hW ▸ hx.1)
      have hxV : x ∈ connectedComponentIn (S \ U) v :=
        mem_connectedComponentIn_of_mem_closure hv hxQ (hV ▸ hx.2)
      exact hne (congrArg Sum.inr (Subtype.ext
        (hW.trans ((connectedComponentIn_eq hxW).trans (connectedComponentIn_eq hxV).symm) |>.trans hV.symm)))
  have hbaseP (i : ι) : base i ⊆ P (.inl i) :=
    fun _ hx ↦ mem_regroup.mpr ⟨.inl i, rfl, hx⟩
  have hret (W : ↥E') : P (.inr W) = closure (W : Set X) := by
    have hW : (W : Set X) ∈ E ∧ ¬ shallow W := Finset.mem_filter.mp W.property
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hka⟩ := mem_regroup.mp hx
      rcases k with j | V
      · change (Sum.inl j : K) = Sum.inr W at hk
        cases hk
      · by_cases hV : shallow V
        · simp [target, hV] at hk
        · let V' : ↥E' := ⟨V, Finset.mem_filter.mpr ⟨V.property, hV⟩⟩
          have htarget : target (.inr V) = (Sum.inr V' : K) := by
            simp only [target, dite_eq_right hV, V']
          have he : V' = W := Sum.inr.inj (htarget.symm.trans hk)
          have hvw : (V : Set X) = W := congrArg Subtype.val he
          simpa only [atomic, hvw] using hka
    · intro hx
      exact mem_regroup.mpr ⟨.inr ⟨W, hW.1⟩, by simp [target, hW.2], hx⟩
  have hleg (i : ι) {x : X} (hx : x ∈ P (.inl i)) :
      ∃ z ∈ base i, segment x z ⊆ P (.inl i) ∧ dist x z ≤ b := by
    obtain ⟨k, hk, hka⟩ := mem_regroup.mp hx
    rcases k with l | W
    · change Sum.inl l = Sum.inl i at hk
      have he := Sum.inl.inj hk
      subst l
      refine ⟨x, hka, fun y hy ↦ hbaseP i ((hbaseConv i).2 _ hka _ hka hy), by simpa⟩
    · by_cases hs : shallow W
      · have htarget : target (.inr W) = (Sum.inl (j W) : K) := by simp [target, hs]
        have he : j W = i := Sum.inl.inj (htarget.symm.trans hk)
        refine ⟨a W hs, he ▸ haj W hs, ?_, ?_⟩
        · intro y hy
          exact mem_regroup.mpr ⟨.inr W, hk, hexConv W.property _ hka _ (ha W hs).1 hy⟩
        · rw [dist_comm x (a W hs)]
          exact (hshort W hs x hka).le
      · simp [target, hs] at hk
  let Pdata : CoreCutPartition S c b R L.card :=
    { regionComponents := C
      regionComponents_eq := hC
      retained := E'
      retained_card := (Finset.card_filter_le _ _).trans hEcard
      pieces := P
      pieces_subset := fun i x hx ↦ by
        obtain ⟨k, _, hk⟩ := mem_regroup.mp hx
        exact hAtomicSub k hk
      compact := regroup_compact hAtomicComp
      nonempty := fun i ↦ by
        rcases i with i | W
        · exact ⟨c i, hbaseP i (subset_closure
            (ball_inter_subset_nearestCell hRb hsep i ⟨hc i, mem_closedBall_self hb⟩))⟩
        · rw [hret W]
          obtain ⟨x, hx, hxc⟩ := hcomponent (Finset.mem_filter.mp W.property).1
          exact ⟨x, subset_closure (hxc.symm ▸ mem_connectedComponentIn hx)⟩
      segment_closed := fun i x hx y hy ↦ by
        rcases i with i | W
        · obtain ⟨a, ha, hxa, _⟩ := hleg i hx
          obtain ⟨b, hb', hyb, _⟩ := hleg i hy
          intro z hz
          rcases segment_subset_union_segments h.1 x y a hz with hz | hz
          · exact hxa hz
          rcases segment_subset_union_segments h.1 a y b hz with hz | hz
          · exact hbaseP i ((hbaseConv i).2 _ ha _ hb' hz)
          · exact hyb (RealTree.segment_comm b y ▸ hz)
        · rw [hret W] at hx hy ⊢
          exact hexConv (Finset.mem_filter.mp W.property).1 x hx y hy
      cover := by
        ext x
        constructor
        · intro hx
          obtain ⟨_, hx⟩ := mem_iUnion.mp hx
          obtain ⟨j, _, hj⟩ := mem_regroup.mp hx
          exact hAtomicSub j hj
        · intro hx
          by_cases hU : x ∈ U
          · obtain ⟨i, hi⟩ := mem_iUnion.mp (hUbase hU)
            exact mem_iUnion.mpr ⟨.inl i, hbaseP i hi⟩
          · let W := connectedComponentIn (S \ U) x
            have hW : W ∈ E := by
              change W ∈ (↑E : Set (Set X))
              rw [hE]
              exact ⟨x, ⟨hx, hU⟩, rfl⟩
            let k : J := .inr ⟨W, hW⟩
            exact mem_iUnion.mpr ⟨target k, mem_regroup.mpr
              ⟨k, rfl, subset_closure (mem_connectedComponentIn ⟨hx, hU⟩)⟩⟩
      finite_inter := fun _ _ hne ↦ regroup_inter_finite hAtomicFinite hne
      cut_radius := fun i x hx ↦ by
        obtain ⟨z, hz, _, hxz⟩ := hleg i hx
        have hdist := mem_closedBall.mp (hbaseR i hz)
        exact mem_closedBall.mpr (by linarith [dist_triangle x z (c i)])
      cut_ball := fun i x hx ↦ hbaseP i (subset_closure (ball_inter_subset_nearestCell hRb hsep i hx))
      cut_on_region := fun i ↦ by
        ext x
        constructor
        · rintro ⟨hx, hxU⟩
          obtain ⟨k, hk, hka⟩ := mem_regroup.mp hx
          rcases k with l | W
          · change Sum.inl l = Sum.inl i at hk
            exact (Sum.inl.inj hk) ▸ hka
          · by_cases hs : shallow W
            · have htarget : target (.inr W) = (Sum.inl (j W) : K) := by simp [target, hs]
              have he := Sum.inl.inj (htarget.symm.trans hk)
              have hxa := mem_singleton_iff.mp (hOne W hs ⟨hka, hxU⟩)
              rw [hxa, ← he]
              exact haj W hs
            · simp [target, hs] at hk
        · exact fun hx ↦ ⟨hbaseP i hx, hbaseU i hx⟩
      retained_component := fun i ↦ hcomponent (Finset.mem_filter.mp i.property).1
      retained_is_closure := hret
      retained_not_small := fun i a ha hOne ↦ by
        by_contra! hsmall
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hUbase ha.2)
        exact (Finset.mem_filter.mp i.property).2 ⟨a, ha, j, hj, hOne, hsmall⟩
      retained_no_heavy := fun i x hx ↦ by
        rw [hret i] at hx
        exact hexNoHeavy (Finset.mem_filter.mp i.property).1 x hx }
  exact ⟨Pdata, hCcard⟩

end Burning
