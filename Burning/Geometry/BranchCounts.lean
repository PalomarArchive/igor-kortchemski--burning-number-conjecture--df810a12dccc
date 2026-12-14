module

public import Burning.Geometry.Directions
public import Burning.Geometry.TrimmedComponents
public import Burning.TreeDecomposition

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Three distinct directions at a point have representatives in the given set. -/
@[expose] def BranchingAt (S : Set X) (p : X) : Prop :=
  p ∈ S ∧ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ p ∧ y ≠ p ∧ z ≠ p ∧
    openTreeDirection p x ≠ openTreeDirection p y ∧
    openTreeDirection p y ≠ openTreeDirection p z ∧
    openTreeDirection p x ≠ openTreeDirection p z

theorem openTreeDirection_eq_of_mem_segment (h4 : RealTree.FourPoint X) {p a b : X}
    (hb : b ∈ segment p a) (hne : b ≠ p) :
    openTreeDirection p a = openTreeDirection p b := by
  apply treeDirection_eq_of_mem h4
  change 0 < gromovProduct p a b
  rw [gromovProduct_eq]
  linarith [mem_segment_iff.mp hb, dist_pos.mpr hne, dist_comm p b, dist_comm a b]

theorem openTreeDirection_ne_of_opposite {p x y : X}
    (hp : p ∈ segment x y) (hy : y ≠ p) :
    openTreeDirection p x ≠ openTreeDirection p y := by
  intro h
  have hc : y ∈ openTreeDirection p y := mem_own_treeDirection hy
  rw [← h] at hc
  change 0 < gromovProduct p x y at hc
  rw [gromovProduct_eq] at hc
  linarith [mem_segment_iff.mp hp, dist_comm p x]

/-- A positive-height heavy vertex is a branch point of its core. -/
theorem HeavyAt.branchingAt {C : Set X} {b : ℝ} (hb : 0 < b)
    {p : X} (hp : HeavyAt C b p) : BranchingAt C p := by
  obtain ⟨hp, x, hx, y, hy, z, hz, hxht, hyht, hzht, hxy, hyz, hxz⟩ := hp
  have hn {v : X} (hv : b ≤ dist p v) : v ≠ p := by
    rintro rfl
    simp only [dist_self] at hv
    exact (not_le_of_gt hb) hv
  exact ⟨hp, x, hx, y, hy, z, hz, hn hxht, hn hyht, hn hzht,
    openTreeDirection_ne_of_opposite hxy (hn hyht), openTreeDirection_ne_of_opposite hyz (hn hzht),
    openTreeDirection_ne_of_opposite hxz (hn hzht)⟩

omit [MetricSpace X] in
private theorem no_three_directions {A B a b c : Set X}
    (ha : a = A ∨ a = B) (hb : b = A ∨ b = B) (hc : c = A ∨ c = B)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> contradiction

private theorem dir_eq_or_of_segment (h4 : RealTree.FourPoint X)
    {p v q a : X} (hq : q ∈ segment p v) (ha : a ∈ segment p v) (haq : a ≠ q) :
    openTreeDirection q a = openTreeDirection q p ∨ openTreeDirection q a = openTreeDirection q v := by
  rw [segment_eq_union_of_mem h4 hq] at ha
  rcases ha with ha | ha
  · rw [segment_comm] at ha
    exact Or.inl (openTreeDirection_eq_of_mem_segment h4 ha haq).symm
  · exact Or.inr (openTreeDirection_eq_of_mem_segment h4 ha haq).symm

/-- A single segment has no branch points, including at the endpoints. -/
theorem not_branchingAt_segment (h4 : RealTree.FourPoint X) (a b p : X) :
    ¬ BranchingAt (segment a b) p := by
  rintro ⟨hp, x, hx, y, hy, z, hz, hxp, hyp, hzp, hxy, hyz, hxz⟩
  exact no_three_directions (dir_eq_or_of_segment h4 hp hx hxp)
    (dir_eq_or_of_segment h4 hp hy hyp) (dir_eq_or_of_segment h4 hp hz hzp) hxy hyz hxz

private theorem gate_mem_subpath {p u a v : X} (hp : p ∈ segment u v)
    (ha : a ∈ segment p v) : p ∈ segment u a := by
  rw [mem_segment_iff] at hp ha ⊢
  linarith [dist_triangle u p a, dist_triangle u a v]

/-- Attaching a segment at a gate can create a branch point only at the gate itself. -/
theorem branchingAt_union_segment (h4 : RealTree.FourPoint X) {S : Set X} {p v q : X}
    (hp : p ∈ S) (hgate : ∀ a ∈ S, p ∈ segment v a)
    (hb : BranchingAt (S ∪ segment p v) q) : q = p ∨ BranchingAt S q := by
  obtain ⟨hq, x, hx, y, hy, z, hz, hxp, hyp, hzp, hxy, hyz, hxz⟩ := hb
  by_cases hqp : q = p
  · exact Or.inl hqp
  by_cases hqS : q ∈ S
  · right
    have reduce (u : X) (hu : u ∈ S ∪ segment p v) (huq : u ≠ q) :
        ∃ a ∈ S, a ≠ q ∧ openTreeDirection q u = openTreeDirection q a := by
      rcases hu with hu | hu
      · exact ⟨u, hu, huq, rfl⟩
      · have hpqu : p ∈ segment q u := gate_mem_subpath (segment_comm v q ▸ hgate q hqS) hu
        exact ⟨p, hp, Ne.symm hqp, openTreeDirection_eq_of_mem_segment h4 hpqu (Ne.symm hqp)⟩
    obtain ⟨x', hx', hxp', hxd⟩ := reduce x hx hxp
    obtain ⟨y', hy', hyp', hyd⟩ := reduce y hy hyp
    obtain ⟨z', hz', hzp', hzd⟩ := reduce z hz hzp
    rw [hxd, hyd] at hxy
    rw [hyd, hzd] at hyz
    rw [hxd, hzd] at hxz
    exact ⟨hqS, x', hx', y', hy', z', hz', hxp', hyp', hzp', hxy, hyz, hxz⟩
  · have hqv : q ∈ segment p v := hq.resolve_left hqS
    have reduce (u : X) (hu : u ∈ S ∪ segment p v) (huq : u ≠ q) :
        openTreeDirection q u = openTreeDirection q p ∨
          openTreeDirection q u = openTreeDirection q v := by
      rcases hu with hu | hu
      · have hqu : p ∈ segment q u := mem_segment_trans_right (segment_comm p v ▸ hqv) (hgate u hu)
        exact Or.inl (openTreeDirection_eq_of_mem_segment h4 hqu (Ne.symm hqp))
      · exact dir_eq_or_of_segment h4 hqv hu huq
    exact (no_three_directions (reduce x hx hxp) (reduce y hy hyp) (reduce z hz hzp)
      hxy hyz hxz).elim

variable [CompactSpace X]

omit [CompactSpace X] in
private theorem span_fin_one_eq_singleton (x : Fin 1 → X) : span x = {x 0} := by
  ext q
  constructor
  · intro hq
    change q ∈ RealTree.span x at hq
    simp only [RealTree.span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    rw [Fin.eq_zero i, Fin.eq_zero j, mem_segment_iff, dist_self] at hq
    exact mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm
      (by linarith [dist_nonneg (x := x 0) (y := q)]) dist_nonneg))
  · intro hq
    rw [mem_singleton_iff.mp hq]
    exact RealTree.sample_mem_span x 0

private theorem span_fin_two_eq_segment (h : TreeMetric X) (x : Fin 2 → X) :
    span x = segment (x 0) (x 1) := by
  let g := fun a b ↦ ((treeMetric_iff X).mp h a b).1
  let p := RealTree.spanProjection h.1 g (Fin.init x) (x (Fin.last 1))
  have hs : span x = span (Fin.init x) ∪ segment p (x (Fin.last 1)) :=
    (span_eq_union_last_segment (n := 0) h x).1
  have hp : p ∈ span (Fin.init x) := RealTree.spanProjection_mem h.1 g _ _
  rw [span_fin_one_eq_singleton] at hp hs
  rw [mem_singleton_iff.mp hp] at hs
  rw [hs, union_eq_right.mpr (singleton_subset_iff.mpr (RealTree.left_mem_segment _ _))]
  rfl

/-- A span of `n + 1` samples has at most `n - 1` branch points. -/
theorem span_branchingAt_finset (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    ∃ B : Finset X, B.card ≤ n - 1 ∧ ∀ p, BranchingAt (span x) p → p ∈ B := by
  classical
  induction n with
  | zero =>
    rw [span_fin_one_eq_singleton]
    refine ⟨∅, by simp, fun p hp ↦ ?_⟩
    obtain ⟨hp, a, ha, b, _, c, _, hap, _, _⟩ := hp
    exact (hap ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hp).symm)).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [span_fin_two_eq_segment h x]
      exact ⟨∅, by simp, fun p hp ↦ (not_branchingAt_segment h.1 _ _ _ hp).elim⟩
    · let g := fun a b ↦ ((treeMetric_iff X).mp h a b).1
      let v := x (Fin.last (n + 1))
      let p := RealTree.spanProjection h.1 g (Fin.init x) v
      have hp : p ∈ span (Fin.init x) := RealTree.spanProjection_mem h.1 g _ _
      have hgate (a : X) (ha : a ∈ span (Fin.init x)) : p ∈ segment v a :=
        mem_segment_iff.mpr (RealTree.dist_eq_dist_spanProjection_add_dist h.1 g _ _ ha).symm
      have hs : span x = span (Fin.init x) ∪ segment p v := (span_eq_union_last_segment h x).1
      obtain ⟨B, hc, hB⟩ := ih (Fin.init x)
      refine ⟨insert p B, ?_, ?_⟩
      · have hcard := Finset.card_insert_le (a := p) (s := B)
        omega
      · intro q hq
        rw [hs] at hq
        rcases branchingAt_union_segment h.1 hp hgate hq with hq | hq
        · exact Finset.mem_insert.mpr (Or.inl hq)
        · exact Finset.mem_insert_of_mem (hB q hq)

omit [CompactSpace X] in
private theorem mem_leaves_of_max_distance {S : Set X} (h4 : RealTree.FourPoint X)
    {o p : X} (hp : p ∈ S) (hmax : ∀ z ∈ S, p ∈ segment o z → dist o z ≤ dist o p) :
    p ∈ leaves S := by
  refine ⟨hp, fun a ha b hb hab ↦ ?_⟩
  rcases one_endpoint_beyond h4 hab o with h | h
  · left
    have hpp : p ∈ segment o a := segment_comm a o ▸ h
    have hdist := mem_segment_iff.mp hpp
    exact dist_eq_zero.mp (le_antisymm (by linarith [hmax a ha hpp]) dist_nonneg)
  · right
    have hpp : p ∈ segment o b := segment_comm b o ▸ h
    have hdist := mem_segment_iff.mp hpp
    exact dist_eq_zero.mp (le_antisymm (by linarith [hmax b hb hpp]) dist_nonneg)

omit [CompactSpace X] in
/-- Every point of a compact subtree lies on a segment between two leaves of the subtree. -/
theorem exists_leaves_segment (h4 : RealTree.FourPoint X) {S : Set X} (hS : IsCompact S)
    {p : X} (hp : p ∈ S) : ∃ x ∈ leaves S, ∃ y ∈ leaves S, p ∈ segment x y := by
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨p, hp⟩
    ((continuous_const (y := p)).dist continuous_id).continuousOn
  have hxLeaf := mem_leaves_of_max_distance (o := p) h4 hx (fun z hz _ ↦ hmax hz)
  have hD : IsCompact (descendants S x p) :=
    hS.of_isClosed_subset (isClosed_descendants hS.isClosed x p) descendants_subset
  have hpD : p ∈ descendants S x p := ⟨hp, RealTree.right_mem_segment x p⟩
  obtain ⟨y, ⟨hy, hpy⟩, hmax'⟩ := hD.exists_isMaxOn ⟨p, hpD⟩
    ((continuous_const (y := x)).dist continuous_id).continuousOn
  have hyLeaf := mem_leaves_of_max_distance h4 hy
    (fun z hz hyz ↦ hmax' ⟨hz, mem_segment_trans_left hpy hyz⟩)
  exact ⟨x, hxLeaf, y, hyLeaf, hpy⟩

omit [CompactSpace X] in
private theorem leaves_subset_range_of_span {n : ℕ} (x : Fin n → X) :
    leaves (span x) ⊆ range x := by
  rintro p ⟨hp, hpLeaf⟩
  change p ∈ RealTree.span x at hp
  simp only [RealTree.span, mem_iUnion] at hp
  obtain ⟨i, j, hp⟩ := hp
  rcases hpLeaf _ (RealTree.sample_mem_span x i) _ (RealTree.sample_mem_span x j) hp with h | h
  · exact ⟨i, h.symm⟩
  · exact ⟨j, h.symm⟩

omit [CompactSpace X] in
/-- A compact convex subtree spanned by finitely many samples is spanned by its
finite leaf set. -/
theorem exists_exact_leaf_sample (h4 : RealTree.FourPoint X) {S : Set X}
    (hS : IsCompact S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {n : ℕ} (x : Fin n → X) (hs : S = span x) :
    ∃ L : Finset X, (↑L : Set X) = leaves S ∧ ∃ y : Fin L.card → X, S = span y := by
  classical
  let L : Finset X := (Finset.univ.image x).filter (· ∈ leaves S)
  have hL : (↑L : Set X) = leaves S := by
    ext p
    simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hp ↦ ⟨by
      rw [hs] at hp
      exact leaves_subset_range_of_span x hp, hp⟩⟩
  let y (i : Fin L.card) := (L.equivFin.symm i).val
  have hyS (i : Fin L.card) : y i ∈ S := by
    have hy : y i ∈ (↑L : Set X) := (L.equivFin.symm i).property
    rw [hL] at hy
    exact hy.1
  have hmon : S ⊆ span y := by
    intro p hp
    obtain ⟨a, ha, b, hb, hpab⟩ := exists_leaves_segment h4 hS hp
    rw [← hL] at ha hb
    let i := L.equivFin ⟨a, ha⟩
    let j := L.equivFin ⟨b, hb⟩
    have hi : y i = a := by simp [y, i]
    have hj : y j = b := by simp [y, j]
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    change dist (y i) p + dist p (y j) = dist (y i) (y j)
    simpa only [hi, hj] using mem_segment_iff.mp hpab
  refine ⟨L, hL, y, Subset.antisymm hmon ?_⟩
  intro p hp
  change p ∈ RealTree.span y at hp
  simp only [RealTree.span, mem_iUnion] at hp
  obtain ⟨i, j, hpij⟩ := hp
  exact hconv _ (hyS i) _ (hyS j) hpij

/-- A convex compact subtree of a finite span has at most the number of its leaves
minus two positive-height heavy vertices. An overestimate of the leaf set also suffices. -/
theorem exists_heavy_vertices_finset (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {n : ℕ} (x : Fin n → X) (hsub : S ⊆ span x)
    (L : Finset X) (hL : leaves S ⊆ ↑L) {b : ℝ} (hb : 0 < b) :
    ∃ H : Finset X, H.card ≤ L.card - 2 ∧ ∀ p, p ∈ H ↔ HeavyAt S b p := by
  classical
  obtain ⟨t, ht⟩ := exists_span_eq_of_compact_convex_subset_span h hS hne hconv x hsub
  obtain ⟨leavesFin, hleaves, y, hy⟩ := exists_exact_leaf_sample h.1 hS hconv t ht
  have hcard : leavesFin.card ≤ L.card := Finset.card_le_card (by
    intro p hp
    change p ∈ (↑leavesFin : Set X) at hp
    rw [hleaves] at hp
    exact hL hp)
  have hbranch : ∀ N : ℕ, N ≤ L.card → ∀ t : Fin N → X, S = span t →
      ∃ B : Finset X, B.card ≤ L.card - 2 ∧ ∀ p, BranchingAt S p → p ∈ B := by
    rintro (N | N) hN t ht
    · obtain ⟨q, hq⟩ := hne
      rw [ht, show span t = RealTree.span t from rfl, RealTree.span_fin_zero] at hq
      exact hq.elim
    · obtain ⟨B, hc, hB⟩ := span_branchingAt_finset h t
      refine ⟨B, by omega, fun p hp ↦ ?_⟩
      rw [ht] at hp
      exact hB p hp
  obtain ⟨B, hBc, hB⟩ := hbranch leavesFin.card hcard y hy
  refine ⟨B.filter (HeavyAt S b), (Finset.card_filter_le _ _).trans hBc, fun p ↦ ?_⟩
  exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2, fun hp ↦
    Finset.mem_filter.mpr ⟨hB p (hp.branchingAt hb), hp⟩⟩

end Burning
