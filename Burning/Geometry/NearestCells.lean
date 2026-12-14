module

public import Burning.Geometry.Directions
public import Mathlib.Order.Interval.Set.Infinite

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Every finite set admits a separated subset that meets the chosen radius around each point. -/
theorem exists_separated_net_finset (H : Finset X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : Finset X, C ⊆ H ∧ (↑C : Set X).Pairwise (fun x y ↦ r < dist x y) ∧
      ∀ x ∈ H, ∃ y ∈ C, dist x y ≤ r := by
  classical
  let admissible := H.powerset.filter fun C : Finset X ↦
    (↑C : Set X).Pairwise (fun x y ↦ r < dist x y)
  have hn : admissible.Nonempty := ⟨∅, by simp [admissible]⟩
  obtain ⟨C, hC, hmax⟩ := admissible.exists_max_image Finset.card hn
  obtain ⟨hCH, hCs⟩ := Finset.mem_filter.mp hC
  have hsub := Finset.mem_powerset.mp hCH
  refine ⟨C, hsub, hCs, fun x hx ↦ ?_⟩
  by_contra! h
  have hxC : x ∉ C := fun hxC ↦ (not_lt_of_ge hr) (by simpa only [dist_self] using h x hxC)
  have hinsert : insert x C ∈ admissible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx, hsub⟩), ?_⟩
    rw [Finset.coe_insert]
    exact hCs.insert fun y hy _ ↦ ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
  have hmax' := hmax (insert x C) hinsert
  rw [Finset.card_insert_of_notMem hxC] at hmax'
  omega

/-- An open interval contains a cut radius avoiding every centre-to-vertex distance and
every half-distance between centres. -/
theorem exists_regular_cut_radius (C V : Finset X) {lo hi : ℝ} (hlo : lo < hi) :
    ∃ R ∈ Ioo lo hi, (∀ x ∈ C, ∀ y ∈ V, R ≠ dist x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, R ≠ dist x y / 2) := by
  classical
  let bad := ((C.product V).image fun p ↦ dist p.1 p.2) ∪
    ((C.product C).image fun p ↦ dist p.1 p.2 / 2)
  have hx : ∃ r ∈ Ioo lo hi, r ∉ bad := by
    by_contra! h
    exact (Set.Ioo_infinite hlo) (bad.finite_toSet.subset h)
  obtain ⟨R, hR, hnot⟩ := hx
  refine ⟨R, hR, fun x hx y hy he ↦ hnot ?_, fun x hx y hy he ↦ hnot ?_⟩
  · rw [he]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))
  · rw [he]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))

variable {ι : Type*} [LinearOrder ι]

/-- Points within the cutoff radius assigned to centre `i` by least-index nearest centre. -/
@[expose] def nearestCell (S : Set X) (c : ι → X) (R : ℝ) (i : ι) : Set X :=
  {x ∈ S | dist x (c i) ≤ R ∧
    ∀ j, dist x (c i) ≤ dist x (c j) ∧ (j < i → dist x (c i) < dist x (c j))}

theorem mem_nearestCell_along_segment {S : Set X} (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {c : ι → X} {R : ℝ} {i : ι} (hci : c i ∈ S) {x y : X}
    (hx : x ∈ nearestCell S c R i) (hy : y ∈ segment (c i) x) :
    y ∈ nearestCell S c R i := by
  obtain ⟨hxS, hxR, hnear⟩ := hx
  have hd := mem_segment_iff.mp hy
  refine ⟨hS _ hci _ hxS hy, ?_, fun j ↦ ⟨?_, fun hji ↦ ?_⟩⟩
  · linarith [dist_nonneg (x := y) (y := x), dist_comm y (c i), dist_comm x (c i)]
  · linarith [(hnear j).1, dist_triangle x y (c j), dist_comm x y,
      dist_comm y (c i), dist_comm x (c i)]
  · linarith [(hnear j).2 hji, dist_triangle x y (c j), dist_comm x y,
      dist_comm y (c i), dist_comm x (c i)]

theorem nearestCell_segment_closed (h4 : RealTree.FourPoint X) {S : Set X}
    (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {c : ι → X} {R : ℝ} {i : ι} (hci : c i ∈ S) {x y : X}
    (hx : x ∈ nearestCell S c R i) (hy : y ∈ nearestCell S c R i) :
    segment x y ⊆ nearestCell S c R i := by
  intro z hz
  rcases segment_subset_union_segments h4 x y (c i) hz with hz | hz
  · exact mem_nearestCell_along_segment hS hci hx (segment_comm x (c i) ▸ hz)
  · exact mem_nearestCell_along_segment hS hci hy hz

theorem iUnion_nearestCell [Fintype ι] (S : Set X) (c : ι → X) (R : ℝ) :
    (⋃ i, nearestCell S c R i) = S ∩ ⋃ i, closedBall (c i) R := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨hi.1, mem_iUnion.mpr ⟨i, hi.2.1⟩⟩
  · rintro ⟨hx, hcov⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hcov
    have nonemptyI : Nonempty ι := ⟨j⟩
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
      (fun i ↦ dist x (c i)) Finset.univ_nonempty
    let nearest := (Finset.univ : Finset ι).filter (fun i ↦ dist x (c i) = dist x (c m))
    have hn : nearest.Nonempty := ⟨m, by simp [nearest]⟩
    let i := nearest.min' hn
    have hi : i ∈ nearest := Finset.min'_mem _ _
    have hid := (Finset.mem_filter.mp hi).2
    refine mem_iUnion.mpr ⟨i, hx, ?_, fun j' ↦ ⟨?_, fun hji ↦ ?_⟩⟩
    · exact (hid.le.trans (hm j (Finset.mem_univ _))).trans hj
    · exact hid.le.trans (hm j' (Finset.mem_univ _))
    · have hnot : dist x (c j') ≠ dist x (c m) := by
        intro he
        have hn' : j' ∈ nearest := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        exact (not_le_of_gt hji) (Finset.min'_le _ _ hn')
      rw [hid]
      exact lt_of_le_of_ne (hm j' (Finset.mem_univ _)) hnot.symm

/-- If the centres are separated by more than twice `b`, a ball of radius `b` in the
core around a centre belongs to that centre's cell. -/
theorem ball_inter_subset_nearestCell {S : Set X} {c : ι → X} {b R : ℝ}
    (hb : b ≤ R) (hsep : ∀ i j, i ≠ j → 2 * b < dist (c i) (c j)) (i : ι) :
    S ∩ closedBall (c i) b ⊆ nearestCell S c R i := by
  rintro x ⟨hx, hxb⟩
  have hxb := mem_closedBall.mp hxb
  have hnear (j : ι) (hij : i ≠ j) : dist x (c i) < dist x (c j) := by
    linarith [hsep i j hij, dist_triangle (c i) x (c j), dist_comm (c i) x]
  refine ⟨hx, hxb.trans hb, fun j ↦ ⟨?_, fun hj ↦ hnear j (ne_of_gt hj)⟩⟩
  by_cases h : i = j
  · rw [h]
  · exact (hnear j h).le

/-- The closure of a cell lies within the same cutoff radius and obeys weak nearest-centre
inequalities. -/
theorem closure_nearestCell_subset {S : Set X} (hS : IsClosed S)
    {c : ι → X} {R : ℝ} {i : ι} :
    closure (nearestCell S c R i) ⊆
      (S ∩ closedBall (c i) R) ∩ {x | ∀ j, dist x (c i) ≤ dist x (c j)} := by
  apply closure_minimal
  · exact fun _ hx ↦ ⟨⟨hx.1, hx.2.1⟩, fun j ↦ (hx.2.2 j).1⟩
  · apply (hS.inter isClosed_closedBall).inter
    rw [show {x | ∀ j, dist x (c i) ≤ dist x (c j)} =
      ⋂ j, {x | dist x (c i) ≤ dist x (c j)} by ext x; simp]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_id.dist (continuous_const (y := c i)))
      (continuous_id.dist (continuous_const (y := c j)))

/-- An interior point between two points of the closure of a segment-closed set
already belongs to the underlying set. -/
theorem mem_of_interior_segment_closure (h4 : RealTree.FourPoint X)
    {S : Set X} (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a b p : X}
    (ha : a ∈ closure S) (hb : b ∈ closure S) (hp : p ∈ segment a b)
    (hpa : p ≠ a) (hpb : p ≠ b) : p ∈ S := by
  have ha' : a ∈ openTreeDirection p a := mem_own_treeDirection (Ne.symm hpa)
  have hb' : b ∈ openTreeDirection p b := mem_own_treeDirection (Ne.symm hpb)
  obtain ⟨u, hdu, hu⟩ := mem_closure_iff_nhds.mp ha _
    ((isOpen_treeDirection p a).mem_nhds ha')
  obtain ⟨v, hdv, hv⟩ := mem_closure_iff_nhds.mp hb _
    ((isOpen_treeDirection p b).mem_nhds hb')
  have hpab : gromovProduct p a b = 0 := by
    rw [gromovProduct_eq]
    linarith [mem_segment_iff.mp hp, dist_comm p a]
  have hpuv : gromovProduct p u v = 0 := by
    apply le_antisymm ?_ (gromovProduct_nonneg p u v)
    by_contra! hpuv
    have hpaub := mem_treeDirection_trans h4 hdu hpuv
    have hpbv := mem_treeDirection_symm hdv
    have h := mem_treeDirection_trans h4 hpaub hpbv
    change 0 < gromovProduct p a b at h
    rw [hpab] at h
    exact (lt_irrefl 0) h
  have hq : p ∈ segment u v := by
    rw [mem_segment_iff, dist_comm u p]
    rw [gromovProduct_eq] at hpuv
    linarith
  exact hS u hu v hv hq

/-- Closure preserves segment convexity in a real tree. -/
theorem segment_subset_closure_of_segment_closed (h4 : RealTree.FourPoint X)
    {S : Set X} (hS : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a b : X}
    (ha : a ∈ closure S) (hb : b ∈ closure S) : segment a b ⊆ closure S := by
  intro p hp
  by_cases hpa : p = a
  · rwa [hpa]
  by_cases hpb : p = b
  · rwa [hpb]
  exact subset_closure (mem_of_interior_segment_closure h4 hS ha hb hp hpa hpb)

/-- The closed nearest-centre cells are compact subtrees when the covered set is
compact and segment-closed. -/
theorem closure_nearestCell_compact_convex (h4 : RealTree.FourPoint X) {S : Set X}
    (hS : IsCompact S) (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {c : ι → X} {R : ℝ} {i : ι} (hci : c i ∈ S) :
    IsCompact (closure (nearestCell S c R i)) ∧
      ∀ a ∈ closure (nearestCell S c R i), ∀ b ∈ closure (nearestCell S c R i),
        segment a b ⊆ closure (nearestCell S c R i) := by
  refine ⟨hS.of_isClosed_subset isClosed_closure (closure_minimal (fun _ hx ↦ hx.1) hS.isClosed),
    fun _ ha _ hb ↦ segment_subset_closure_of_segment_closed h4
      (fun _ hu _ hv ↦ nearestCell_segment_closed h4 hSconv hci hu hv) ha hb⟩

variable [CompactSpace X]

/-- In a ball about an exterior point of radius strictly less than its distance to its
projection, every point has the same projection. -/
theorem treeProjection_eq_of_dist_lt (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {x y : X}
    (hxy : dist x y < dist x (treeProjection h hS hne hconv x)) :
    treeProjection h hS hne hconv y = treeProjection h hS hne hconv x := by
  let p := treeProjection h hS hne hconv x
  let q := treeProjection h hS hne hconv y
  by_contra hn
  change q ≠ p at hn
  have hp : p ∈ S := treeProjection_mem h hS hne hconv x
  have hq : q ∈ S := treeProjection_mem h hS hne hconv y
  have hxq : dist x q = dist x p + dist p q :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hq
  have hyp : dist y p = dist y q + dist q p :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hp
  have hpos : 0 < dist q p := dist_pos.mpr hn
  have h4 := h.1 x q y p
  rcases le_max_iff.mp h4 with hh | hh
  · linarith [dist_nonneg (x := y) (y := q), dist_comm q p]
  · linarith [dist_comm q y, dist_comm q p]

/-- Distinct closed nearest-centre cells can intersect only at their centres' midpoint. -/
theorem closure_nearestCell_inter_subset_midpoint (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (c : ι → X) (R : ℝ) {i j : ι} (hij : i ≠ j) :
    ∃ m ∈ segment (c i) (c j), dist (c i) m = dist (c i) (c j) / 2 ∧
      closure (nearestCell S c R i) ∩ closure (nearestCell S c R j) ⊆ {m} := by
  let A := segment (c i) (c j)
  have hA : IsCompact A := (RealTree.isClosed_segment _ _).isCompact
  have hAi : c i ∈ A := RealTree.left_mem_segment _ _
  have hAj : c j ∈ A := RealTree.right_mem_segment _ _
  have hne : A.Nonempty := ⟨c i, hAi⟩
  have hconv : ∀ a ∈ A, ∀ b ∈ A, segment a b ⊆ A :=
    fun _ ha _ hb ↦ segment_closed_under_segments h.1 ha hb
  let p (x : X) := treeProjection h hA hne hconv x
  obtain ⟨m, him, hmj⟩ := h.2 (c i) (c j)
  have hm : m ∈ A := mem_segment_iff.mpr (by linarith)
  refine ⟨m, hm, him, ?_⟩
  rintro x ⟨hxi, hxj⟩
  have hdist : dist x (c i) = dist x (c j) := le_antisymm
    ((closure_nearestCell_subset hS hxi).2 j) ((closure_nearestCell_subset hS hxj).2 i)
  have hpi (y : X) : dist y (c i) = dist y (p y) + dist (p y) (c i) :=
    dist_eq_dist_treeProjection_add_dist h hA hne hconv hAi
  have hpj (y : X) : dist y (c j) = dist y (p y) + dist (p y) (c j) :=
    dist_eq_dist_treeProjection_add_dist h hA hne hconv hAj
  have hhalf : dist (p x) (c i) = dist (p x) (c j) := by linarith [hpi x, hpj x]
  have hself : p x = x := by
    by_contra! hne'
    have hrad : 0 < dist x (p x) := dist_pos.mpr (Ne.symm hne')
    have hnbhd (k : ι) (hxk : x ∈ closure (nearestCell S c R k)) :
        ∃ y ∈ nearestCell S c R k, dist y (c i) = dist y (c j) := by
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxk _ hrad
      have hpe : p y = p x := treeProjection_eq_of_dist_lt h hA hne hconv hxy
      exact ⟨y, hy, by rw [hpi, hpj, hpe, hhalf]⟩
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨y, hy, he⟩ := hnbhd j hxj
      exact (lt_irrefl _) (he ▸ (hy.2.2 i).2 h)
    · obtain ⟨y, hy, he⟩ := hnbhd i hxi
      exact (lt_irrefl _) (he ▸ (hy.2.2 j).2 h)
  have hpA : p x ∈ A := treeProjection_mem h hA hne hconv x
  have hpx : x ∈ A := by rwa [hself] at hpA
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h (c i) (c j)).1
  have hxmid := RealTree.eq_of_dist_add_dist h.1 hγ (mem_segment_iff.mp hpx)
  have hmmid := RealTree.eq_of_dist_add_dist h.1 hγ (mem_segment_iff.mp hm)
  have hxi' : dist (c i) x = dist (c i) m := by
    linarith [hdist, mem_segment_iff.mp hpx, dist_comm (c i) x]
  exact mem_singleton_iff.mpr (hxmid.symm.trans (hxi' ▸ hmmid))

/-- At a regular cutoff radius a boundary point belongs to at most one closed cell. -/
theorem not_mem_other_closure_of_regular_boundary (h : TreeMetric X) {S : Set X}
    (hS : IsClosed S) (c : ι → X) {R : ℝ} {i j : ι} (hij : i ≠ j)
    (hreg : R ≠ dist (c i) (c j) / 2) {x : X}
    (hx : x ∈ closure (nearestCell S c R i)) (hxR : dist x (c i) = R) :
    x ∉ closure (nearestCell S c R j) := by
  intro hxj
  obtain ⟨m, _, hm, hsub⟩ := closure_nearestCell_inter_subset_midpoint h hS c R hij
  have hxm := mem_singleton_iff.mp (hsub ⟨hx, hxj⟩)
  rw [hxm, dist_comm m (c i)] at hxR
  exact hreg (hxR.symm.trans hm)

end Burning
