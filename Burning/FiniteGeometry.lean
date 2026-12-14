module

public import Burning.TreeBridge

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Points of a real-tree segment are ordered by distance from one endpoint. -/
theorem mem_segment_of_dist_le {a b p q : X} (h4 : RealTree.FourPoint X)
    (hp : p ∈ segment a b) (hq : q ∈ segment a b) (hle : dist a p ≤ dist a q) :
    q ∈ segment p b := by
  rw [mem_segment_iff] at hp hq ⊢
  have h := h4 a b p q
  rw [dist_comm b p, dist_comm b q] at h
  have hmax : dist a p + dist q b ≤ dist a q + dist p b := by linarith
  rw [max_eq_right hmax] at h
  linarith [dist_triangle p q b]

/-- A point on a segment splits the segment into its two closed subsegments. -/
theorem segment_eq_union_of_mem {a b p : X} (h4 : RealTree.FourPoint X)
    (hp : p ∈ segment a b) : segment a b = segment a p ∪ segment p b := by
  apply Subset.antisymm
  · intro q hq
    by_cases h : dist a p ≤ dist a q
    · exact Or.inr (mem_segment_of_dist_le h4 hp hq h)
    · have hp' : p ∈ segment b a := by rwa [segment_comm]
      have hq' : q ∈ segment b a := by rwa [segment_comm]
      have hr : dist b p ≤ dist b q := by
        rw [mem_segment_iff] at hp hq
        rw [dist_comm b p, dist_comm b q]
        linarith
      exact Or.inl (by rw [segment_comm]; exact mem_segment_of_dist_le h4 hp' hq' hr)
  · intro q hq
    rw [mem_segment_iff] at hp ⊢
    rcases hq with hq | hq
    · rw [mem_segment_iff] at hq
      linarith [dist_triangle q p b, dist_triangle a q b]
    · rw [mem_segment_iff] at hq
      linarith [dist_triangle a p q, dist_triangle a q b]

variable [CompactSpace X]

/-- Projection onto a nonempty compact segment-closed set separates an exterior point from each
point of the set. In particular it is the unique nearest point. -/
theorem exists_unique_gate (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (z : X) :
    ∃! p, p ∈ S ∧ ∀ q ∈ S, dist z q = dist z p + dist p q := by
  obtain ⟨p, hp, hpmin⟩ := hS.exists_infDist_eq_dist hne z
  have hmin : ∀ q ∈ S, dist z p ≤ dist z q := by
    intro q hq
    rw [← hpmin]
    exact infDist_le_dist_of_mem hq
  have hgate (q : X) (hq : q ∈ S) : dist z q = dist z p + dist p q := by
    obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h p q).1
    let t := gromovProduct p z q
    have ht : t ∈ Icc 0 (dist p q) :=
      ⟨gromovProduct_nonneg p z q, gromovProduct_le_dist_right p z q⟩
    have hγmem : γ t ∈ segment p q := by
      rw [RealTree.segment_eq_image h.1 hγ]
      exact ⟨t, ht, rfl⟩
    have hfour := h.1 z (γ t) p q
    rw [dist_comm (γ t) p, hγ.dist_left ht, hγ.dist_right ht] at hfour
    have hnear := hmin (γ t) (hconv p hp q hq hγmem)
    have ht' : t = (dist z p + dist p q - dist z q) / 2 := by
      simp only [t, gromovProduct_eq, dist_comm p z]
    rcases le_max_iff.mp hfour with hfour | hfour <;>
      linarith [dist_triangle z p q]
  refine ⟨p, ⟨hp, hgate⟩, ?_⟩
  rintro q ⟨hq, hqgate⟩
  exact dist_eq_zero.mp (by linarith [hgate q hq, hqgate p hp, dist_comm p q])

/-- Nearest-point projection onto a nonempty compact subtree. -/
noncomputable def treeProjection (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (z : X) : X :=
  (exists_unique_gate h hS hne hconv z).exists.choose

theorem treeProjection_mem (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (z : X) :
    treeProjection h hS hne hconv z ∈ S :=
  (exists_unique_gate h hS hne hconv z).exists.choose_spec.1

theorem dist_eq_dist_treeProjection_add_dist (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {z q : X} (hq : q ∈ S) :
    dist z q = dist z (treeProjection h hS hne hconv z) +
      dist (treeProjection h hS hne hconv z) q :=
  (exists_unique_gate h hS hne hconv z).exists.choose_spec.2 q hq

/-- Projection onto a nonempty compact subtree is nonexpanding. -/
theorem lipschitz_treeProjection (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) :
    LipschitzWith 1 (treeProjection h hS hne hconv) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let p := treeProjection h hS hne hconv x
  let q := treeProjection h hS hne hconv y
  have hp : p ∈ S := treeProjection_mem h hS hne hconv x
  have hq : q ∈ S := treeProjection_mem h hS hne hconv y
  have hx : dist x q = dist x p + dist p q :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hq
  have hy : dist y p = dist y q + dist q p :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hp
  change dist p q ≤ (↑(1 : NNReal) : ℝ) * dist x y
  rw [NNReal.coe_one, one_mul]
  linarith [dist_triangle x y q, dist_triangle y x p, dist_comm y x, dist_comm q p]

/-- Every nonempty set in a compact real tree is covered by a closed ball of radius half
its diameter bound. -/
theorem exists_closedBall_of_pairwise_dist_le (h : TreeMetric X) {S : Set X}
    (hne : S.Nonempty) {w : ℝ} (hw : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ w) :
    ∃ c : X, S ⊆ closedBall c (w / 2) := by
  have nonemptyClosure := hne.closure
  have compactClosure : IsCompact (closure S) := isClosed_closure.isCompact
  have hw' {x y : X} (hx : x ∈ closure S) (hy : y ∈ closure S) : dist x y ≤ w := by
    have hpair : (x,y) ∈ closure (S ×ˢ S) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have hclosed : IsClosed {p : X × X | dist p.1 p.2 ≤ w} :=
      isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    exact (closure_minimal (fun p hp ↦ hw p.1 hp.1 p.2 hp.2) hclosed) hpair
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := (compactClosure.prod compactClosure).exists_isMaxOn
    (nonemptyClosure.prod nonemptyClosure)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨m, ham, hmb⟩ := h.2 a b
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx' : x ∈ closure S := subset_closure hx
  have hmax' (p : X × X) (hp : p ∈ closure S ×ˢ closure S) :
      dist p.1 p.2 ≤ dist a b := hmax hp
  have hax : dist a x ≤ dist a b := hmax' (a, x) ⟨hab.1, hx'⟩
  have hbx : dist b x ≤ dist a b := hmax' (b, x) ⟨hab.2, hx'⟩
  have hfour := h.1 a b x m
  rw [dist_comm b m, ham, hmb] at hfour
  have habw : dist a b ≤ w := hw' hab.1 hab.2
  rw [mem_closedBall]
  rcases le_max_iff.mp hfour with hfour | hfour <;> linarith

omit [CompactSpace X] in
/-- In a real tree, closed balls contain the segment between any two of their points. -/
theorem segment_subset_closedBall (h4 : RealTree.FourPoint X) {a b c : X} {r : ℝ}
    (ha : a ∈ closedBall c r) (hb : b ∈ closedBall c r) :
    segment a b ⊆ closedBall c r := by
  intro q hq
  rw [mem_closedBall] at ha hb ⊢
  rw [mem_segment_iff] at hq
  have h := h4 a b q c
  rw [dist_comm b q] at h
  rcases le_max_iff.mp h with h | h <;> linarith [dist_nonneg (x := a) (y := q),
    dist_nonneg (x := q) (y := b)]

/-- Attaching one sample adds exactly its segment to the projection on the preceding span.
This includes repeated samples, for which the new segment is a singleton. -/
theorem span_eq_union_last_segment (h : TreeMetric X) {n : ℕ} (x : Fin (n + 2) → X) :
    let z := x (Fin.last (n + 1))
    let S := span (Fin.init x)
    let p := RealTree.spanProjection h.1 (fun a b ↦ ((treeMetric_iff X).mp h a b).1)
      (Fin.init x) z
    span x = S ∪ segment p z ∧ S ∩ segment p z = {p} := by
  let g := fun a b ↦ ((treeMetric_iff X).mp h a b).1
  dsimp only
  let z := x (Fin.last (n + 1))
  let S := span (Fin.init x)
  let p := RealTree.spanProjection h.1 g (Fin.init x) z
  change span x = S ∪ segment p z ∧ S ∩ segment p z = {p}
  have hp : p ∈ S := RealTree.spanProjection_mem h.1 g _ _
  have hs : S ⊆ span x := by
    intro q hq
    apply RealTree.span_prefix_subset_span x (Fin.last n)
    exact hq
  have hz : z ∈ span x := RealTree.sample_mem_span x _
  have hnew {q : X} (hq : q ∈ S) : segment q z ⊆ S ∪ segment p z := by
    have hgate := RealTree.dist_eq_dist_spanProjection_add_dist h.1 g (Fin.init x) z hq
    have hpq : p ∈ segment q z := by
      rw [mem_segment_iff, dist_comm q p, dist_comm p z, dist_comm q z]
      linarith
    rw [segment_eq_union_of_mem h.1 hpq]
    exact union_subset
      (fun r hr ↦ Or.inl (RealTree.segment_subset_span h.1 g (Fin.init x) hq hp hr))
      subset_union_right
  constructor
  · apply Subset.antisymm
    · intro q hq
      change q ∈ RealTree.span x at hq
      simp only [RealTree.span, mem_iUnion] at hq
      obtain ⟨i, j, hq⟩ := hq
      rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;>
        rcases j.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
      · exact Or.inl (mem_iUnion_of_mem i (mem_iUnion_of_mem j hq))
      · exact hnew (RealTree.sample_mem_span (Fin.init x) i) hq
      · exact hnew (RealTree.sample_mem_span (Fin.init x) j)
          (segment_comm z (x j.castSucc) ▸ hq)
      · have hqz : q = z := by
          change q ∈ segment z z at hq
          rw [mem_segment_iff, dist_self] at hq
          exact dist_eq_zero.mp (le_antisymm
            (by linarith [dist_nonneg (x := z) (y := q)]) dist_nonneg)
        rw [hqz]
        exact Or.inr (RealTree.right_mem_segment p z)
    · exact union_subset hs (RealTree.segment_subset_span h.1 g x (hs hp) hz)
  · ext q
    constructor
    · rintro ⟨hq, hseg⟩
      have hnear := RealTree.dist_spanProjection_le h.1 g (Fin.init x) z hq
      rw [mem_singleton_iff]
      rw [mem_segment_iff] at hseg
      apply dist_eq_zero.mp
      linarith [dist_nonneg (x := q) (y := p), dist_comm q p, dist_comm z p, dist_comm z q]
    · intro hq
      rw [mem_singleton_iff.mp hq]
      exact ⟨hp, RealTree.left_mem_segment p z⟩

/-- A finite family of pairwise intersecting nonempty compact subtrees has a common point. -/
theorem finite_subtree_helly (h : TreeMetric X) [Nonempty X] {ι : Type*} [Finite ι]
    (S : ι → Set X) (hS : ∀ i, IsCompact (S i)) (hne : ∀ i, (S i).Nonempty)
    (hconv : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, segment a b ⊆ S i)
    (hinter : ∀ i j, (S i ∩ S j).Nonempty) : ∃ q, ∀ i, q ∈ S i := by
  classical
  let o : X := Classical.choice inferInstance
  by_cases hι : Nonempty ι
  swap
  · exact ⟨o, fun i ↦ False.elim (hι ⟨i⟩)⟩
  let : Fintype ι := Fintype.ofFinite ι
  let p (i : ι) := treeProjection h (hS i) (hne i) (hconv i) o
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i ↦ dist o (p i)) Finset.univ_nonempty
  have hp (i : ι) : p i ∈ S i := treeProjection_mem h (hS i) (hne i) (hconv i) o
  refine ⟨p j, fun i ↦ ?_⟩
  obtain ⟨z, hzi, hzj⟩ := hinter i j
  have hpi : p i ∈ segment o z :=
    mem_segment_iff.mpr (dist_eq_dist_treeProjection_add_dist h (hS i) (hne i) (hconv i) hzi).symm
  have hpj : p j ∈ segment o z :=
    mem_segment_iff.mpr (dist_eq_dist_treeProjection_add_dist h (hS j) (hne j) (hconv j) hzj).symm
  exact hconv i (p i) (hp i) z hzi
    (mem_segment_of_dist_le h.1 hpi hpj (hj i (Finset.mem_univ _)))

/-- Closed balls in a compact real tree have a common point if the sums of radii dominate
all pairwise distances between their centres. -/
theorem finite_closedBall_helly (h : TreeMetric X) [Nonempty X] {ι : Type*} [Finite ι]
    (c : ι → X) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpair : ∀ i j, dist (c i) (c j) ≤ r i + r j) :
    ∃ q, ∀ i, q ∈ closedBall (c i) (r i) := by
  refine finite_subtree_helly h (fun i ↦ closedBall (c i) (r i))
    (fun _ ↦ isClosed_closedBall.isCompact) (fun i ↦ ⟨c i, mem_closedBall_self (hr i)⟩)
    (fun i _ ha _ hb ↦ segment_subset_closedBall h.1 ha hb) ?_
  intro i j
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h (c i) (c j)).1
  let t := min (r i) (dist (c i) (c j))
  have ht : t ∈ Icc 0 (dist (c i) (c j)) :=
    ⟨le_min (hr i) dist_nonneg, min_le_right _ _⟩
  refine ⟨γ t, ?_, ?_⟩
  · rw [mem_closedBall, dist_comm, hγ.dist_left ht]
    exact min_le_left _ _
  · rw [mem_closedBall, hγ.dist_right ht]
    dsimp [t]
    rcases le_total (r i) (dist (c i) (c j)) with hle | hle
    · rw [min_eq_left hle]
      linarith [hpair i j]
    · rw [min_eq_right hle, sub_self]
      exact hr j

section Subtree

omit [CompactSpace X]

/-- A set closed under metric intervals inherits the tree metric. -/
theorem treeMetric_subtype (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) : TreeMetric ↥S := by
  constructor
  · intro a b c d
    exact h.1 a.val b.val c.val d.val
  · intro a b
    obtain ⟨m, ham, hmb⟩ := h.2 a.val b.val
    have hm : m ∈ segment a.val b.val := mem_segment_iff.mpr (by linarith)
    exact ⟨⟨m, hconv a.val a.property b.val b.property hm⟩, ham, hmb⟩

/-- A compact segment-closed subset is a real tree with the inherited metric. -/
theorem isRealTree_subtype (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) : RealTree.IsRealTree ↥S := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  exact (treeMetric_iff _).mp (treeMetric_subtype h hconv)

/-- The finite span in the subtype agrees with the ambient finite span of the sample. -/
theorem image_span_subtype {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {n : ℕ} (x : Fin n → ↥S) :
    Subtype.val '' span x = span (fun i ↦ (x i).val) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [span, mem_iUnion] at hy ⊢
    obtain ⟨i, j, hy⟩ := hy
    exact ⟨i, j, hy⟩
  · intro hz
    simp only [span, mem_iUnion] at hz
    obtain ⟨i, j, hz⟩ := hz
    have hzS : z ∈ S := hconv _ (x i).property _ (x j).property hz
    refine ⟨⟨z, hzS⟩, ?_, rfl⟩
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem j hz)

/-- The span length of a sample in a subtree does not depend on the ambient carrier. -/
theorem spanLength_subtype {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {n : ℕ} (x : Fin (n + 1) → ↥S) :
    spanLength x = spanLength (fun i ↦ (x i).val) := by
  unfold spanLength
  apply Finset.sum_congr rfl
  intro i _
  rw [← Metric.infDist_image (isometry_subtype_coe : Isometry (Subtype.val : ↥S → X)),
    image_span_subtype hconv]
  rfl

/-- The length bound for a subtree is unchanged when it is regarded as a metric space. -/
theorem lengthLE_subtype_iff {S : Set X} (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L : ℝ} : LengthLE (univ : Set ↥S) L ↔ LengthLE S L := by
  constructor
  · intro h n x hx
    let y : Fin (n + 1) → ↥S := fun i ↦ ⟨x i, hx i⟩
    exact (spanLength_subtype hconv y).symm.trans_le (h n y fun _ ↦ mem_univ _)
  · intro h n x _
    exact (spanLength_subtype hconv x).trans_le (h n (fun i ↦ (x i).val) fun i ↦ (x i).property)

end Subtree

end Burning
