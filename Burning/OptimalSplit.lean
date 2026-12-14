module

public import Burning.Geometry.Directions
public import Burning.RigidityHub

@[expose] public section

namespace Burning.OptimalSplit

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal BigOperators

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The larger of the two skeletal lengths in a one-point split. -/
noncomputable def largerLength (P Q : Set X) : ℝ≥0∞ :=
  max (RealTree.lengthMeasure X P) (RealTree.lengthMeasure X Q)

/-- Minimality among all compact-convex two-part splits of the same tree. -/
def IsOptimal (S : Set X) (P Q : Set X) : Prop :=
  ∀ y R T, PointSplit S y R T → largerLength P Q ≤ largerLength R T

/-- A short inward slide of `P` at `x`, with all off-segment branches assigned to
its complement.  Finite edge representations provide such slides before the
first vertex; keeping the operation explicit also makes the optimality argument
independent of a particular edge encoding. -/
structure InwardSlide (P : Set X) (x a p : X) : Prop where
  mem_segment : p ∈ segment x a
  ne : p ≠ x
  segment_subset : segment x p ⊆ P
  cover : P = descendants P x p ∪ segment x p

/-- Three compact subtrees covering a tree and meeting pairwise only at `x`. -/
structure ThreeSplit (S : Set X) (x : X) (A B C : Set X) : Prop where
  cover : A ∪ B ∪ C = S
  inter_ab : A ∩ B = {x}
  inter_bc : B ∩ C = {x}
  inter_ca : C ∩ A = {x}
  left : CompactSubtree A
  middle : CompactSubtree B
  right : CompactSubtree C

variable {S P Q : Set X} {x : X}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem cut_mem_left (s : PointSplit S x P Q) : x ∈ P := by
  have h : x ∈ P ∩ Q := by rw [s.inter_eq]; exact mem_singleton x
  exact h.1

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem cut_mem_right (s : PointSplit S x P Q) : x ∈ Q := by
  have h : x ∈ P ∩ Q := by rw [s.inter_eq]; exact mem_singleton x
  exact h.2

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem left_subset (s : PointSplit S x P Q) : P ⊆ S := by
  rw [← s.union_eq]
  exact subset_union_left

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem right_subset (s : PointSplit S x P Q) : Q ⊆ S := by
  rw [← s.union_eq]
  exact subset_union_right

theorem length_add_of_pointSplit (h : TreeMetric X) (s : PointSplit S x P Q) :
    RealTree.lengthMeasure X P + RealTree.lengthMeasure X Q =
      RealTree.lengthMeasure X S := by
  have hm := measure_union_add_inter (μ := RealTree.lengthMeasure X) P
    s.right_subtree.compact.isClosed.measurableSet
  rw [s.union_eq, s.inter_eq, skeletal_length_singleton h x, add_zero] at hm
  exact hm.symm

omit [MeasurableSpace X] [BorelSpace X] in
private theorem compactSegment (h : TreeMetric X) (a b : X) : CompactSubtree (segment a b) :=
  ⟨compact_metricSegment h a b, fun _ hp _ hq ↦ segment_subset_of_endpoints_in_segment h hp hq⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem compactDescendants (h : TreeMetric X) {P : Set X}
    (hP : CompactSubtree P) {x p : X} (hp : p ∈ P) :
    CompactSubtree (descendants P x p) := by
  let D := descendants P x p \ {p}
  have hDsub : D ⊆ P := sdiff_subset.trans descendants_subset
  have hpD : p ∉ D := fun h ↦ h.2 (mem_singleton p)
  have hDsat : directionSaturated P p D := by
    intro y z hy hz hgyz
    refine ⟨⟨hz, ancestor_of_same_direction h.1 hy.1.2 hgyz⟩, ?_⟩
    intro hzp
    subst z
    simp at hgyz
  have hclosed : IsClosed (insert p D) :=
    isClosed_insert_of_directionSaturated hP.compact.isClosed hp hDsub hDsat
  have heq : insert p D = descendants P x p := by
    ext z
    constructor
    · intro hz
      rcases hz with hzp | hz
      · have h : z = p := hzp
        subst z
        exact ⟨hp, RealTree.right_mem_segment x p⟩
      · exact hz.1
    · intro hz
      by_cases hzp : z = p
      · exact Or.inl hzp
      · exact Or.inr ⟨hz, hzp⟩
  rw [← heq]
  exact ⟨hP.compact.of_isClosed_subset hclosed (insert_subset hp hDsub),
    segment_subset_insert_of_directionSaturated hP.convex hp hDsub hDsat⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem descendants_inter_segment {P : Set X} {x p : X} (hpP : p ∈ P) :
    descendants P x p ∩ segment x p = {p} := by
  ext z
  constructor
  · rintro ⟨hz, hzseg⟩
    have h₁ := mem_segment_iff.mp hz.2
    have h₂ := mem_segment_iff.mp hzseg
    have h₃ : dist p z = 0 := by linarith [dist_comm z p]
    exact (dist_eq_zero.mp h₃).symm
  · intro hz
    have hzp : z = p := hz
    subst z
    exact ⟨⟨hpP, RealTree.right_mem_segment x p⟩, RealTree.right_mem_segment x p⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The two lengths after an inward slide are the old lengths with the slid
segment moved from one side to the other. -/
theorem pointSplit_slide (h : TreeMetric X) (s : PointSplit S x P Q)
    {a p : X} (hp : p ∈ P) (sl : InwardSlide P x a p) :
    PointSplit S p (descendants P x p) (Q ∪ segment x p) := by
  let R := descendants P x p
  let T := Q ∪ segment x p
  have hR : CompactSubtree R := compactDescendants h s.left_subtree hp
  have hseg : CompactSubtree (segment x p) := compactSegment h x p
  have hT : CompactSubtree T := s.right_subtree.union_of_mem hseg h.1
    (cut_mem_right s) (RealTree.left_mem_segment x p)
  have hinterQS : Q ∩ segment x p = {x} := by
    apply Subset.antisymm
    · intro z hz
      have hzP : z ∈ P := sl.segment_subset hz.2
      have : z ∈ P ∩ Q := ⟨hzP, hz.1⟩
      rwa [s.inter_eq] at this
    · intro z hz
      have hzx : z = x := hz
      subst z
      exact ⟨cut_mem_right s, RealTree.left_mem_segment x p⟩
  have hinterRT : R ∩ T = {p} := by
    apply Subset.antisymm
    · rintro z ⟨hzR, hzQ | hzseg⟩
      · have hzP : z ∈ P := hzR.1
        have hzx : z = x := by
          have : z ∈ P ∩ Q := ⟨hzP, hzQ⟩
          simpa only [s.inter_eq, mem_singleton_iff] using this
        subst z
        have hzero : p ∈ segment x x := hzR.2
        rw [segment_self_eq_singleton] at hzero
        exact (sl.ne (mem_singleton_iff.mp hzero)).elim
      · have : z ∈ R ∩ segment x p := ⟨hzR, hzseg⟩
        rwa [descendants_inter_segment hp] at this
    · intro z hz
      have hzp : z = p := hz
      subst z
      exact ⟨⟨hp, RealTree.right_mem_segment x p⟩,
        Or.inr (RealTree.right_mem_segment x p)⟩
  refine ⟨?_, hinterRT, hR, hT⟩
  apply Subset.antisymm
  · rw [← s.union_eq]
    intro z hz
    rcases hz with hzR | (hzQ | hzseg)
    · exact Or.inl hzR.1
    · exact Or.inr hzQ
    · exact Or.inl (sl.segment_subset hzseg)
  · intro z hz
    rw [← s.union_eq] at hz
    rcases hz with hzP | hzQ
    · rw [sl.cover] at hzP
      exact hzP.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))
    · exact Or.inr (Or.inl hzQ)

private theorem length_slide_eq (h : TreeMetric X) (s : PointSplit S x P Q)
    {a p : X} (sl : InwardSlide P x a p) :
    RealTree.lengthMeasure X (descendants P x p) +
        ENNReal.ofReal (dist x p) = RealTree.lengthMeasure X P ∧
      RealTree.lengthMeasure X (Q ∪ segment x p) =
        RealTree.lengthMeasure X Q + ENNReal.ofReal (dist x p) := by
  let μ := RealTree.lengthMeasure X
  have hseg : μ (segment x p) = ENNReal.ofReal (dist x p) :=
    RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x p).1
  have hinterQS : Q ∩ segment x p = {x} := by
    apply Subset.antisymm
    · intro z hz
      have : z ∈ P ∩ Q := ⟨sl.segment_subset hz.2, hz.1⟩
      rwa [s.inter_eq] at this
    · intro z hz
      have hzx : z = x := hz
      subst z
      exact ⟨cut_mem_right s, RealTree.left_mem_segment x p⟩
  have hmQ := measure_union_add_inter (μ := μ) Q (RealTree.measurableSet_segment x p)
  rw [hinterQS, skeletal_length_singleton h x, add_zero, hseg] at hmQ
  have hmP := measure_union_add_inter (μ := μ) (descendants P x p)
    (RealTree.measurableSet_segment x p)
  rw [← sl.cover, descendants_inter_segment (sl.segment_subset (RealTree.right_mem_segment x p)), skeletal_length_singleton h p,
    add_zero, hseg] at hmP
  exact ⟨hmP.symm, hmQ⟩


/-- A short inward slide strictly improves an unequal split whose larger side
is optimal. -/
theorem not_optimal_of_inwardSlide (h : TreeMetric X) (s : PointSplit S x P Q)
    (hmin : IsOptimal S P Q) (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hlarge : RealTree.lengthMeasure X Q < RealTree.lengthMeasure X P)
    {a p : X} (hp : p ∈ P) (sl : InwardSlide P x a p)
    (hsmall : RealTree.lengthMeasure X Q + ENNReal.ofReal (dist x p) <
      RealTree.lengthMeasure X P) : False := by
  let R := descendants P x p
  let T := Q ∪ segment x p
  have hs := pointSplit_slide h s hp sl
  have hl := length_slide_eq h s sl
  have he : 0 < ENNReal.ofReal (dist x p) := ENNReal.ofReal_pos.mpr
    (dist_pos.mpr (Ne.symm sl.ne))
  have hfinR : RealTree.lengthMeasure X R ≠ ∞ :=
    ((measure_mono descendants_subset).trans_lt hfin.lt_top).ne
  have hR : RealTree.lengthMeasure X R < RealTree.lengthMeasure X P := by
    calc
      RealTree.lengthMeasure X R = RealTree.lengthMeasure X R + 0 := (add_zero _).symm
      _ < RealTree.lengthMeasure X R + ENNReal.ofReal (dist x p) :=
        (ENNReal.add_lt_add_iff_left hfinR).mpr he
      _ = RealTree.lengthMeasure X P := hl.1
  have hT : RealTree.lengthMeasure X T < RealTree.lengthMeasure X P := by
    rw [hl.2]
    exact hsmall
  have ho := hmin p R T hs
  have hle : RealTree.lengthMeasure X P ≤ largerLength R T := by
    simpa only [largerLength, max_eq_left hlarge.le] using ho
  exact (not_le_of_gt (max_lt hR hT)) hle

theorem exists_noncut_of_length_pos(h : TreeMetric X) (s : PointSplit S x P Q)
    (hpos : 0 < RealTree.lengthMeasure X P) : ∃ a ∈ P, a ≠ x := by
  by_contra! hn
  have hP : P = {x} := by
    apply Subset.antisymm
    · intro a ha
      exact mem_singleton_iff.mpr (hn a ha)
    · exact singleton_subset_iff.mpr (cut_mem_left s)
  rw [hP, skeletal_length_singleton h x] at hpos
  exact (lt_irrefl 0) hpos

/-- At an unequal optimum, the larger side has representatives of two distinct
directions, provided the finite-tree short-slide interface is available. -/
theorem exists_two_directions_of_optimal (h : TreeMetric X) (s : PointSplit S x P Q)
    (hmin : IsOptimal S P Q) (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hlarge : RealTree.lengthMeasure X Q < RealTree.lengthMeasure X P)
    (hslide : ∀ a ∈ P, a ≠ x →
      (∀ b ∈ P, b ≠ x → openTreeDirection x b = openTreeDirection x a) →
      ∃ p, InwardSlide P x a p ∧
        RealTree.lengthMeasure X Q + ENNReal.ofReal (dist x p) <
          RealTree.lengthMeasure X P) :
    ∃ a ∈ P, a ≠ x ∧ ∃ b ∈ P, b ≠ x ∧
      openTreeDirection x a ≠ openTreeDirection x b := by
  have hpos : 0 < RealTree.lengthMeasure X P := bot_le.trans_lt hlarge
  obtain ⟨a, haP, hax⟩ := exists_noncut_of_length_pos h s hpos
  by_contra! hone
  have hOne : ∀ b ∈ P, b ≠ x → openTreeDirection x b = openTreeDirection x a := by
    intro b hbP hbx
    exact (hone a haP hax b hbP hbx).symm
  obtain ⟨p, sl, hsmall⟩ := hslide a haP hax hOne
  have hp : p ∈ P := sl.segment_subset (RealTree.right_mem_segment x p)
  exact not_optimal_of_inwardSlide h s hmin hfin hlarge hp sl hsmall


omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem pointSplit_saturated {S A : Set X} {x : X} (hS : CompactSubtree S)
    (hx : x ∈ S) (hAS : A ⊆ S) (hxA : x ∉ A) (hs : directionSaturated S x A) :
    PointSplit S x (insert x A) (S \ A) := by
  have hin : insert x A ⊆ S := insert_subset hx hAS
  have hQ : insert x (S \ A) = S \ A := insert_eq_of_mem ⟨hx, hxA⟩
  have hQs : directionSaturated S x (S \ A) := by
    intro y z hy hz hgp
    exact ⟨hz, fun hzA ↦ hy.2 (hs hzA hy.1 (gromovProduct_comm x y z ▸ hgp))⟩
  have hPclosed := isClosed_insert_of_directionSaturated hS.compact.isClosed hx hAS hs
  have hQclosed := hQ ▸ isClosed_insert_of_directionSaturated hS.compact.isClosed hx
    sdiff_subset hQs
  refine ⟨?_, ?_, ⟨hS.compact.of_isClosed_subset hPclosed hin,
    segment_subset_insert_of_directionSaturated hS.convex hx hAS hs⟩,
    ⟨hS.compact.of_isClosed_subset hQclosed sdiff_subset,
      hQ ▸ segment_subset_insert_of_directionSaturated hS.convex hx sdiff_subset hQs⟩⟩
  · ext z
    constructor
    · rintro (hp | hq)
      · exact hin hp
      · exact hq.1
    · intro hz
      by_cases hza : z ∈ A
      · exact Or.inl (Or.inr hza)
      · exact Or.inr ⟨hz, hza⟩
  · ext z
    constructor
    · rintro ⟨he | ha, hq⟩
      · exact he
      · exact (hq.2 ha).elim
    · intro hz
      have he : z = x := hz
      subst z
      exact ⟨mem_insert x A, hx, hxA⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem pointSplit_direction (h4 : RealTree.FourPoint X) {P : Set X}
    (hP : CompactSubtree P) {x a : X} (hx : x ∈ P) :
    PointSplit P x (insert x (treeDirection P x a)) (P \ treeDirection P x a) := by
  apply pointSplit_saturated hP hx inter_subset_left
  · intro h
    exact h.2.ne' (gromovProduct_self_right x a)
  · intro y z hy hz hgp
    exact ⟨hz, same_direction_trans h4 hy.2 hgp⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem direction_threeSplit (s : PointSplit S x P Q) {a : X}
    (d : PointSplit P x (insert x (treeDirection P x a)) (P \ treeDirection P x a)) :
    ThreeSplit S x Q (insert x (treeDirection P x a)) (P \ treeDirection P x a) := by
  let U := insert x (treeDirection P x a)
  let V := P \ treeDirection P x a
  have hU : U ⊆ P := by
    rw [← d.union_eq]
    exact subset_union_left
  have hV : V ⊆ P := by
    rw [← d.union_eq]
    exact subset_union_right
  refine ⟨?_, ?_, d.inter_eq, ?_, s.right_subtree, d.left_subtree, d.right_subtree⟩
  · apply Subset.antisymm
    · intro z hz
      rcases hz with (hzQ | hzU) | hzV
      · exact right_subset s hzQ
      · exact left_subset s (hU hzU)
      · exact left_subset s (hV hzV)
    · intro z hz
      have hz' : z ∈ P ∪ Q := by rwa [s.union_eq]
      rcases hz' with hzP | hzQ
      · have hz'' : z ∈ U ∪ V := by rwa [d.union_eq]
        exact hz''.elim (fun hzU ↦ Or.inl (Or.inr hzU)) (fun hzV ↦ Or.inr hzV)
      · exact Or.inl (Or.inl hzQ)
  · apply Subset.antisymm
    · intro z hz
      have hz' : z ∈ P ∩ Q := ⟨hU hz.2, hz.1⟩
      rw [s.inter_eq] at hz'
      exact hz'
    · exact singleton_subset_iff.mpr ⟨cut_mem_right s, cut_mem_left d⟩
  · apply Subset.antisymm
    · intro z hz
      have hz' : z ∈ P ∩ Q := ⟨hV hz.1, hz.2⟩
      rw [s.inter_eq] at hz'
      exact hz'
    · exact singleton_subset_iff.mpr ⟨cut_mem_right d, cut_mem_right s⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ThreeSplit.flip {S : Set X} {x : X} {A B C : Set X}
    (t : ThreeSplit S x A B C) : ThreeSplit S x A C B := by
  refine ⟨?_, (by simpa only [inter_comm] using t.inter_ca),
    (by simpa only [inter_comm] using t.inter_bc),
    (by simpa only [inter_comm] using t.inter_ab), t.left, t.right, t.middle⟩
  simpa only [union_assoc, union_comm, union_left_comm] using t.cover

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ThreeSplit.pointSplit_ab {S : Set X} {x : X} {A B C : Set X}
    (t : ThreeSplit S x A B C) : PointSplit (A ∪ B) x A B :=
  ⟨rfl, t.inter_ab, t.left, t.middle⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ThreeSplit.pointSplit_bc {S : Set X} {x : X} {A B C : Set X}
    (t : ThreeSplit S x A B C) : PointSplit (B ∪ C) x B C :=
  ⟨rfl, t.inter_bc, t.middle, t.right⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ThreeSplit.pointSplit_ca {S : Set X} {x : X} {A B C : Set X}
    (t : ThreeSplit S x A B C) : PointSplit (C ∪ A) x C A :=
  ⟨rfl, t.inter_ca, t.right, t.left⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ThreeSplit.pointSplit_middle (h4 : RealTree.FourPoint X)
    {S : Set X} {x : X} {A B C : Set X} (t : ThreeSplit S x A B C) :
    PointSplit S x B (A ∪ C) := by
  have hAC : CompactSubtree (A ∪ C) := t.left.union_of_mem t.right h4
    (cut_mem_left t.pointSplit_ab) (cut_mem_left t.pointSplit_ca)
  refine ⟨?_, ?_, t.middle, hAC⟩
  · simpa only [union_assoc, union_comm, union_left_comm] using t.cover
  · apply Subset.antisymm
    · intro z hz
      rcases hz.2 with hzA | hzC
      · have he : z ∈ A ∩ B := ⟨hzA, hz.1⟩
        rwa [t.inter_ab] at he
      · have he : z ∈ B ∩ C := ⟨hz.1, hzC⟩
        rwa [t.inter_bc] at he
    · exact singleton_subset_iff.mpr ⟨cut_mem_left t.pointSplit_bc,
        Or.inr (cut_mem_left t.pointSplit_ca)⟩

private theorem length_pos_of_mem_ne (h : TreeMetric X) {T : Set X}
    (hT : CompactSubtree T) {x a : X} (hx : x ∈ T) (ha : a ∈ T) (hax : a ≠ x) :
    0 < RealTree.lengthMeasure X T := by
  have hsub : segment x a ⊆ T := hT.convex x hx a ha
  have hm := measure_mono (μ := RealTree.lengthMeasure X) hsub
  rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x a).1] at hm
  exact (ENNReal.ofReal_pos.mpr (dist_pos.mpr hax.symm)).trans_le hm

private theorem branch_length_le_of_optimal (h : TreeMetric X)
    (hmin : IsOptimal S P Q) (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hlarge : RealTree.lengthMeasure X Q < RealTree.lengthMeasure X P)
    {U V : Set X} (t : ThreeSplit S x Q U V) (hP : U ∪ V = P)
    (hpos : 0 < RealTree.lengthMeasure X V) : RealTree.lengthMeasure X U ≤
      RealTree.lengthMeasure X Q := by
  by_contra! hQU
  have hUV := length_add_of_pointSplit h t.pointSplit_bc
  rw [hP] at hUV
  have hfinU : RealTree.lengthMeasure X U ≠ ∞ := by
    have hu := measure_mono (μ := RealTree.lengthMeasure X)
      (show U ⊆ P by rw [← hP]; exact subset_union_left)
    exact (hu.trans_lt hfin.lt_top).ne
  have hfinV : RealTree.lengthMeasure X V ≠ ∞ := by
    have hv := measure_mono (μ := RealTree.lengthMeasure X)
      (show V ⊆ P by rw [← hP]; exact subset_union_right)
    exact (hv.trans_lt hfin.lt_top).ne
  have hU : RealTree.lengthMeasure X U < RealTree.lengthMeasure X P := by
    calc
      RealTree.lengthMeasure X U = RealTree.lengthMeasure X U + 0 := (add_zero _).symm
      _ < RealTree.lengthMeasure X U + RealTree.lengthMeasure X V :=
        (ENNReal.add_lt_add_iff_left hfinU).mpr hpos
      _ = RealTree.lengthMeasure X P := hUV
  have hright : RealTree.lengthMeasure X (Q ∪ V) < RealTree.lengthMeasure X P := by
    have hlen := length_add_of_pointSplit h t.pointSplit_ca
    rw [union_comm Q V, ← hlen]
    calc
      RealTree.lengthMeasure X V + RealTree.lengthMeasure X Q <
          RealTree.lengthMeasure X V + RealTree.lengthMeasure X U :=
        (ENNReal.add_lt_add_iff_left hfinV).mpr hQU
      _ = RealTree.lengthMeasure X U + RealTree.lengthMeasure X V := add_comm _ _
      _ = RealTree.lengthMeasure X P := hUV
  have hs := t.pointSplit_middle h.1
  have ho := hmin x U (Q ∪ V) hs
  have hle : RealTree.lengthMeasure X P ≤ largerLength U (Q ∪ V) := by
    simpa only [largerLength, max_eq_left hlarge.le] using ho
  exact (not_le_of_gt (max_lt hU hright)) hle

/-- The unequal optimal split yields three compact parts at the old junction.
The two new parts of the large side, as well as the old small side, all have
length at most the old small side. -/
theorem exists_threeSplit_of_optimal (h : TreeMetric X) (s : PointSplit S x P Q)
    (hmin : IsOptimal S P Q) (hfin : RealTree.lengthMeasure X P ≠ ∞)
    (hlarge : RealTree.lengthMeasure X Q < RealTree.lengthMeasure X P)
    (hslide : ∀ a ∈ P, a ≠ x →
      (∀ b ∈ P, b ≠ x → openTreeDirection x b = openTreeDirection x a) →
      ∃ p, InwardSlide P x a p ∧
        RealTree.lengthMeasure X Q + ENNReal.ofReal (dist x p) <
          RealTree.lengthMeasure X P) :
    ∃ U V : Set X, ThreeSplit S x Q U V ∧
      RealTree.lengthMeasure X U ≤ RealTree.lengthMeasure X Q ∧
      RealTree.lengthMeasure X V ≤ RealTree.lengthMeasure X Q := by
  obtain ⟨a, haP, hax, b, hbP, hbx, hab⟩ :=
    exists_two_directions_of_optimal h s hmin hfin hlarge hslide
  let U := insert x (treeDirection P x a)
  let V := P \ treeDirection P x a
  have d : PointSplit P x U V := pointSplit_direction h.1 s.left_subtree (cut_mem_left s)
  have t : ThreeSplit S x Q U V := direction_threeSplit s d
  have haU : a ∈ U := Or.inr ⟨haP, mem_own_treeDirection hax⟩
  have hbV : b ∈ V := by
    refine ⟨hbP, ?_⟩
    intro hbdir
    have he : openTreeDirection x a = openTreeDirection x b :=
      treeDirection_eq_of_mem h.1 hbdir.2
    exact hab he
  have hVpos := length_pos_of_mem_ne h d.right_subtree (cut_mem_right d) hbV hbx
  have hUpos := length_pos_of_mem_ne h d.left_subtree (cut_mem_left d) haU hax
  have hP : U ∪ V = P := d.union_eq
  exact ⟨U, V, t, branch_length_le_of_optimal h hmin hfin hlarge t hP hVpos,
    branch_length_le_of_optimal h hmin hfin hlarge t.flip (union_comm U V ▸ hP) hUpos⟩


omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Each pairwise union of a three-part split is again a compact subtree. -/
theorem pairwise_union_compact (h4 : RealTree.FourPoint X) {A B C : Set X}
    (t : ThreeSplit S x A B C) : CompactSubtree (A ∪ B) ∧ CompactSubtree (B ∪ C) ∧
      CompactSubtree (A ∪ C) := by
  have hA : x ∈ A := cut_mem_left t.pointSplit_ab
  have hB : x ∈ B := cut_mem_right t.pointSplit_ab
  have hC : x ∈ C := cut_mem_left t.pointSplit_ca
  exact ⟨t.left.union_of_mem t.middle h4 hA hB,
    t.middle.union_of_mem t.right h4 hB hC,
    t.left.union_of_mem t.right h4 hA hC⟩

/-- If the second and third parts have length at most the first, then all three
pairwise unions have length at least the union of the second and third parts. -/
theorem pairwise_union_length_lower (h : TreeMetric X) {P A B C : Set X}
    (t : ThreeSplit S x A B C) (hP : B ∪ C = P)
    (hB : RealTree.lengthMeasure X B ≤ RealTree.lengthMeasure X A)
    (hC : RealTree.lengthMeasure X C ≤ RealTree.lengthMeasure X A) :
    RealTree.lengthMeasure X P ≤ RealTree.lengthMeasure X (A ∪ B) ∧
      RealTree.lengthMeasure X P ≤ RealTree.lengthMeasure X (A ∪ C) ∧
      RealTree.lengthMeasure X P ≤ RealTree.lengthMeasure X (B ∪ C) := by
  have hBC := length_add_of_pointSplit h t.pointSplit_bc
  rw [hP] at hBC
  have hAB := length_add_of_pointSplit h t.pointSplit_ab
  have hCA := length_add_of_pointSplit h t.pointSplit_ca
  refine ⟨?_, ?_, ?_⟩
  · rw [← hAB, ← hBC]
    calc
      RealTree.lengthMeasure X B + RealTree.lengthMeasure X C ≤
          RealTree.lengthMeasure X B + RealTree.lengthMeasure X A :=
        add_le_add_right hC _
      _ = RealTree.lengthMeasure X A + RealTree.lengthMeasure X B := add_comm _ _
  · rw [union_comm A C, ← hCA, ← hBC]
    exact (add_le_add hB le_rfl).trans_eq (add_comm _ _)
  · rw [← length_add_of_pointSplit h t.pointSplit_bc, ← hBC]

/-- The three pairwise-union lengths add to twice the total length. -/
theorem sum_pairwise_union_length (h : TreeMetric X) {A B C : Set X}
    (t : ThreeSplit S x A B C) :
    RealTree.lengthMeasure X (A ∪ B) + RealTree.lengthMeasure X (B ∪ C) +
        RealTree.lengthMeasure X (A ∪ C) =
      2 * RealTree.lengthMeasure X S := by
  have hAB := length_add_of_pointSplit h t.pointSplit_ab
  have hBC := length_add_of_pointSplit h t.pointSplit_bc
  have hCA := length_add_of_pointSplit h t.pointSplit_ca
  have htotal : RealTree.lengthMeasure X A + RealTree.lengthMeasure X B +
      RealTree.lengthMeasure X C = RealTree.lengthMeasure X S := by
    have hm := measure_union_add_inter (μ := RealTree.lengthMeasure X) (A ∪ B)
      t.right.compact.isClosed.measurableSet
    rw [t.cover] at hm
    have hi : (A ∪ B) ∩ C = {x} := by
      apply Subset.antisymm
      · intro z hz
        rcases hz.1 with hzA | hzB
        · have he : z ∈ C ∩ A := ⟨hz.2, hzA⟩
          rwa [t.inter_ca] at he
        · have he : z ∈ B ∩ C := ⟨hzB, hz.2⟩
          rwa [t.inter_bc] at he
      · exact singleton_subset_iff.mpr ⟨Or.inr (cut_mem_left t.pointSplit_bc),
          cut_mem_right t.pointSplit_bc⟩
    rw [hi, skeletal_length_singleton h x, add_zero, ← hAB] at hm
    exact hm.symm
  rw [← hAB, ← hBC, union_comm A C, ← hCA]
  calc
    (RealTree.lengthMeasure X A + RealTree.lengthMeasure X B) +
          (RealTree.lengthMeasure X B + RealTree.lengthMeasure X C) +
          (RealTree.lengthMeasure X C + RealTree.lengthMeasure X A) =
        2 * (RealTree.lengthMeasure X A + RealTree.lengthMeasure X B +
          RealTree.lengthMeasure X C) := by ring
    _ = 2 * RealTree.lengthMeasure X S := by rw [htotal]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Every point belongs to at least two of the three pairwise unions. -/
theorem mem_two_pairwise_unions {A B C : Set X} (t : ThreeSplit S x A B C)
    {z : X} (hz : z ∈ S) :
    (z ∈ A ∪ B ∧ z ∈ A ∪ C) ∨ (z ∈ A ∪ B ∧ z ∈ B ∪ C) ∨
      (z ∈ A ∪ C ∧ z ∈ B ∪ C) := by
  have hz' : z ∈ A ∪ B ∪ C := by rwa [t.cover]
  rcases hz' with (hzA | hzB) | hzC
  · exact Or.inl ⟨Or.inl hzA, Or.inl hzA⟩
  · exact Or.inr (Or.inl ⟨Or.inr hzB, Or.inl hzB⟩)
  · exact Or.inr (Or.inr ⟨Or.inr hzC, Or.inr hzC⟩)

end Burning.OptimalSplit
