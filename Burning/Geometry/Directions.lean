module

public import Burning.Geometry.BallTraces
public import Mathlib.MeasureTheory.Measure.Continuity

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Points in the direction of `a` at `o`, characterized by sharing a positive-length
initial part of their segment from `o` with the segment from `o` to `a`. -/
@[expose] def openTreeDirection (o a : X) : Set X := {x | 0 < gromovProduct o a x}

theorem isOpen_treeDirection (o a : X) : IsOpen (openTreeDirection o a) :=
  isOpen_lt continuous_const (RealTree.continuous_gromovProduct o a)

theorem root_notMem_treeDirection (o a : X) : o ∉ openTreeDirection o a := by
  change ¬0 < gromovProduct o a o
  simp

theorem mem_own_treeDirection {o a : X} (ha : a ≠ o) : a ∈ openTreeDirection o a := by
  change 0 < gromovProduct o a a
  simpa [dist_comm a o] using dist_pos.mpr ha

theorem mem_treeDirection_symm {o a b : X} (h : b ∈ openTreeDirection o a) :
    a ∈ openTreeDirection o b := by
  change 0 < gromovProduct o b a
  change 0 < gromovProduct o a b at h
  simpa only [gromovProduct_comm o b a] using h

theorem mem_treeDirection_trans {o a b c : X} (h4 : RealTree.FourPoint X)
    (hb : b ∈ openTreeDirection o a) (hc : c ∈ openTreeDirection o b) : c ∈ openTreeDirection o a :=
  lt_of_lt_of_le (lt_min hb hc) (RealTree.gromovProduct_ge_min h4 o a c b)

theorem treeDirection_eq_of_mem {o a b : X} (h4 : RealTree.FourPoint X)
    (hb : b ∈ openTreeDirection o a) : openTreeDirection o a = openTreeDirection o b :=
  Subset.antisymm
    (fun _ hx ↦ mem_treeDirection_trans h4 (mem_treeDirection_symm hb) hx)
    (fun _ hx ↦ mem_treeDirection_trans h4 hb hx)

theorem treeDirection_disjoint_of_ne {o a b : X} (h4 : RealTree.FourPoint X)
    (h : openTreeDirection o a ≠ openTreeDirection o b) : Disjoint (openTreeDirection o a) (openTreeDirection o b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  exact h ((treeDirection_eq_of_mem h4 hxa).trans (treeDirection_eq_of_mem h4 hxb).symm)

theorem segment_subset_treeDirection {o a x y : X} (h4 : RealTree.FourPoint X)
    (hx : x ∈ openTreeDirection o a) (hy : y ∈ openTreeDirection o a) :
    segment x y ⊆ openTreeDirection o a := by
  intro z hz
  have hxy : 0 < gromovProduct o x y :=
    mem_treeDirection_trans h4 (mem_treeDirection_symm hx) hy
  have hcomp : gromovProduct o x y ≤ gromovProduct o x z := by
    have h := mem_segment_iff.mp hz
    simp only [gromovProduct_eq]
    linarith [dist_triangle o z y]
  exact mem_treeDirection_trans h4 hx (lt_of_lt_of_le hxy hcomp)

/-- A direction is exactly a connected component of the complement of the branch point. -/
theorem treeDirection_eq_connectedComponentIn [CompactSpace X]
    (h : TreeMetric X) {o a : X} (ha : a ≠ o) :
    openTreeDirection o a = connectedComponentIn ({o} : Set X)ᶜ a := by
  have hx : a ∈ openTreeDirection o a := mem_own_treeDirection ha
  have hpre : IsPreconnected (openTreeDirection o a) := by
    apply isPreconnected_of_forall_pair
    intro x hxa y hya
    obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x y).1
    refine ⟨segment x y, segment_subset_treeDirection h.1 hxa hya,
      RealTree.left_mem_segment _ _, RealTree.right_mem_segment _ _, ?_⟩
    rw [RealTree.segment_eq_image h.1 hγ]
    exact isPreconnected_Icc.image _ hγ.continuousOn
  have hsub : openTreeDirection o a ⊆ ({o} : Set X)ᶜ := by
    intro x hx' heq
    rw [mem_singleton_iff.mp heq] at hx'
    exact root_notMem_treeDirection o a hx'
  apply Subset.antisymm (hpre.subset_connectedComponentIn hx hsub)
  let Z : Set X := {x | x ≠ o ∧ gromovProduct o a x = 0}
  have hZ := RealTree.isOpen_gromovProduct_eq_zero h.1 o a
  have hdis : Disjoint (openTreeDirection o a) Z := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    have hh : 0 < gromovProduct o a x := hx
    rw [hz.2] at hh
    exact (lt_irrefl 0) hh
  have hunion : connectedComponentIn ({o} : Set X)ᶜ a ⊆ openTreeDirection o a ∪ Z := by
    intro x hx'
    have hxo : x ≠ o := connectedComponentIn_subset _ _ hx'
    rcases (gromovProduct_nonneg o a x).eq_or_lt with hz | hz
    · exact Or.inr ⟨hxo, hz.symm⟩
    · exact Or.inl hz
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_treeDirection o a) hZ hdis hunion ⟨a, mem_connectedComponentIn ha, hx⟩

/-- Adjoining the branch point gives the closure of a nonempty direction. -/
theorem closure_treeDirection [CompactSpace X] (h : TreeMetric X) {o a : X} (ha : a ≠ o) :
    closure (openTreeDirection o a) = insert o (openTreeDirection o a) := by
  let Z : Set X := {x | x ≠ o ∧ gromovProduct o a x = 0}
  have hopen : IsOpen Z := RealTree.isOpen_gromovProduct_eq_zero h.1 o a
  have hz : insert o (openTreeDirection o a) = Zᶜ := by
    ext x
    constructor
    · rintro (rfl | hx) hxZ
      · exact hxZ.1 rfl
      · have ht : 0 < gromovProduct o a x := hx
        rw [hxZ.2] at ht
        exact (lt_irrefl 0) ht
    · intro hx
      by_cases hxo : x = o
      · exact Or.inl hxo
      · exact Or.inr (lt_of_le_of_ne (gromovProduct_nonneg o a x) (fun hz ↦ hx ⟨hxo, hz.symm⟩))
  apply Subset.antisymm
  · exact closure_minimal (subset_insert _ _) (by rw [hz]; exact hopen.isClosed_compl)
  · intro x hx
    rcases hx with hx | hx
    · rw [hx, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h o a).1
      let t := min (dist o a) (ε / 2)
      have hd : 0 < dist o a := dist_pos.mpr ha.symm
      have ht₀ : 0 < t := lt_min hd (by positivity)
      have ht : t ∈ Icc 0 (dist o a) := ⟨ht₀.le, min_le_left _ _⟩
      refine ⟨γ t, ?_, ?_⟩
      · change 0 < gromovProduct o a (γ t)
        rw [gromovProduct_eq, dist_comm a (γ t),
          hγ.dist_left ht, hγ.dist_right ht]
        linarith
      · rw [hγ.dist_left ht]
        exact (min_le_right _ _).trans_lt (by linarith)
    · exact subset_closure hx

/-- The branch obtained by closing a direction is convex for metric segments. -/
theorem segment_subset_closedTreeDirection {o a x y : X} (h4 : RealTree.FourPoint X)
    (hx : x ∈ insert o (openTreeDirection o a)) (hy : y ∈ insert o (openTreeDirection o a)) :
    segment x y ⊆ insert o (openTreeDirection o a) := by
  have fromRoot {y : X} (hy : y ∈ openTreeDirection o a) :
      segment o y ⊆ insert o (openTreeDirection o a) := by
    intro q hq
    by_cases hqo : q = o
    · exact Or.inl hqo
    · right
      have hp : q ∈ openTreeDirection o y := by
        change 0 < gromovProduct o y q
        have hdist := mem_segment_iff.mp hq
        rw [gromovProduct_eq]
        linarith [dist_pos.mpr hqo, dist_comm o q, dist_comm q y]
      exact mem_treeDirection_trans h4 hy hp
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx, hy]
    intro q hq
    have hq := mem_segment_iff.mp hq
    rw [dist_self] at hq
    exact Or.inl (dist_eq_zero.mp (le_antisymm
      (by linarith [dist_nonneg (x := o) (y := q)]) dist_nonneg))
  · rw [hx]
    exact fromRoot hy
  · rw [hy, segment_comm]
    exact fromRoot hx
  · exact (segment_subset_treeDirection h4 hx hy).trans (subset_insert _ _)

/-- Every point other than the root belongs to its own direction. -/
theorem sUnion_range_treeDirection (o : X) : ⋃₀ range (openTreeDirection o) = ({o} : Set X)ᶜ := by
  ext x
  constructor
  · intro hx ho
    obtain ⟨_, ⟨a, rfl⟩, hx⟩ := mem_sUnion.mp hx
    rw [mem_singleton_iff.mp ho] at hx
    exact root_notMem_treeDirection o a hx
  · intro hx
    exact mem_sUnion.mpr ⟨openTreeDirection o x, mem_range_self x, mem_own_treeDirection hx⟩

/-- In a separable real tree there are only countably many directions at any point. -/
theorem countable_range_treeDirection [TopologicalSpace.SeparableSpace X]
    (h4 : RealTree.FourPoint X) (o : X) : (range (openTreeDirection o)).Countable := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  refine ((hDc.image (openTreeDirection o)).insert ∅).mono ?_
  rintro _ ⟨a, rfl⟩
  by_cases ha : a = o
  · left
    subst a
    ext x
    simp [openTreeDirection]
  · obtain ⟨b, hbD, hb⟩ := hD.exists_mem_open (isOpen_treeDirection o a)
      ⟨a, mem_own_treeDirection ha⟩
    exact Or.inr ⟨b, hbD, (treeDirection_eq_of_mem h4 hb).symm⟩

/-- Arc length adds over the closed directions at a point. The range of the direction
map is used as the index set, so a direction is counted once even if it has many representatives. -/
theorem lengthMeasure_eq_tsum_closedDirections [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) (o : X) :
    RealTree.lengthMeasure X univ =
      ∑' s : range (openTreeDirection o), RealTree.lengthMeasure X (insert o (s : Set X)) := by
  let μ := RealTree.lengthMeasure X
  let : NullSingletonClass (μH[1] : Measure X) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff X zero_lt_one
  have ho : μ {o} = 0 := by
    change RealTree.lengthMeasure X {o} = 0
    rw [RealTree.lengthMeasure_apply (measurableSet_singleton o)]
    exact measure_mono_null inter_subset_left (measure_singleton o)
  have hfull := measure_add_measure_compl (μ := μ) (measurableSet_singleton o)
  rw [ho, zero_add] at hfull
  have hdis : (range (openTreeDirection o)).Pairwise Disjoint := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact treeDirection_disjoint_of_ne h.1 hab
  have hm := measure_sUnion (μ := μ) (countable_range_treeDirection h.1 o) hdis
    (by rintro _ ⟨a, rfl⟩; exact (isOpen_treeDirection o a).measurableSet)
  rw [sUnion_range_treeDirection] at hm
  change μ univ = ∑' s : range (openTreeDirection o), μ (insert o (s : Set X))
  rw [← hfull, hm]
  apply tsum_congr
  intro s
  have hdiff : insert o (s : Set X) \ (s : Set X) ⊆ {o} := by
    rintro x ⟨hx | hx, hout⟩
    · exact hx
    · exact (hout hx).elim
  exact measure_eq_measure_of_null_sdiff (subset_insert _ _)
    (measure_mono_null hdiff ho)

end Burning
