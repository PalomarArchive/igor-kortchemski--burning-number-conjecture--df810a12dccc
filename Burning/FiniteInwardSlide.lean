module

public import Burning.SplitLeaves
public import Burning.TreeDirections

public section

namespace Burning

open Set Metric BGW.ContinuumTrees BGW.MetricMeasure
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- If every point of a finite span other than its root lies in one direction,
a sufficiently short initial segment towards any point in that direction is
a genuine inward slide. The finitely many generating points furnish a
positive common initial length. -/
theorem exists_finite_inward_slide (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) {o a : X} (ho : o ∈ span x) (ha : a ∈ span x) (hao : a ≠ o)
    (hsame : ∀ b ∈ span x, b ≠ o → 0 < gromovProduct o a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ segment o a, 0 < dist o p ∧ dist o p < ε ∧
      span x = descendants (span x) o p ∪ segment o p := by
  classical
  let L : Finset ℝ := insert ε (insert (dist o a)
    ((Finset.univ.filter fun i => x i ≠ o).image fun i => gromovProduct o a (x i)))
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ s ∈ L, 0 < s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hε
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact dist_pos.mpr hao.symm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact hsame (x i) (RealTree.sample_mem_span x i) (Finset.mem_filter.mp hi).2
  let δ := L.min' hL / 2
  have hmpos : 0 < L.min' hL := hpos _ (Finset.min'_mem _ _)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδlt (t : ℝ) (ht : t ∈ L) : δ < t := by
    have H := Finset.min'_le _ _ ht
    dsimp [δ]
    linarith
  have hδa : δ ≤ dist o a := (hδlt _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).le
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h o a).1
  let p := γ δ
  have hγδ : δ ∈ Icc 0 (dist o a) := ⟨hδ.le, hδa⟩
  have hp : p ∈ segment o a := (RealTree.segment_eq_image h.1 hγ).symm ▸ ⟨δ, hγδ, rfl⟩
  have hd : dist o p = δ := hγ.dist_left hγδ
  refine ⟨p, hp, hd ▸ hδ, ?_, ?_⟩
  · rw [hd]; exact hδlt _ (Finset.mem_insert_self _ _)
  let S := span x
  let D := descendants S o p
  have hseg (u v : X) := ((treeMetric_iff X).mp h u v).1
  have hSconv : ∀ u ∈ S, ∀ v ∈ S, segment u v ⊆ S :=
    fun u hu v hv => RealTree.segment_subset_span h.1 hseg x hu hv
  have hpS : p ∈ S := hSconv o ho a ha hp
  have hDconv : ∀ u ∈ D, ∀ v ∈ D, segment u v ⊆ D := by
    intro u hu v hv w hw
    refine ⟨hSconv u hu.1 v hv.1 hw, ?_⟩
    rcases segment_subset_union_segments h.1 u v p hw with hw | hw
    · rw [segment_comm u p] at hw
      exact subsegment_left hu.2 hw
    · exact subsegment_left hv.2 hw
  have hpD : p ∈ D := ⟨hpS, RealTree.right_mem_segment o p⟩
  have hUnionConv : ∀ u ∈ D ∪ segment o p, ∀ v ∈ D ∪ segment o p,
      segment u v ⊆ D ∪ segment o p := by
    intro u hu v hv z hz
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl (hDconv u hu v hv hz)
    · rcases segment_subset_union_segments h.1 u v p hz with hz | hz
      · exact Or.inl (hDconv u hu p hpD hz)
      · exact Or.inr (segment_closed_under_segments h.1 (RealTree.right_mem_segment _ _) hv hz)
    · rcases segment_subset_union_segments h.1 u v p hz with hz | hz
      · exact Or.inr (segment_closed_under_segments h.1 hu (RealTree.right_mem_segment _ _) hz)
      · exact Or.inl (hDconv p hpD v hv hz)
    · exact Or.inr (segment_closed_under_segments h.1 hu hv hz)
  have hsample (i : Fin n) : x i ∈ D ∪ segment o p := by
    by_cases hxi : x i = o
    · exact Or.inr (hxi.symm ▸ RealTree.left_mem_segment o p)
    · refine Or.inl ⟨RealTree.sample_mem_span x i, ?_⟩
      have hh : dist o p ≤ gromovProduct o a (x i) := by
        rw [hd]
        apply (hδlt _ ?_).le
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩))
      exact (mem_segment_iff_le_gromovProduct h.1 hp).mpr hh
  refine Subset.antisymm ?_ (union_subset descendants_subset (hSconv o ho p hpS))
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  exact hUnionConv _ (hsample i) _ (hsample j) hj

end Burning
