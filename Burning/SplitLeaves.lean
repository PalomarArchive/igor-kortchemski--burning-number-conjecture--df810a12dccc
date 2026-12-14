module

public import Burning.Geometry.BranchCounts
public import Burning.RigidityHub

public section

namespace Burning

open Set BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- At a one-point split, the only leaf of one side that can be new is its
attachment point. -/
theorem PointSplit.left_leaf_of_ne_attachment {S P Q : Set X} {o z : X}
    (h : PointSplit S o P Q) (h4 : RealTree.FourPoint X)
    (hz : z ∈ leaves P) (hzo : z ≠ o) : z ∈ leaves S := by
  have ho : o ∈ P ∩ Q := by rw [h.inter_eq]; exact mem_singleton _
  have hnQ : z ∉ Q := fun hzQ => hzo (by
    have hz' : z ∈ P ∩ Q := ⟨hz.1, hzQ⟩
    rwa [h.inter_eq] at hz')
  refine ⟨h.union_eq ▸ Or.inl hz.1, ?_⟩
  intro a ha b hb hzab
  rw [← h.union_eq] at ha hb
  have hzseg := mem_segment_iff.mpr hzab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hz.2 a ha b hb hzab
  · rcases segment_subset_union_segments h4 a b o hzseg with hza | hzb
    · exact Or.inl ((hz.2 a ha o ho.1 (mem_segment_iff.mp hza)).resolve_right hzo)
    · exact False.elim (hnQ (h.right_subtree.convex o ho.2 b hb hzb))
  · rcases segment_subset_union_segments h4 a b o hzseg with hza | hzb
    · exact False.elim (hnQ (h.right_subtree.convex a ha o ho.2 hza))
    · exact Or.inr ((hz.2 o ho.1 b hb (mem_segment_iff.mp hzb)).resolve_left hzo)
  · exact False.elim (hnQ (h.right_subtree.convex a ha b hb hzseg))

/-- The two sides of a one-point split can be interchanged. -/
theorem PointSplit.swap {S P Q : Set X} {o : X} (h : PointSplit S o P Q) :
    PointSplit S o Q P := by
  refine ⟨?_, ?_, h.right_subtree, h.left_subtree⟩
  · rw [union_comm, h.union_eq]
  · rw [inter_comm, h.inter_eq]

/-- A nontrivial omitted side contains an original leaf away from the
attachment, so the retained side misses at least one original leaf. -/
theorem PointSplit.exists_leaf_outside_left {S P Q : Set X} {o : X}
    (h : PointSplit S o P Q) (h4 : RealTree.FourPoint X) (hq : ∃ z ∈ Q, z ≠ o) :
    ∃ z ∈ leaves S, z ∉ P := by
  obtain ⟨z, hzQ, hzo⟩ := hq
  obtain ⟨a, ha, b, hb, hz⟩ := exists_leaves_segment h4 h.right_subtree.compact hzQ
  have hleaf : ∃ y ∈ leaves Q, y ≠ o := by
    by_cases hao : a = o
    · by_cases hbo : b = o
      · exfalso
        subst a
        subst b
        have hdist := mem_segment_iff.mp hz
        rw [dist_self] at hdist
        apply hzo
        apply dist_eq_zero.mp
        linarith [dist_nonneg (x := o) (y := z), dist_nonneg (x := z) (y := o)]
      · exact ⟨b, hb, hbo⟩
    · exact ⟨a, ha, hao⟩
  obtain ⟨y, hy, hyo⟩ := hleaf
  refine ⟨y, h.swap.left_leaf_of_ne_attachment h4 hy hyo, fun hyP => ?_⟩
  have hyI : y ∈ P ∩ Q := ⟨hyP, hy.1⟩
  rw [h.inter_eq] at hyI
  exact hyo hyI

/-- A nontrivial split cannot increase the leaf count on either retained
side. If its junction is not a new leaf, the count strictly decreases. -/
theorem PointSplit.left_leaf_counts {S P Q : Set X} {o : X}
    (h : PointSplit S o P Q) (h4 : RealTree.FourPoint X) (hq : ∃ z ∈ Q, z ≠ o)
    (hfinite : (leaves S).Finite) :
    (leaves P).ncard ≤ (leaves S).ncard ∧
      (o ∉ leaves P → (leaves P).ncard < (leaves S).ncard) := by
  obtain ⟨x, hxs, hxP⟩ := h.exists_leaf_outside_left h4 hq
  have hbound : leaves P ⊆ insert o (leaves S \ {x}) := by
    intro z hz
    by_cases hzo : z = o
    · exact Or.inl hzo
    · exact Or.inr ⟨h.left_leaf_of_ne_attachment h4 hz hzo, fun hzx => hxP (hzx ▸ hz.1)⟩
  have hfst : (leaves S \ {x}).Finite := hfinite.subset sdiff_subset
  have hcard := Set.ncard_sdiff_singleton_add_one hxs hfinite
  constructor
  · exact (Set.ncard_le_ncard hbound (hfst.insert _)).trans
      ((Set.ncard_insert_le _ _).trans_eq hcard)
  · intro hn
    have hsub : leaves P ⊆ leaves S \ {x} := by
      intro z hz
      rcases hbound hz with rfl | hz
      · exact False.elim (hn hz)
      · exact hz
    have hh := Set.ncard_le_ncard hsub hfst
    omega

end Burning
