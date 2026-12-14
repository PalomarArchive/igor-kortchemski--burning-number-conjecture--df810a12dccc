module

public import Burning.FiniteGeometry

public section

namespace Burning

open Set BGW.ContinuumTrees

universe u

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- Subtype balls have the distances of their ambient counterparts, and the
ambient formulation already requires the centers to lie in the subtree. -/
theorem covers_subtype_iff {S : Set X} (k : ℕ) :
    Covers (univ : Set S) k ↔ Covers S k := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨fun j => (c j : X), fun j => (c j).property,
      fun x hx => hc ⟨x, hx⟩ (mem_univ _)⟩
  · rintro ⟨c, hmem, hc⟩
    exact ⟨fun j => ⟨c j, hmem j⟩, fun _ => mem_univ _,
      fun x _ => hc x x.property⟩

omit [CompactSpace X] in
/-- The generating sample of a finite span continues to generate its entire
intrinsic metric space. -/
theorem span_subtype_eq_univ {n : ℕ} (x : Fin n → X) :
    span (fun i : Fin n => (⟨x i, RealTree.sample_mem_span x i⟩ : span x)) = univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hj⟩⟩

/-- To prove the compact-tree upper bound it suffices to cover all nonempty
finite spans, viewed as real trees in their own right. -/
theorem compact_of_finitely_generated (K : ℕ)
    (hfinite : ∀ k ≥ K, ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      TreeMetric Y → (∃ (n : ℕ) (x : Fin n → Y), span x = univ) →
        LengthLE (univ : Set Y) ((k : ℝ)^2) → Covers (univ : Set Y) k) :
    CompactTarget.{u} := by
  refine ⟨K, ?_⟩
  intro k hk Y _ _ _ htree hlength
  suffices ∀ t : Finset Y, ∃ c : Fin k → Y,
      ∀ y ∈ t, ∃ j, dist (c j) y ≤ (j.val : ℝ) + 1 / 2 by
    obtain ⟨c, hc⟩ := compact_cover (fun j : Fin k => (j.val : ℝ) + 1 / 2) this
    exact ⟨c, fun _ => mem_univ _, fun y _ => hc y⟩
  intro t
  classical
  let z : Y := Classical.choice ‹Nonempty Y›
  let s := insert z t
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let x (i : Fin (n + 1)) : Y := (s.equivFin.symm (Fin.cast hn.symm i)).val
  have hsub : (↑s : Set Y) ⊆ span x := by
    intro w hw
    let i := Fin.cast hn (s.equivFin ⟨w, hw⟩)
    have hi : x i = w := by simp [x, i]
    exact hi ▸ RealTree.sample_mem_span x i
  have hseg := fun a b => ((treeMetric_iff Y).mp htree a b).1
  let : CompactSpace (span x) := isCompact_iff_compactSpace.mp (RealTree.isCompact_span htree.1 hseg x)
  let : Nonempty (span x) := ⟨⟨z, hsub (Finset.mem_insert_self _ _)⟩⟩
  have htree' : TreeMetric (span x) :=
    (treeMetric_iff _).mpr (RealTree.isRealTree_span htree.1 hseg x)
  have hconv : ∀ a ∈ span x, ∀ b ∈ span x, RealTree.segment a b ⊆ span x :=
    fun a ha b hb => RealTree.segment_subset_span htree.1 hseg x ha hb
  have hlength' : LengthLE (univ : Set (span x)) ((k : ℝ)^2) :=
    (lengthLE_subtype_iff hconv).mpr fun n a _ => hlength n a (fun _ => mem_univ _)
  obtain ⟨c, _, hc⟩ := (covers_subtype_iff k).mp
    (hfinite k hk (span x) htree' ⟨_, _, span_subtype_eq_univ x⟩ hlength')
  exact ⟨c, fun w hw => hc w (hsub (Finset.mem_insert_of_mem hw))⟩

end Burning
