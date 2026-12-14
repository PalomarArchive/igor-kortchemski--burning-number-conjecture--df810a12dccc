module

public import Burning.Geometry.ManyAugmentedSetupConcrete

public section

namespace Burning.ManyAugmentation.Setup

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped Classical

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {s : SeparationThresholds.Input} {W : Finset X} {append : Finset ↥W} {T : Set X}
variable [Nonempty ↥W] [MeasurableSpace (Space s W append)] [BorelSpace (Space s W append)]

/-- Reindex the exceptional demands and make each initial demand the union of
the original private parts in its already allocated group. The pair distances
between the original marks give the exact diameter of each initial demand. -/
theorem regular_finish_demands (A : Setup s W append T) {m : ℕ}
    (initial : Fin m → Finset ↥W) (radius : Fin m → ℝ)
    (E : Finset ↥W) (assigned : ↥W → Set (Space s W append)) (enumerate : Fin E.card ≃ ↥E)
    (hDiam : ∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack))
    (hSmall : ∀ i ∉ E, ∀ a ∈ A.sites.privateTree A.tree (original s W append T) i,
      ∀ b ∈ A.sites.privateTree A.tree (original s W append T) i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack))
    (hCov : original s W append T ⊆ (⋃ i : ↥E, assigned i) ∪
      ⋃ i : {i // i ∉ E}, A.sites.privateTree A.tree (original s W append T) i.val)
    (hInit : ∀ j i, i ∈ initial j → i ∉ E)
    (hRadius : ∀ j, s.RStar - s.exceptionalSlack ≤ radius j)
    (hPairs : ∀ j, ∀ i ∈ initial j, ∀ l ∈ initial j, i ≠ l → dist (i : X) (l : X) ≤ 2 * radius j) :
    let exceptional := fun j ↦ (enumerate j : ↥W)
    ∃ (initialDemand : Fin m → Set (Space s W append)) (exceptionalDemand : Fin E.card → Set (Space s W append)),
      (∀ j i, i ∈ initial j → A.sites.privateTree A.tree (original s W append T) i ⊆ initialDemand j) ∧
      (∀ j a, a ∈ initialDemand j → ∀ b ∈ initialDemand j, dist a b ≤ 2 * radius j) ∧
      (∀ j a, a ∈ exceptionalDemand j → ∀ b ∈ exceptionalDemand j, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      (∀ i ∉ range exceptional, ∀ a ∈ A.sites.privateTree A.tree (original s W append T) i,
        ∀ b ∈ A.sites.privateTree A.tree (original s W append T) i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      original s W append T ⊆ (⋃ j, initialDemand j) ∪ (⋃ j, exceptionalDemand j) ∪
        ⋃ i : {i // i ∉ range exceptional}, A.sites.privateTree A.tree (original s W append T) i.val := by
  classical
  let T₀ := original s W append T
  let e := embed s W append
  let exceptional := fun j ↦ (enumerate j : ↥W)
  let initialDemand (j : Fin m) := ⋃ i : ↥(initial j), A.sites.privateTree A.tree T₀ i.val
  let exceptionalDemand (j : Fin E.card) := assigned (exceptional j)
  have hrange : range exceptional = (E : Set ↥W) := by
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      exact (enumerate j).property
    · intro hi
      exact ⟨enumerate.symm ⟨i, hi⟩, congrArg Subtype.val (enumerate.apply_symm_apply ⟨i, hi⟩)⟩
  refine ⟨initialDemand, exceptionalDemand, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hi a ha
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, ha⟩
  · intro j
    have hWithin : ∀ i ∈ initial j, ∀ a ∈ A.sites.privateTree A.tree T₀ i,
        ∀ b ∈ A.sites.privateTree A.tree T₀ i, dist a b ≤ 2 * radius j :=
      fun i hi a ha b hb ↦ (hSmall i (hInit j i hi) a ha b hb).trans (by linarith [hRadius j])
    have hPairs' : ∀ i ∈ initial j, ∀ l ∈ initial j, i ≠ l → dist (e i) (e l) ≤ 2 * radius j := by
      intro i hi l hl hne
      have he : Isometry e := isometry_embed s W append
      rw [he.dist_eq]
      exact hPairs j i hi l hl hne
    exact A.sites.pairwise_dist_le_group_original_private A.tree A.mark_separated
      (initial j) (fun i ↦ e i) A.original_marks A.original_height hWithin hPairs'
  · exact fun j ↦ hDiam (exceptional j) (enumerate j).property
  · intro i hi
    rw [hrange] at hi
    exact hSmall i hi
  · intro z hz
    rcases hCov hz with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have he : assigned i.val = exceptionalDemand (enumerate.symm i) := by simp [exceptionalDemand, exceptional]
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨enumerate.symm i, he ▸ hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨⟨i.val, hrange.symm ▸ i.property⟩, hi⟩)

end Burning.ManyAugmentation.Setup
