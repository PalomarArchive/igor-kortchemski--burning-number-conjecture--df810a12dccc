module

public import Burning.Geometry.ManyAugmentedZeroDefect
public import Burning.ManyChargedInput
public import Burning.ManyFinishPlan
public import Burning.ManyFinalAssembly

public section

namespace Burning.ManyAugmentation.Setup

open Set Metric MeasureTheory BGW.ContinuumTrees
open InitialGroupAllocation ManyFinish
open scoped Classical

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} (I : ManyRankInput T k) (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent] [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- The special row either covers the original span directly or supplies
the exact radius-(R) close-pair demand and its representative demands to
the common allocation finish. -/
theorem exists_zero_defect_demands_or_cover (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) :
    let s := I.thresholds
    let T₀ := original s P.recent P.appendSet T
    Covers T k ∨ ∃ (E : Finset ↥P.recent), E.card ≤ 100 * s.H ∧
      ∃ (p : Allocation s (fun i j : ↥P.recent => dist (i : X) (j : X)) A.chargedDist E),
      ∃ (initialDemand : Fin (s.M + p.t) → Set (Space s P.recent P.appendSet))
        (exceptionalDemand : Fin E.card → Set (Space s P.recent P.appendSet)),
      (∀ j i, i ∈ p.initial j → A.sites.privateTree A.tree T₀ i ⊆ initialDemand j) ∧
      (∀ j x, x ∈ initialDemand j → ∀ y, y ∈ initialDemand j →
        dist x y ≤ 2 * ((s.k : ℝ) - 1 / 2 - j.val)) ∧
      (∀ j x, x ∈ exceptionalDemand j → ∀ y, y ∈ exceptionalDemand j →
        dist x y ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      (∀ i ∉ range (fun j : Fin E.card => (EarlySites.exceptionalEquiv E j : ↥P.recent)),
        ∀ x ∈ A.sites.privateTree A.tree T₀ i, ∀ y ∈ A.sites.privateTree A.tree T₀ i,
          dist x y ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      T₀ ⊆ (⋃ j, initialDemand j) ∪ (⋃ j, exceptionalDemand j) ∪
        ⋃ i : {i : ↥P.recent // i ∉ range (fun j : Fin E.card => (EarlySites.exceptionalEquiv E j : ↥P.recent))},
          A.sites.privateTree A.tree T₀ i.val := by
  let s := I.thresholds
  let T₀ := original s P.recent P.appendSet T
  have hCard : Fintype.card ↥P.recent = s.q (6000 * s.H) :=
    Fintype.card_coe P.recent |>.trans P.recent_card
  have hThree : 3 ≤ Fintype.card ↥P.recent := by
    rw [Fintype.card_coe]
    exact recent_card_at_least_three I P
  let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
  rcases zero_defect_of_setup I P A tree hT hM hA hHsmall with hCover | hinter
  · exact Or.inl hCover
  obtain ⟨i, j, hij, hClose, E, hE, hEC, c, _hc, rep, hCover, hPairCover, hSmall⟩ := hinter
  have hM : s.M = 0 := hM
  have hA : s.A = 0 := hA
  have hRadius : s.RStar = (s.k : ℝ) - 1 / 2 := by
    rw [SeparationThresholds.Input.RStar, hM, Nat.cast_zero, sub_zero]
  have hAvoid : Disjoint ({i, j} : Finset ↥P.recent) E := by
    refine Finset.disjoint_left.mpr fun l hl hle => ?_
    exact (Finset.mem_compl.mp (hE hle)) hl
  obtain ⟨ell, hLength, hSupply⟩ := A.exists_charged_triple_supply hCard E
  obtain ⟨p, _, ht, _, hP⟩ := exists_zero_defect_close_pair_allocation s
    (fun i j : ↥P.recent => dist (i : X) (j : X)) A.chargedDist
    (fun _ _ => dist_comm _ _) hM hA hHsmall hLength E hEC hSupply hij hAvoid
    (by change dist (i : X) (j : X) ≤ 2 * s.RStar at hClose
        rwa [hRadius] at hClose)
  have hEC' : E.card ≤ 100 * s.H := by have := s.one_le_H; omega
  let enumerate := EarlySites.exceptionalEquiv E
  let initialDemand (_ : Fin (s.M + p.t)) := closedBall c s.RStar
  let exceptionalDemand (l : Fin E.card) := closedBall (rep (enumerate l)).val (s.RStar - s.exceptionalSlack)
  have exceptionalRange : range (fun j : Fin E.card => (enumerate j : ↥P.recent)) =
      (E : Set ↥P.recent) := EarlySites.exceptional_range (E := E)
  have hMCount : s.M + p.t = 1 := by rw [hM, ht, zero_add]
  refine Or.inr ⟨E, hEC', p, initialDemand, exceptionalDemand, ?_, ?_, ?_, ?_, ?_⟩
  · intro l v hv
    exact hPairCover v (hP l ▸ hv)
  · intro l x hx y hy
    have hl : l.val = 0 := by have := l.isLt; omega
    have hx' : dist x c ≤ s.RStar := mem_closedBall.mp hx
    have hy' : dist y c ≤ s.RStar := mem_closedBall.mp hy
    linarith only [dist_triangle_right x y c, hx', hy', hRadius, show (l.val : ℝ) = 0 by exact_mod_cast hl]
  · intro l x hx y hy
    exact (dist_triangle_right x y (rep (enumerate l)).val).trans
      (by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hy])
  · intro l _ x hx y hy
    exact hSmall l x hx y hy
  · intro x hx
    rcases hCover hx with (hinit | hrep) | hrest
    · exact Or.inl (Or.inl (mem_iUnion_of_mem ⟨0, by omega⟩ hinit))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hrep
      have hh : x ∈ exceptionalDemand (enumerate.symm l) := by
        simpa [exceptionalDemand] using hl
      exact Or.inl (Or.inr (mem_iUnion_of_mem _ hh))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hrest
      have hn : l.val ∉ range (fun j : Fin E.card => (enumerate j : ↥P.recent)) := by
        rw [exceptionalRange]
        exact fun h => l.property (Finset.mem_union_right _ h)
      exact Or.inr (mem_iUnion_of_mem ⟨l.val, hn⟩ hl)

/-- Finish the zero-defect branch. If the original marks are strictly
separated the cover is immediate. Otherwise the pair and representative
demands feed the common retained-triple and leftover cover. -/
theorem covers_zero_defect (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) : Covers T k := by
  have hCard : Fintype.card ↥P.recent = I.thresholds.q (6000 * I.thresholds.H) :=
    (Fintype.card_coe P.recent).trans P.recent_card
  have hThree : 3 ≤ Fintype.card ↥P.recent := by
    rw [Fintype.card_coe]
    exact recent_card_at_least_three I P
  let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
  rcases exists_zero_defect_demands_or_cover I P A tree hT hM hA hHsmall with h | h
  · exact h
  · obtain ⟨E, hE, p, initialDemand, exceptionalDemand, hInit, hDiam, hExDiam, hSmall, hCentral⟩ := h
    simpa only [I.rank_eq] using
      A.covers_of_allocation hT.1 hCard hE p initialDemand exceptionalDemand hInit hDiam hExDiam hSmall hCentral

end Burning.ManyAugmentation.Setup
