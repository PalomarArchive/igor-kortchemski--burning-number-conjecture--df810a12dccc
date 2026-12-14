module

public import Burning.ManyFinalAssembly
public import Burning.Geometry.ManyAugmentedDemands

public section

namespace Burning.ManyAugmentation.Setup

open Set Metric MeasureTheory BGW.ContinuumTrees
open GreedyBallPacking InitialGroupAllocation ManyFinish.EarlySites
open scoped Classical

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} (I : ManyRankInput T k) (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent] [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- Finish the five regular allocation rows from the exact extremal packings
and their augmented private and exceptional demands. -/
theorem covers_regular_of_packing (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k)
    (hRegular : (I.thresholds.H : ℝ) / 10000 ≤ I.thresholds.A ∨
      1000 < I.thresholds.H ∨ 0 < I.thresholds.M) : Covers T k := by
  classical
  let s := I.thresholds
  let W := P.recent
  have hCard : Fintype.card ↥W = s.q (6000 * s.H) := by
    rw [Fintype.card_coe]
    exact P.recent_card
  have hCard₃ : 3 ≤ Fintype.card ↥W := by
    rw [Fintype.card_coe]
    exact recent_card_at_least_three I P
  let : Nontrivial ↥W := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
  have hCardR : (W.card : ℝ) = s.r := by
    rw [SeparationThresholds.Input.r, ← hCard, Fintype.card_coe]
  have hRank : RankBound s (fun i j : ↥W ↦ dist (i : X) (j : X)) := by
    let e : ↥W ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    exact rankBound_of_packing_count s I.net e (fun i ↦ P.recent_packing.1 i.property)
      (fun j ↦ by rw [I.rank_eq]; exact I.count_eq j)
  have hpack : IsMaximumPacking I.net W s.deepestRadius :=
    (recent_relaxedRadius_eq I) ▸ P.recent_packing
  have hNet : ∀ x ∈ T, ∃ z ∈ I.net, dist x z ≤ 1 := by
    intro x hx
    obtain ⟨z, hz, h⟩ := I.net_covers x hx
    exact ⟨z, hz, by rwa [dist_comm]⟩
  obtain ⟨E, assignment, hE, hEExact, _, hEDiam, hSmall, hCov⟩ := exists_central_assignment
    s W P.appendSet A tree I.net I.net_subset hNet hpack hCardR
  obtain ⟨ℓ, hLength, supply⟩ := A.exists_charged_triple_supply hCard E
  have hp := (A.packing_length_strict hCard).trans_le A.length_bound
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (s.one_le_H.trans s.H_le_k))
  have hRatio : 0 ≤ s.delta / (s.k : ℝ) := div_nonneg (s.delta_pos_of_length hp).le hk.le
  have hE' : (E.card : ℝ) ≤ 3 + 38 * s.delta / (s.k : ℝ) := by
    calc
      _ ≤ 1 + 14 * s.delta / (s.k : ℝ) := hEExact
      _ = 1 + 14 * (s.delta / (s.k : ℝ)) := by ring
      _ ≤ 3 + 38 * (s.delta / (s.k : ℝ)) := by linarith
      _ = _ := by ring
  obtain ⟨allocation⟩ := exists_regular_allocation s (fun i j : ↥W ↦ dist (i : X) (j : X))
    A.chargedDist (fun _ _ ↦ dist_comm _ _) hRank hCard (fun _ _ hne ↦ A.original_dist_le_chargedDist hne)
    (fun _ _ hne ↦ A.chargedDist_separated hne) hLength hp E hE hE' supply hRegular
  let radius (j : Fin (s.M + allocation.t)) := (s.k : ℝ) - 1 / 2 - j.val
  have hInit (j : Fin (s.M + allocation.t)) (i : ↥W) (hi : i ∈ allocation.initial j) : i ∉ E :=
    fun he ↦ Finset.disjoint_left.mp (allocation.initial_avoid j) hi he
  have hRadius (j : Fin (s.M + allocation.t)) : s.RStar - s.exceptionalSlack ≤ radius j := by
    have hJ : (j.val : ℝ) ≤ (s.M : ℝ) + allocation.t := by exact_mod_cast j.isLt.le
    have hT : (allocation.t : ℝ) ≤ s.H := by exact_mod_cast allocation.t_le_H
    unfold radius SeparationThresholds.Input.RStar SeparationThresholds.Input.exceptionalSlack
    linarith [Nat.cast_nonneg (α := ℝ) s.H]
  have hPairs (j : Fin (s.M + allocation.t)) (i : ↥W) (hi : i ∈ allocation.initial j)
      (l : ↥W) (hl : l ∈ allocation.initial j) (hne : i ≠ l) :
      dist (i : X) (l : X) ≤ 2 * radius j := allocation.initial_dist j i hi l hl hne
  obtain ⟨initial, exceptional, hI, hIDiam, hExDiam, hWithin, hCentral⟩ := A.regular_finish_demands
    allocation.initial radius E assignment (exceptionalEquiv E) hEDiam hSmall hCov hInit hRadius hPairs
  have h := A.covers_of_allocation hT.1 hCard hE allocation initial exceptional
    hI hIDiam hExDiam hWithin hCentral
  exact I.rank_eq ▸ h

end Burning.ManyAugmentation.Setup
