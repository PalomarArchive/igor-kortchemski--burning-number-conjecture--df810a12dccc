module

public import Burning.ManyFinishPlan
public import Burning.ManyRetainedRadii
public import Burning.ManyChargedInput
public import Burning.Geometry.ManyAugmentedSetupConcrete
public import Burning.Geometry.TerminalSiteOrder

@[expose] public section

namespace Burning.ManyAugmentation.Setup

open Set Metric MeasureTheory BGW.ContinuumTrees ManyFinish EarlySites ManyLabels
open InitialGroupAllocation ManyRetainedRadii

open scoped Classical ENNReal

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {s : SeparationThresholds.Input} {W : Finset X} {append : Finset ↥W} {T : Set X}
variable [Nontrivial ↥W] [MeasurableSpace (Space s W append)] [BorelSpace (Space s W append)]

/-- Use the actual disjoint radius schedule for the initial groups, retained
triples, exceptional demands and ordered final groups, then project its
centres to the original tree. An initial demand can also contain central
points assigned to it in the zero-defect case. -/
theorem covers_of_allocation (A : Setup s W append T) (hTne : T.Nonempty)
    (hCard : Fintype.card ↥W = s.q (6000*s.H)) {E : Finset ↥W} (hE : E.card ≤ 100*s.H)
    (p : Allocation s (fun i j : ↥W => dist (i : X) (j : X)) A.chargedDist E)
    (initialDemand : Fin (s.M+p.t) → Set (Space s W append))
    (exceptionalDemand : Fin E.card → Set (Space s W append))
    (hInitial : ∀ j i, i ∈ p.initial j →
      A.sites.privateTree A.tree (original s W append T) i ⊆ initialDemand j)
    (hInitialDiam : ∀ j x, x ∈ initialDemand j → ∀ y ∈ initialDemand j,
      dist x y ≤ 2*((s.k : ℝ)-1/2-j.val))
    (hExceptionalDiam : ∀ i x, x ∈ exceptionalDemand i → ∀ y ∈ exceptionalDemand i,
      dist x y ≤ 2*(s.RStar-s.exceptionalSlack))
    (hSmall : ∀ i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥W)),
      ∀ x ∈ A.sites.privateTree A.tree (original s W append T) i,
      ∀ y ∈ A.sites.privateTree A.tree (original s W append T) i,
      dist x y ≤ 2*(s.RStar-s.exceptionalSlack))
    (hCentral : original s W append T ⊆ (⋃ i, initialDemand i) ∪ (⋃ i, exceptionalDemand i) ∪
      ⋃ i : {i // i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥W))},
        A.sites.privateTree A.tree (original s W append T) i.val) : Covers T s.k := by
  let a := EarlySites.ofAllocation p hCard
  let U := enlarged s W append T
  have hk : (0 : ℝ) < s.k := by exact_mod_cast (s.one_le_H.trans s.H_le_k : 1 ≤ s.k)
  have hlength := (A.packing_length_strict hCard).trans_le A.length_bound
  have hbudget : (RealTree.lengthMeasure (Space s W append) U).toReal ≤
      (Fintype.card ↥W : ℝ) * s.RStar + s.delta := by
    rw [hCard]
    simpa only [SeparationThresholds.Input.delta, SeparationThresholds.Input.r,
      add_sub_cancel] using A.length_bound
  obtain ⟨order, horder⟩ := A.sites.exists_final_site_order_of_subset A.tree A.enlarged_compact
    A.mark_subset A.length_ne_top A.mark_separated (s.delta_pos_of_length hlength) hk hbudget a.leftover
  let e := (Fintype.equivFin a.leftover).symm
  have horderComplete (i : ↥a.leftover) :
      i ∈ range (e ∘ order.leader) ∨ i ∈ range (e ∘ order.other) := by
    rcases order.complete (e.symm i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j, (congrArg e hj).trans (e.apply_symm_apply i)⟩
    · exact Or.inr ⟨j, (congrArg e hj).trans (e.apply_symm_apply i)⟩
  have hcount : order.groups + order.remaining = a.leftover.card :=
    order.count.trans (Fintype.card_coe _)
  let b := a.schedule hcount
  let plan := a.plan hcount (e ∘ order.leader) (e ∘ order.other) order.leaderOf horderComplete
  have hg : order.groups ≤ 21*s.H := by
    apply horder.trans
    apply Nat.ceil_le.mpr
    push_cast
    apply (div_le_iff₀ hk).mpr
    have hu := s.delta_upper hlength
    have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
    have hA := s.A_le_two_H
    have hb : (s.A + 1/2 + (s.H : ℝ)/10^10) ≤ 21*s.H/8 := by linarith
    have hm := mul_le_mul_of_nonneg_right hb hk.le
    linarith
  have hN : (99/100 : ℝ)*s.k ≤ Fintype.card ↥a.leftover := by
    rw [Fintype.card_coe]
    exact a.leftover_large hE
  have hN₀ : 0 < Fintype.card ↥a.leftover := by
    by_contra! h
    have hz : Fintype.card ↥a.leftover = 0 := by omega
    rw [hz] at hN
    push_cast at hN
    linarith
  have hR : s.RStar + (b.initial : ℝ) = (b.k : ℝ)-1/2+a.t := by
    change s.RStar + ((s.M+a.t : ℕ) : ℝ) = (s.k : ℝ)-1/2+a.t
    rw [SeparationThresholds.Input.RStar, Nat.cast_add]
    ring
  have hOffsets : (a.t : ℝ) + b.triples + b.exceptional + b.leaders ≤ s.exceptionalSlack := by
    change (a.t : ℝ) + ((1000*s.H : ℕ) : ℝ) + E.card + order.groups ≤ s.exceptionalSlack
    have ht : (a.t : ℝ) ≤ s.H := by exact_mod_cast a.t_le
    have hD : (E.card : ℝ) ≤ 100*s.H := by exact_mod_cast hE
    have hG : (order.groups : ℝ) ≤ 21*s.H := by exact_mod_cast hg
    unfold SeparationThresholds.Input.exceptionalSlack
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s.H]
  have hWidth (j : Fin b.remaining) :
      dist (A.sites.site (plan.leader (plan.leaderOf j))) (A.sites.site (plan.other j)) +
        2 * A.charge (plan.other j) + 2 * leaderOffset a.t (plan.leaderOf j) ≤
          2 * ((b.label (.remaining j)).val : ℝ) + 1 := by
    exact nonleader_width_from_cost_order s.one_le_H rfl a.t_le hE hg hN hN₀ j
      (order.leaderOf j) (order.cost_le j)
  obtain ⟨retained, hSame, hRetained⟩ := exists_oriented_retained_covers_of_allocation (b := b) s
    A.tree (marks s W append) A.sites A.mark_subset A.enlarged_convex A.mark_separated
    A.charge A.charge_nonneg A.length_off_stem_le_charge A.raised_height p
    (fun _ _ hne => A.chargedDist_of_ne hne) rfl rfl
  have hSame' (j : Fin b.triples) : tripleSites (retained j) = tripleSites (plan.retained j) := by
    change tripleSites (retained j) = tripleSites (p.retained j)
    simpa only [Fin.cast_refl, id_eq] using hSame j
  let oriented := plan.orientRetained retained hSame'
  let base : ↥W → X := Subtype.val
  let ell := extensionHeight s W append
  apply (PendantExtension.covers_old_image_iff base ell T s.k).mp
  have hT₀ne : (original s W append T).Nonempty := hTne.image _
  let : Nonempty (Space s W append) := ⟨hT₀ne.some⟩
  apply covers_of_allocated_stages A.sites A.tree A.original_compact hT₀ne A.original_convex
    (fun _ h => Or.inl h) A.enlarged_convex A.mark_subset A.mark_separated
    A.charge A.charge_nonneg A.length_off_stem_le_charge A.raised_height
    oriented p.compact a.t hR hOffsets initialDemand exceptionalDemand hInitial
    ?_ hExceptionalDiam hSmall hCentral hWidth hRetained
  intro j x hx y hy
  rw [initial_radius]
  exact hInitialDiam j x hx y hy

end Burning.ManyAugmentation.Setup
