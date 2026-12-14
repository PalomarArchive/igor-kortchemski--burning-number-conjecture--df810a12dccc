module

public import Burning.Explicit.PackingRaised
public import Burning.Explicit.PackingAllocation
public import Burning.ManyRetainedRadii
public import Burning.Geometry.ThresholdMarkBudget
public import Burning.Geometry.TerminalSiteOrder

@[expose] public section

namespace Burning.PackingRaised.Setup

open Set Metric MeasureTheory BGW.ContinuumTrees ManyFinish EarlySites ManyLabels
open InitialGroupAllocation (tripleSites)
open ManyRetainedRadii PackingAllocation

open scoped Classical ENNReal

attribute [local instance] PendantExtension.metricSpace PackingRaised.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {s : PackingThresholds.Input} {W : Finset X} {append : Finset ↥W} {T : Set X}
variable [Nontrivial ↥W] [MeasurableSpace (Space s W append)] [BorelSpace (Space s W append)]

/-- Use the actual disjoint radius schedule for the initial groups, retained
triples, exceptional demands and ordered final groups, then project its
centres to the original tree. An initial demand can also contain central
points assigned to it in the zero-defect case. -/
theorem covers_of_allocation (A : Setup s W append T) (hTne : T.Nonempty)
    (hCard : Fintype.card ↥W = s.q (6000 * s.H)) {E : Finset ↥W} (hE : E.card ≤ 100 * s.H)
    (p : Allocation s (fun i j : ↥W => dist (i : X) (j : X))
      (PackingTripleSupply.chargedDist (marks s W append)
        (A.sites.charge A.tree (enlarged s W append T))) E)
    (initialDemand : Fin (s.M+p.t) → Set (Space s W append))
    (exceptionalDemand : Fin E.card → Set (Space s W append))
    (hInitial : ∀ j i, i ∈ p.initial j →
      A.sites.privateTree A.tree (original s W append T) i ⊆ initialDemand j)
    (hInitialDiam : ∀ j x, x ∈ initialDemand j → ∀ y ∈ initialDemand j,
      dist x y ≤ 2*((s.k : ℝ)-1/2-j.val))
    (hExceptionalDiam : ∀ i x, x ∈ exceptionalDemand i → ∀ y ∈ exceptionalDemand i,
      dist x y ≤ 2*(s.RStar-exceptionalSlack s))
    (hSmall : ∀ i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥W)),
      ∀ x ∈ A.sites.privateTree A.tree (original s W append T) i,
      ∀ y ∈ A.sites.privateTree A.tree (original s W append T) i,
      dist x y ≤ 2*(s.RStar-exceptionalSlack s))
    (hCentral : original s W append T ⊆ (⋃ i, initialDemand i) ∪ (⋃ i, exceptionalDemand i) ∪
      ⋃ i : {i // i ∉ range (fun j : Fin E.card => (exceptionalEquiv E j : ↥W))},
        A.sites.privateTree A.tree (original s W append T) i.val) : Covers T s.k := by
  let U := enlarged s W append T
  have hk : (0 : ℝ) < s.k := by exact_mod_cast (s.one_le_H.trans s.H_le_k : 1 ≤ s.k)
  let tip := marks s W append
  let charge := A.sites.charge A.tree U
  have hcharge (i : ↥W) : 0 ≤ charge i :=
    A.sites.charge_nonneg A.tree A.mark_subset A.length_ne_top i
  have hOff (i : ↥W) :
      RealTree.lengthMeasure _ (A.sites.privateTree A.tree U i \ A.sites.stem i) ≤
        ENNReal.ofReal (charge i) := by
    let privatePart := A.sites.privateTree A.tree U i
    have he : privatePart \ A.sites.stem i = privatePart \ indexedTreeSpan tip := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, fun hF =>
          hx.2 ((A.sites.privateTree_inter_hull A.tree A.mark_subset i).subset ⟨hx.1, hF⟩)⟩
      · exact fun hx => ⟨hx.1, fun hs => hx.2 (A.sites.stem_subset A.tree i hs)⟩
    have hlen := A.sites.privateTree_off_length A.tree A.mark_subset A.length_ne_top i
    have hfin : RealTree.lengthMeasure _ (privatePart \ indexedTreeSpan tip) ≠ ⊤ :=
      ne_top_of_le_ne_top A.length_ne_top (measure_mono (fun _ hx => hx.1.1))
    change RealTree.lengthMeasure _ (privatePart \ A.sites.stem i) ≤ ENNReal.ofReal (charge i)
    unfold charge CappedTerminalSites.charge
    rw [he, ← hlen, ENNReal.ofReal_toReal hfin]
  have hLengthStrict : s.r * s.RStar < (RealTree.lengthMeasure _ U).toReal := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ↥W
    have hLength := ThresholdMarkBudget.card_mul_lt_hullLength A.tree tip
      s.RStar_pos A.mark_separated hij
    have hmono := ENNReal.toReal_mono A.length_ne_top (measure_mono A.mark_subset)
    change _ < (RealTree.lengthMeasure _ (indexedTreeSpan tip)).toReal at hLength
    simpa only [PackingThresholds.Input.r, hCard] using hLength.trans_le hmono
  have hlength := hLengthStrict.trans_le A.length_bound
  have hbudget : (RealTree.lengthMeasure (Space s W append) U).toReal ≤
      (Fintype.card ↥W : ℝ) * s.RStar + s.delta := by
    rw [hCard]
    simpa only [PackingThresholds.Input.delta, PackingThresholds.Input.r,
      add_sub_cancel] using A.length_bound
  obtain ⟨order, horder⟩ := A.sites.exists_final_site_order_of_subset A.tree A.enlarged_compact
    A.mark_subset A.length_ne_top A.mark_separated (s.delta_pos_of_length hlength) hk hbudget p.leftover
  let e := (Fintype.equivFin p.leftover).symm
  have horderComplete (i : ↥p.leftover) :
      i ∈ range (e ∘ order.leader) ∨ i ∈ range (e ∘ order.other) := by
    rcases order.complete (e.symm i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j, (congrArg e hj).trans (e.apply_symm_apply i)⟩
    · exact Or.inr ⟨j, (congrArg e hj).trans (e.apply_symm_apply i)⟩
  have hcount : order.groups + order.remaining = p.leftover.card :=
    order.count.trans (Fintype.card_coe _)
  let b := p.schedule hCard hcount
  let plan := p.plan hCard hcount (e ∘ order.leader) (e ∘ order.other) order.leaderOf horderComplete
  have hg : order.groups ≤ 21*s.H := by
    apply horder.trans
    apply Nat.ceil_le.mpr
    push_cast
    apply (div_le_iff₀ hk).mpr
    have hu := s.delta_upper hlength
    have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
    have hA := s.A_le_two_H
    have hb : (s.A + 1/2 + (s.H : ℝ) * 5 / 10^6) ≤ 21*s.H/8 := by linarith
    have hm := mul_le_mul_of_nonneg_right hb hk.le
    linarith
  have hN : (99/100 : ℝ)*s.k ≤ Fintype.card ↥p.leftover := by
    rw [Fintype.card_coe]
    exact p.leftover_large hCard hE
  have hN₀ : 0 < Fintype.card ↥p.leftover := by
    by_contra! h
    have hz : Fintype.card ↥p.leftover = 0 := by omega
    rw [hz] at hN
    push_cast at hN
    linarith
  have hR : s.RStar + (b.initial : ℝ) = (b.k : ℝ)-1/2+p.t := by
    change (s.k : ℝ) - 1 / 2 - (s.M : ℝ) + ((s.M + p.t : ℕ) : ℝ) =
      (s.k : ℝ) - 1 / 2 + p.t
    rw [Nat.cast_add]
    ring
  have hOffsets : (p.t : ℝ) + b.triples + b.exceptional + b.leaders ≤ exceptionalSlack s := by
    change (p.t : ℝ) + ((1000*s.H : ℕ) : ℝ) + E.card + order.groups ≤ exceptionalSlack s
    have ht : (p.t : ℝ) ≤ s.H := by exact_mod_cast p.t_le
    have hD : (E.card : ℝ) ≤ 100*s.H := by exact_mod_cast hE
    have hG : (order.groups : ℝ) ≤ 21*s.H := by exact_mod_cast hg
    unfold exceptionalSlack
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s.H]
  have hWidth (j : Fin b.remaining) :
      dist (A.sites.site (plan.leader (plan.leaderOf j))) (A.sites.site (plan.other j)) +
        2 * charge (plan.other j) + 2 * leaderOffset p.t (plan.leaderOf j) ≤
          2 * ((b.label (.remaining j)).val : ℝ) + 1 := by
    exact nonleader_width_from_cost_order s.one_le_H rfl p.t_le hE hg hN hN₀ j
      (order.leaderOf j) (order.cost_le j)
  have hRoom : (6201 : ℝ) * s.H ≤ s.RStar := by
    have hScale := s.H_le_k_real
    norm_num at hScale
    linarith only [hScale, s.half_k_le_RStar, Nat.cast_nonneg (α := ℝ) s.H]
  have hSlack : if p.compact then
      TripleRadii.compactL p.beta p.P < TripleRadii.gamma b.spare p.t + (b.spare : ℝ) / 2
      else p.beta ≤ TripleRadii.gamma b.spare p.t := by
    change if p.compact then
      TripleRadii.compactL p.beta p.P < TripleRadii.gamma p.C p.t + (p.C : ℝ) / 2
      else p.beta ≤ TripleRadii.gamma p.C p.t
    have hh := p.type_slack
    cases hc : p.compact
    · simpa [hc] using hh
    · exact (show 0 < p.C ∧ _ by simpa [hc] using hh).2
  obtain ⟨retained, hSame, hRetained⟩ := exists_oriented_retained_covers_at (b := b) s.RStar
    s.one_le_H hRoom A.tree tip A.sites A.mark_subset A.enlarged_convex A.mark_separated
    charge hcharge hOff A.raised_height rfl p.C_le p.t_le (by linarith only [p.P_pos]) p.P_le
    p.beta_nonneg p.beta_le p.compact hSlack p.retained
    (fun j => tripleFits_at_of_chargedDist s.RStar tip charge (p.retained j) (p.retained_fit j))
  have hSame' (j : Fin b.triples) : tripleSites (retained j) = tripleSites (plan.retained j) := by
    change tripleSites (retained j) = tripleSites (p.retained j)
    exact hSame j
  let oriented := plan.orientRetained retained hSame'
  let base : ↥W → X := Subtype.val
  let ell := extensionHeight s W append
  apply (PendantExtension.covers_old_image_iff base ell T s.k).mp
  have hT₀ne : (original s W append T).Nonempty := hTne.image _
  let : Nonempty (Space s W append) := ⟨hT₀ne.some⟩
  apply covers_of_allocated_stages A.sites A.tree A.original_compact hT₀ne A.original_convex
    (fun _ h => Or.inl h) A.enlarged_convex A.mark_subset A.mark_separated
    charge hcharge hOff A.raised_height
    oriented p.compact p.t hR hOffsets initialDemand exceptionalDemand hInitial
    ?_ hExceptionalDiam hSmall hCentral hWidth hRetained
  intro j x hx y hy
  rw [initial_radius]
  exact hInitialDiam j x hx y hy

end Burning.PackingRaised.Setup
