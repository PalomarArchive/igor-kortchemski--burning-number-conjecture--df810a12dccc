module

public import Burning.Geometry.PendantChargedHull
public import Burning.Geometry.GroupTourOrder

public section

namespace Burning.PendantExtension

open Finset Set Metric MeasureTheory BGW.ContinuumTrees

attribute [local instance] metricSpace

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Appending the site charges, touring the enlarged connector, and ordering
the visits produces the exact prefix-cost bound for the final groups. -/
theorem exists_ordered_charged_groups {n m : ℕ} (h : TreeMetric X)
    (sample : Fin (m + 1) → X) (site : Fin n → X) (hsite : ∀ i, site i ∈ span sample)
    (hinj : Function.Injective site) (charge : Fin n → ℝ) (hc : ∀ i, 0 ≤ charge i)
    (tree : TreeMetric (Carrier site charge)) [CompactSpace (Carrier site charge)]
    [MeasurableSpace (Carrier site charge)] [BorelSpace (Carrier site charge)]
    {Δ k : ℝ} (hΔ : 0 < Δ) (hk : 0 < k)
    (hlen : spanLength sample + ∑ i, charge i ≤ 2 * Δ) :
    ∃ group : Fin n → Fin ⌈8 * Δ / k⌉₊,
      Fintype.card (NonemptyTourGroups group) ≤ ⌈8 * Δ / k⌉₊ ∧
      ∀ g : NonemptyTourGroups group,
        let _ : Nonempty (TourGroup group g) := tourGroup_nonempty g
        ∃ order : Fin (Fintype.card (TourGroup group g)) ≃ TourGroup group g,
          ∀ j, j ≠ 0 →
            dist (site (order 0)) (site (order j)) + charge (order 0) + charge (order j) ≤
              (j.val : ℝ) * (k / Fintype.card (TourGroup group g)) := by
  classical
  let I := Fin (m + 1) ⊕ Fin n
  let f : I → Carrier site charge := Sum.elim (old site charge ∘ sample) (endpoint site charge)
  let U := indexedTreeSpan f
  have hU : (old site charge '' span sample) ∪ ⋃ i, arm site charge i = U :=
    enlarged_eq_indexedTreeSpan site charge h tree sample hsite hc
  have hIf : Fintype.card I = m + n + 1 := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin (m + n + 1) ≃ I := (finCongr hIf.symm).trans (Fintype.equivFin I).symm
  let augmented := f ∘ e
  have hspan : span augmented = U := by
    ext x
    change x ∈ span augmented ↔ x ∈ indexedTreeSpan f
    rw [mem_indexedTreeSpan_iff]
    constructor
    · intro hx
      obtain ⟨i, j, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨e i, e j, hx⟩
    · rintro ⟨i, j, hx⟩
      exact mem_iUnion₂.mpr ⟨e.symm i, e.symm j, by simpa only [augmented, Function.comp_apply,
        e.apply_symm_apply, RealTree.segment] using hx⟩
  have hL : spanLength augmented ≤ 2 * Δ := by
    have hb := embedded_span_arm_length_le site charge h tree sample hc
    rw [hU, ← hspan, length_span tree] at hb
    have hnonneg : 0 ≤ spanLength sample + ∑ i, charge i :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg) (Finset.sum_nonneg fun i _ => hc i)
    exact ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp hb).trans hlen
  obtain ⟨tour⟩ := span_timedTreeTour tree augmented
  have hvisit (i : Fin n) : ∃ t ∈ Icc 0 (2 * spanLength augmented), tour.walk t = endpoint site charge i := by
    apply tour.visit
    rw [hspan]
    exact indexedTreeSpan_mark_mem f (.inr i)
  choose time htime hvisit using hvisit
  have htimeInj : Function.Injective time := by
    intro i j he
    by_contra hn
    have he' : endpoint site charge i = endpoint site charge j := by rw [← hvisit i, he, hvisit j]
    have hp : 0 < dist (site i) (site j) := dist_pos.mpr fun h => hn (hinj h)
    have hd := dist_endpoints_ne site charge hn (hc i) (hc j)
    rw [he', dist_self] at hd
    linarith [hc i, hc j]
  obtain ⟨group, _, card, order⟩ := exists_ordered_tour_partition tour hΔ hk
    (by linarith : 2 * spanLength augmented ≤ 4 * Δ) time htimeInj htime
  refine ⟨group, card, fun g => ?_⟩
  let : Nonempty (TourGroup group g) := tourGroup_nonempty g
  obtain ⟨_, _, ord, ho⟩ := order g
  refine ⟨ord, fun j hj => ?_⟩
  have hne : (ord 0 : Fin n) ≠ (ord j : Fin n) := fun he => hj ((ord.injective (Subtype.ext he)).symm)
  have hh := ho j
  rw [hvisit, hvisit, dist_endpoints_ne site charge hne (hc _) (hc _)] at hh
  exact hh

end Burning.PendantExtension
