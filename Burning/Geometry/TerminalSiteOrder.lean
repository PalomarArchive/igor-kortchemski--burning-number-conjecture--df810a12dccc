module

public import Burning.Geometry.TerminalChargeBudget
public import Burning.ManySiteOrder

public section

namespace Burning.CappedTerminalSites

open Finset Set Metric MeasureTheory BGW.ContinuumTrees

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [Fintype I] [DecidableEq I] [Nontrivial I]
variable [MeasurableSpace X] [BorelSpace X]
variable {mark : I → X} {R : ℝ} (D : CappedTerminalSites mark R)

/-- The order on any selected terminal sites is obtained by appending their
charged detours to the connector and touring the resulting finite tree. -/
theorem exists_final_site_order_of_subset (h : TreeMetric X) {U : Set X}
    (hU : IsCompact U) (hF : indexedTreeSpan mark ⊆ U) (hfin : RealTree.lengthMeasure X U ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j)) {Δ k : ℝ}
    (hΔ : 0 < Δ) (hk : 0 < k)
    (hbudget : (RealTree.lengthMeasure X U).toReal ≤ (Fintype.card I : ℝ) * R + Δ)
    (chosen : Finset I) :
    let e := (Fintype.equivFin chosen).symm
    ∃ C : FinalSiteOrder (fun i => D.site (e i)) (fun i => 2 * D.charge h U (e i)) k,
      C.groups ≤ ⌈8 * Δ / k⌉₊ := by
  classical
  dsimp only
  let e := (Fintype.equivFin chosen).symm
  let site (i : Fin (Fintype.card chosen)) := D.site (e i)
  let charge (i : Fin (Fintype.card chosen)) := 2 * D.charge h U (e i)
  have hcharge (i : Fin (Fintype.card chosen)) : 0 ≤ charge i :=
    mul_nonneg (by norm_num) (D.charge_nonneg h hF hfin (e i))
  have hinj : Function.Injective site := by
    intro i j he
    by_contra hn
    have hne : (e i : I) ≠ (e j : I) := fun he => hn (e.injective (Subtype.ext he))
    have hp := D.site_distance_gt_deficits h hsep hne
    change D.site (e i) = D.site (e j) at he
    rw [he, dist_self] at hp
    linarith [D.stemLength_le (e i), D.stemLength_le (e j)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let a : Fin (m + 1) ≃ I := (finCongr hm.symm).trans (Fintype.equivFin I).symm
  let sample := D.site ∘ a
  have hSpan : span sample = D.connector := by
    ext x
    rw [show D.connector = indexedTreeSpan D.site from rfl, mem_indexedTreeSpan_iff]
    constructor
    · intro hx
      obtain ⟨i, j, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨a i, a j, hx⟩
    · rintro ⟨i, j, hx⟩
      exact mem_iUnion₂.mpr ⟨a.symm i, a.symm j, by simpa only [sample, Function.comp_apply,
        a.apply_symm_apply, RealTree.segment] using hx⟩
  have hSite (i : Fin (Fintype.card chosen)) : site i ∈ span sample := by
    rw [hSpan]
    exact indexedTreeSpan_mark_mem D.site _
  have hlen : spanLength sample + ∑ i, charge i ≤ 2 * Δ := by
    have hCert := D.connector_length_add_twice_charges_le h hU hF hfin hsep hbudget chosen
    have hnonneg : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
    rw [← hSpan, length_span h, ENNReal.toReal_ofReal hnonneg] at hCert
    have hsum : ∑ i, charge i = ∑ i ∈ chosen, 2 * D.charge h U i := by
      calc
        _ = ∑ i : chosen, 2 * D.charge h U i := e.sum_comp (fun i : chosen => 2 * D.charge h U i)
        _ = _ := by
          simpa only [Finset.attach_eq_univ] using (Finset.sum_attach chosen (fun i => 2 * D.charge h U i))
    rwa [hsum]
  exact exists_final_site_order_for_span h sample site hSite hinj charge hcharge hΔ hk hlen

end Burning.CappedTerminalSites
