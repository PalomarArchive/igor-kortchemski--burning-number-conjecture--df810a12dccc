module

public import Burning.Geometry.ChargedSiteGroups
public import Burning.Widths
public import Burning.Geometry.PendantFourPoint
public import Burning.Geometry.PendantGeodesics

public section

namespace Burning

open Finset Set Metric

variable {X : Type*} [MetricSpace X]

/-- The nonleaders are enumerated by increasing residual cost, while every
site appears as either the leader or a nonleader of one group. -/
structure FinalSiteOrder {n : ℕ} (site : Fin n → X) (charge : Fin n → ℝ) (k : ℝ) where
  groups : ℕ
  remaining : ℕ
  count : groups + remaining = n
  leader : Fin groups → Fin n
  other : Fin remaining → Fin n
  leaderOf : Fin remaining → Fin groups
  complete : ∀ i, i ∈ Set.range leader ∨ i ∈ Set.range other
  cost_le : ∀ j, dist (site (leader (leaderOf j))) (site (other j)) + charge (other j) ≤
    k * ((j.val : ℝ) + groups) / n

/-- Orient the groups at their leaders and sort the nonleaders by their
actual cost. The floor estimate pays for grouping separately. -/
theorem exists_final_site_order {n G : ℕ} (site : Fin n → X) (charge : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ charge i) {k : ℝ} (hk : 0 < k) (group : Fin n → Fin G)
    (horder : ∀ g : NonemptyTourGroups group,
      let _ : Nonempty (TourGroup group g) := tourGroup_nonempty g
      ∃ order : Fin (Fintype.card (TourGroup group g)) ≃ TourGroup group g,
        ∀ j, j ≠ 0 →
          dist (site (order 0)) (site (order j)) + charge (order 0) + charge (order j) ≤
            (j.val : ℝ) * (k / Fintype.card (TourGroup group g))) :
    ∃ C : FinalSiteOrder site charge k, C.groups = Fintype.card (NonemptyTourGroups group) := by
  classical
  let S := NonemptyTourGroups group
  let F (g : S) := TourGroup group g
  let v (g : S) := Fintype.card (F g)
  have hv (g : S) : 0 < v g := Fintype.card_pos_iff.mpr (tourGroup_nonempty g)
  have tailPos (g : S) : v g - 1 + 1 = v g := Nat.sub_add_cancel (hv g)
  have enumerate (g : S) : ∃ order : Fin (v g) ≃ F g,
      ∀ j, j.val ≠ 0 → dist (site (order ⟨0, hv g⟩)) (site (order j)) +
        charge (order ⟨0, hv g⟩) + charge (order j) ≤ (j.val : ℝ) * (k / v g) := by
    let : Nonempty (F g) := tourGroup_nonempty g
    obtain ⟨order, horder'⟩ := horder g
    exact ⟨order, fun j hj => horder' j (fun he => hj (congrArg Fin.val he))⟩
  choose order ho using enumerate
  let zero (g : S) : Fin (v g) := ⟨0, hv g⟩
  let first (g : S) : Fin n := order g (zero g)
  let tailIndex (g : S) (i : Fin (v g - 1)) : Fin (v g) := Fin.cast (tailPos g) i.succ
  let J := Σ g : S, Fin (v g - 1)
  let next (j : J) : Fin n := order j.1 (tailIndex j.1 j.2)
  let cost (j : J) : ℝ := dist (site (first j.1)) (site (next j)) + charge (next j)
  have hcost (g : S) (j : Fin (v g - 1)) : cost ⟨g, j⟩ ≤ ((j.val : ℝ) + 1) * k / v g := by
    have hb := ho g (tailIndex g j) (by change j.val + 1 ≠ 0; omega)
    have hi : ((tailIndex g j).val : ℝ) = (j.val : ℝ) + 1 := by
      change ((j.val + 1 : ℕ) : ℝ) = _
      norm_num
    rw [hi] at hb
    change dist (site (first g)) (site (next ⟨g, j⟩)) + charge (first g) +
      charge (next ⟨g, j⟩) ≤ ((j.val : ℝ) + 1) * (k / v g) at hb
    have he := hc (first g)
    change dist (site (first g)) (site (next ⟨g, j⟩)) + charge (next ⟨g, j⟩) ≤ _
    rw [mul_div_assoc]
    linarith
  let bundle : (Σ g : S, F g) ≃ Fin n := {
    toFun j := j.2.val
    invFun i := ⟨⟨group i, ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩
    left_inv := by
      rintro ⟨⟨g, hg⟩, ⟨j, hj⟩⟩
      change group j = g at hj
      subst g
      rfl
    right_inv := fun _ => rfl }
  have hsum : ∑ g, v g = n := by
    simpa only [v, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr bundle
  have hsplit : Fintype.card S + Fintype.card J = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change Fintype.card S + (∑ g, (v g - 1)) = n
    calc
      _ = ∑ g, (1 + (v g - 1)) := by simp [Finset.sum_add_distrib]
      _ = ∑ g, v g := Finset.sum_congr rfl fun g _ => by have := hv g; omega
      _ = n := hsum
  let base : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let sorted : Fin (Fintype.card J) ≃ J := (Tuple.sort (cost ∘ base)).trans base
  have hmono : Monotone (cost ∘ sorted) := Tuple.monotone_sort (cost ∘ base)
  let G := Fintype.card S
  let label : Fin G ≃ S := (Fintype.equivFin S).symm
  refine ⟨⟨G, Fintype.card J, hsplit, first ∘ label, next ∘ sorted,
    fun j => label.symm (sorted j).1, ?_, ?_⟩, rfl⟩
  · intro i
    let j := bundle.symm i
    let a := (order j.1).symm j.2
    by_cases hz : a.val = 0
    · left
      refine ⟨label.symm j.1, ?_⟩
      change first (label (label.symm j.1)) = i
      rw [label.apply_symm_apply]
      have ha : zero j.1 = a := Fin.ext hz.symm
      change (order j.1 (zero j.1) : Fin n) = i
      rw [ha, (order j.1).apply_symm_apply]
      exact bundle.apply_symm_apply i
    · right
      let a' : Fin (v j.1 - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
      refine ⟨sorted.symm ⟨j.1, a'⟩, ?_⟩
      change next (sorted (sorted.symm ⟨j.1, a'⟩)) = i
      rw [sorted.apply_symm_apply]
      have ha : tailIndex j.1 a' = a := Fin.ext (by change a.val - 1 + 1 = a.val; omega)
      change (order j.1 (tailIndex j.1 a') : Fin n) = i
      rw [ha, (order j.1).apply_symm_apply]
      exact bundle.apply_symm_apply i
  · intro j
    have hb := ordered_group_cost_le v hv hk cost hcost sorted hmono j
    change dist (site (first (label (label.symm (sorted j).1)))) (site (next (sorted j))) +
        charge (next (sorted j)) ≤ _
    rw [label.apply_symm_apply]
    change cost (sorted j) ≤ _
    simpa only [← Nat.cast_sum, hsum, G] using hb

/-- The selected sites with their charged detours admit the final order
whenever the embedded connector and detours have length at most `2Δ`. -/
theorem exists_final_site_order_for_span [CompactSpace X] {n m : ℕ} (h : TreeMetric X)
    (sample : Fin (m + 1) → X) (site : Fin n → X) (hsite : ∀ i, site i ∈ span sample)
    (hinj : Function.Injective site) (charge : Fin n → ℝ) (hc : ∀ i, 0 ≤ charge i)
    {Δ k : ℝ} (hΔ : 0 < Δ) (hk : 0 < k)
    (hlen : spanLength sample + ∑ i, charge i ≤ 2 * Δ) :
    ∃ C : FinalSiteOrder site charge k, C.groups ≤ ⌈8 * Δ / k⌉₊ := by
  let Y := PendantExtension.Carrier site charge
  let : MetricSpace Y := PendantExtension.metricSpace site charge
  let : CompactSpace Y := PendantExtension.compactSpace site charge
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have tree : TreeMetric Y := ⟨PendantExtension.fourPoint h.1 site charge,
    PendantExtension.hasMidpoints site charge (fun a b => (((treeMetric_iff X).mp h) a b).1)⟩
  obtain ⟨group, hnum, horder⟩ := PendantExtension.exists_ordered_charged_groups h sample site hsite
    hinj charge hc tree hΔ hk hlen
  obtain ⟨C, hC⟩ := exists_final_site_order site charge hc hk group horder
  exact ⟨C, hC ▸ hnum⟩

end Burning
