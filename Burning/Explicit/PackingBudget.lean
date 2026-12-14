/-
The sharper geometric length and mark budgets used in §7.2 of V3.

The statements here supplement the released `ThresholdMarkBudget` interface;
no released declaration is changed.
-/
module

public import Burning.Geometry.ThresholdMarkBudget

@[expose] public section

namespace Burning.PackingBudget

universe u v w

open Set Metric MeasureTheory BGW.ContinuumTrees
open Burning.ThresholdMarkBudget Burning.ThresholdMarkExchange
open RealTree (segment)
open scoped ENNReal Classical

private theorem multi_occupancy_cost_le_off_hull_of_close_radii
    {inner cap off : ℝ} (t : ℕ) (ht : 2 ≤ t)
    (hinner : 0 ≤ inner) (hclose : 201 * cap ≤ 202 * inner)
    (hcost : (t : ℝ) * inner - cap ≤ off) :
    (t : ℝ) * inner / 2.01 ≤ off := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  norm_num only
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 201 / 100)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') hinner]


/-- The numerical rounding at the end of the §7.2 append budget, stated
without any packing-structure interface. -/
theorem append_card_lt_three_point_one_D0
    {N D0 : ℕ} {B Z Δ inner k : ℝ}
    (hk : 0 < k) (hZ : 0 ≤ Z) (hZB : B + Z ≤ Δ)
    (hΔ : Δ ≤ (203 / 200 : ℝ) * D0 * k)
    (hinner : (999 / 1000 : ℝ) * k < inner) (hD0 : 105 ≤ D0)
    (hcount : (N : ℝ) ≤ 1 + (2 * Δ + (101 / 100 : ℝ) * B + Z) / inner) :
    (N : ℝ) < (31 / 10 : ℝ) * D0 := by
  have hi : 0 < inner := (mul_pos (by norm_num) hk).trans hinner
  have hnum : 2 * Δ + (101 / 100 : ℝ) * B + Z ≤ (301 / 100 : ℝ) * Δ := by
    linarith
  have hbound : (N : ℝ) ≤ 1 + ((301 / 100 : ℝ) * Δ) / inner :=
    hcount.trans (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hnum hi.le))
  have hDreal : (105 : ℝ) ≤ D0 := by exact_mod_cast hD0
  have hc : 0 < (31 / 10 : ℝ) * D0 - 1 := by linarith
  have hΔmul := mul_le_mul_of_nonneg_left hΔ (by norm_num : (0 : ℝ) ≤ 301 / 100)
  have himul := mul_lt_mul_of_pos_left hinner hc
  have hDk : 0 ≤ ((D0 : ℝ) - 105) * k := mul_nonneg (by linarith) hk.le
  have hprod : (301 / 100 : ℝ) * Δ < ((31 / 10 : ℝ) * D0 - 1) * inner := by
    nlinarith
  have hfrac := (div_lt_iff₀ hi).mpr hprod
  linarith

namespace CappedTerminalSites

variable {X : Type u} [MetricSpace X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable {oldMark : ι → X} {oldCap : ℝ}
variable (d : Burning.CappedTerminalSites oldMark oldCap)

/-- With radii close enough for `201 * oldCap ≤ 202 * inner`, a private
tree with at least two occupants pays `j * inner / 2.01` off the old hull. -/
theorem multi_occupancy_off_hull_cost_of_close_radii
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X}
    {inner : ℝ} (hinner : 0 < inner) (hclose : 201 * oldCap ≤ 202 * inner)
    (hsep : ∀ a b, a ≠ b → 2 * inner < dist (mark a) (mark b))
    (hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (i : ι) (occupants : Finset κ)
    (hocc : ∀ j, j ∈ occupants ↔ mark j ∈ d.privateTree tree ambient i)
    (ht : 2 ≤ occupants.card) :
    (occupants.card : ℝ) * inner / 2.01 ≤
      (RealTree.lengthMeasure X (d.privateTree tree ambient i \ indexedTreeSpan oldMark)).toReal := by
  let _ : Nonempty ↥occupants := Fintype.card_pos_iff.mp (by
    simp only [Fintype.card_coe]
    omega)
  let _ : Nontrivial ↥occupants := Fintype.one_lt_card_iff_nontrivial.mp (by
    simp only [Fintype.card_coe]
    omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ↥occupants
  have hpack := card_mul_lt_hullLength tree (fun j : ↥occupants => mark j.val) hinner
    (fun a b hab => hsep a.val b.val (fun h => hab (Subtype.ext h))) hab
  have hlen := Burning.ThresholdMarkBudget.CappedTerminalSites.hullLength_occupants_le_off_add_cap
    d tree hT hF hfinite hconv i occupants hocc
  apply multi_occupancy_cost_le_off_hull_of_close_radii occupants.card ht hinner.le hclose
  simp only [Fintype.card_coe] at hpack ⊢
  linarith

/-- The central connector with its direct grafts has length at most
`2 * Δ - B`, where `B` is the length outside the old marked hull. -/
theorem connectorWithGrafts_length_le_two_delta_sub_off
    [Nontrivial ι]
    (tree : TreeMetric X) {ambient : Set X} (hT : IsCompact ambient)
    (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hsep : ∀ i j, i ≠ j → 2 * oldCap < dist (oldMark i) (oldMark j))
    {Δ : ℝ} (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤
      (Fintype.card ι : ℝ) * oldCap + Δ) :
    (RealTree.lengthMeasure X (d.connectorWithGrafts tree ambient)).toReal ≤
      2 * Δ - ((RealTree.lengthMeasure X ambient).toReal -
        (RealTree.lengthMeasure X (indexedTreeSpan oldMark)).toReal) := by
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ ambient).toReal - (μ F).toReal
  have hlen := d.terminal_sites_length_budget tree hF hfinite hsep hbudget
  have hambient := d.ambient_length_add_privateTrees tree hT hF hfinite hsep
  have hFlen := d.connector_length_add_stems tree hsep
  have hsum := d.sum_privateTree_off_length_le tree hT hF hfinite hsep
  have hsum0 : 0 ≤ ∑ i, ((μ (d.privateTree tree ambient i)).toReal - d.stemLength i) := by
    apply Finset.sum_nonneg
    intro i _
    rw [← d.privateTree_off_length tree hF hfinite i]
    exact ENNReal.toReal_nonneg
  have hKb := hlen.2.2.2
  change (μ d.connector).toReal + 2 * B ≤ 2 * Δ at hKb
  have hC : (μ (d.connectorWithGrafts tree ambient)).toReal ≤ (μ d.connector).toReal + B := by
    change (∑ i, ((μ (d.privateTree tree ambient i)).toReal - d.stemLength i)) ≤ B at hsum
    rw [Finset.sum_sub_distrib] at hsum hsum0
    linarith
  change (μ (d.connectorWithGrafts tree ambient)).toReal ≤ 2 * Δ - B
  linarith

end CappedTerminalSites

/-- On the same old terminal-site decomposition, the new private and central
marks and the old marks internal to the old hull satisfy the combined §7.2
budget.  Here `B` is the off-hull length and `Z` is the total stem deficit. -/
theorem new_private_central_old_internal_budget_of_close_radii
    {X : Type u} [MetricSpace X]
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {κ : Type w} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    {oldMark : ι → X} {oldCap : ℝ} (d : Burning.CappedTerminalSites oldMark oldCap)
    (tree : TreeMetric X) {ambient : Set X} {mark : κ → X} {inner Δ : ℝ}
    (hT : IsCompact ambient) (hF : indexedTreeSpan oldMark ⊆ ambient)
    (hfinite : RealTree.lengthMeasure X ambient ≠ ⊤)
    (hconv : ∀ a ∈ ambient, ∀ b ∈ ambient, segment a b ⊆ ambient)
    (hsepOld : Separated (2 * oldCap) oldMark)
    (hsep : Separated (2 * inner) mark) (hmark : ∀ k, mark k ∈ ambient)
    (hinner : 0 < inner) (hcap : 0 < oldCap)
    (hclose : 201 * oldCap ≤ 202 * inner) (hinnerCap : inner ≤ oldCap)
    (hheight : ∀ j i, mark j ∈ d.privateTree tree ambient i →
      dist (mark j) (d.site i) ≤ d.stemLength i)
    (hmax : ∀ j i, Separated (2 * inner) (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) ≤ hullLength mark)
    (htie : ∀ j i, Separated (2 * inner) (Function.update mark j (oldMark i)) →
      hullLength (Function.update mark j (oldMark i)) = hullLength mark →
      intersectionCard (Function.update mark j (oldMark i)) oldMark ≤ intersectionCard mark oldMark)
    (hbudget : (RealTree.lengthMeasure X ambient).toReal ≤
      (Fintype.card ι : ℝ) * oldCap + Δ) :
    let newMarks := Finset.univ.filter fun j => mark j ∉ Set.range oldMark
    let privateNew := newMarks.filter fun j => ∃ i, mark j ∈ d.privateTree tree ambient i
    let central := newMarks.filter fun j => ¬ ∃ i, mark j ∈ d.privateTree tree ambient i
    let oldInternal := Finset.univ.filter fun i => oldMark i ∉ leaves (indexedTreeSpan oldMark)
    let B := (RealTree.lengthMeasure X ambient).toReal -
      (RealTree.lengthMeasure X (indexedTreeSpan oldMark)).toReal
    let Z := ∑ i, (oldCap - d.stemLength i)
    (privateNew.card : ℝ) ≤ (201 / 100 : ℝ) * B / inner ∧
      (central.card : ℝ) ≤ 1 + (2 * Δ - B) / inner ∧
      (oldInternal.card : ℝ) ≤ Z / oldCap ∧
      (newMarks.card : ℝ) ≤ 1 + (2 * Δ + (101 / 100 : ℝ) * B) / inner ∧
      (newMarks.card : ℝ) + (oldInternal.card : ℝ) ≤
        1 + (2 * Δ + (101 / 100 : ℝ) * B + Z) / inner := by
  classical
  let occupants (i : ι) := Finset.univ.filter fun j => mark j ∈ d.privateTree tree ambient i
  let multi := Finset.univ.filter fun i => 2 ≤ (occupants i).card
  let newMarks := Finset.univ.filter fun j => mark j ∉ Set.range oldMark
  let privateNew := newMarks.filter fun j => ∃ i, mark j ∈ d.privateTree tree ambient i
  let central := newMarks.filter fun j => ¬ ∃ i, mark j ∈ d.privateTree tree ambient i
  let oldInternal := Finset.univ.filter fun i => oldMark i ∉ leaves (indexedTreeSpan oldMark)
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan oldMark
  let B := (μ ambient).toReal - (μ F).toReal
  let Z := ∑ i, (oldCap - d.stemLength i)
  have hsingle (i : ι) (j : κ) (hj : mark j ∈ d.privateTree tree ambient i)
      (honly : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i) : mark j = oldMark i := by
    apply ThresholdMarkExchange.CappedTerminalSites.eq_oldMark_of_singleton d tree hF hsepOld hsep
      (by positivity) hmark hj (hheight j i hj) honly
    · exact CappedTerminalSites.hullLength_le_update_oldMark d tree hF hsepOld hmark hconv hj
        (hheight j i hj) honly
    · exact hmax j i
    · exact htie j i
  have hpSub : privateNew ⊆ multi.biUnion occupants := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjNew : mark j ∉ Set.range oldMark := (Finset.mem_filter.mp hj'.1).2
    obtain ⟨i, hi⟩ := hj'.2
    have hjo : j ∈ occupants i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hmulti : i ∈ multi := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      have hle : (occupants i).card ≤ 1 := by
        simp only [occupants] at hn ⊢
        omega
      have honly : ∀ k, k ≠ j → mark k ∉ d.privateTree tree ambient i := by
        intro k hkj hk
        have hko : k ∈ occupants i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        exact hkj (Finset.card_le_one.mp hle k hko j hjo)
      exact hjNew ⟨i, (hsingle i j hi honly).symm ▸ rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hmulti, hjo⟩
  have hpCard : privateNew.card ≤ ∑ i ∈ multi, (occupants i).card :=
    (Finset.card_le_card hpSub).trans Finset.card_biUnion_le
  have hoff (i : ι) : (μ (d.privateTree tree ambient i \ F)).toReal =
      (μ (d.privateTree tree ambient i)).toReal - d.stemLength i :=
    d.privateTree_off_length tree hF hfinite i
  have hoffSum : (∑ i, (μ (d.privateTree tree ambient i \ F)).toReal) ≤ B := by
    have hs := d.sum_privateTree_off_length_le tree hT hF hfinite hsepOld
    simpa only [hoff, B, F, μ] using hs
  have hmultiCost : (∑ i ∈ multi, (occupants i).card : ℝ) * inner / 2.01 ≤ B := by
    calc
      _ = ∑ i ∈ multi, ((occupants i).card : ℝ) * inner / 2.01 := by
        rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ i ∈ multi, (μ (d.privateTree tree ambient i \ F)).toReal := by
        apply Finset.sum_le_sum
        intro i hi
        have him : 2 ≤ (occupants i).card := (Finset.mem_filter.mp hi).2
        exact CappedTerminalSites.multi_occupancy_off_hull_cost_of_close_radii d tree hinner hclose
          hsep hT hF hfinite hconv i (occupants i)
          (fun j => by simp only [occupants, Finset.mem_filter, Finset.mem_univ, true_and]) him
      _ ≤ ∑ i, (μ (d.privateTree tree ambient i \ F)).toReal := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact ENNReal.toReal_nonneg
      _ ≤ B := hoffSum
  have hB0 : 0 ≤ B := sub_nonneg.mpr (ENNReal.toReal_mono hfinite (measure_mono hF))
  have hcentralLength : (μ (d.connectorWithGrafts tree ambient)).toReal ≤ 2 * Δ - B := by
    simpa only [B, F, μ] using
      CappedTerminalSites.connectorWithGrafts_length_le_two_delta_sub_off d tree hT hF hfinite
        hsepOld hbudget
  have hcentralCost : 0 ≤ 2 * Δ - B := ENNReal.toReal_nonneg.trans hcentralLength
  have hpReal : (privateNew.card : ℝ) ≤ (201 / 100 : ℝ) * B / inner := by
    have hp : (privateNew.card : ℝ) ≤ ∑ i ∈ multi, ((occupants i).card : ℝ) := by
      exact_mod_cast hpCard
    have hmul := mul_le_mul_of_nonneg_right hp hinner.le
    have hcost := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2.01)).mp hmultiCost
    apply (le_div_iff₀ hinner).mpr
    nlinarith
  have hcentralHull : (central.card : ℝ) ≤ 1 + (2 * Δ - B) / inner := by
    by_cases he : central.Nonempty
    · let _ : Nonempty ↥central := Finset.nonempty_coe_sort.mpr he
      let cm := fun j : ↥central => mark j.val
      have hcm (j : ↥central) : cm j ∈ d.connectorWithGrafts tree ambient := by
        by_contra hn
        have hz := hmark j.val
        rw [d.ambient_eq_connectorWithGrafts_union_privateTrees (ambient := ambient) tree hsepOld] at hz
        rcases hz with hz | hz
        · exact hn hz
        · exact (Finset.mem_filter.mp j.property).2 (Set.mem_iUnion.mp hz)
      have hsub : indexedTreeSpan cm ⊆ d.connectorWithGrafts tree ambient := by
        intro q hq
        obtain ⟨a, b, hab⟩ := (mem_indexedTreeSpan_iff _ _).mp hq
        exact d.connectorWithGrafts_convex tree hconv _ (hcm a) _ (hcm b) hab
      have hlen : hullLength cm ≤ 2 * Δ - B := by
        have hfinC : μ (d.connectorWithGrafts tree ambient) ≠ ⊤ :=
          ne_top_of_le_ne_top hfinite (measure_mono fun _ h => h.1)
        exact (ENNReal.toReal_mono hfinC (measure_mono hsub)).trans hcentralLength
      let first : ↥central := Classical.choice (inferInstance : Nonempty ↥central)
      have htour := card_sub_one_mul_le_hullLength tree cm first hinner
        (fun a b hab => hsep a.val b.val (fun h => hab (Subtype.ext h)))
      have hc : ((central.card : ℝ) - 1) * inner ≤ 2 * Δ - B := by
        simpa only [Fintype.card_coe, cm] using htour.trans hlen
      have hd : (central.card : ℝ) - 1 ≤ (2 * Δ - B) / inner := (le_div_iff₀ hinner).mpr hc
      linarith
    · simp only [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg zero_le_one (div_nonneg hcentralCost hinner.le)
  have hzero (i : ι) (hi : i ∈ oldInternal) : d.stemLength i = 0 :=
    (d.stem_zero_iff_internal tree hcap hsepOld i).mpr (Finset.mem_filter.mp hi).2
  have heq : ∑ i ∈ oldInternal, (oldCap - d.stemLength i) = (oldInternal.card : ℝ) * oldCap := by
    simp only [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by rw [hzero i hi, sub_zero]
  have hiCost : (oldInternal.card : ℝ) * oldCap ≤ Z := by
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sub_nonneg.mpr (d.stemLength_le i))
  have hiReal : (oldInternal.card : ℝ) ≤ Z / oldCap := (le_div_iff₀ hcap).mpr hiCost
  have hpartition : privateNew.card + central.card = newMarks.card :=
    Finset.card_filter_add_card_filter_not (s := newMarks)
      (fun j => ∃ i, mark j ∈ d.privateTree tree ambient i)
  have hp : (privateNew.card : ℝ) + central.card = newMarks.card := by exact_mod_cast hpartition
  have hnew : (newMarks.card : ℝ) ≤ 1 + (2 * Δ + (101 / 100 : ℝ) * B) / inner := by
    rw [← hp]
    calc
      _ ≤ (201 / 100 : ℝ) * B / inner + (1 + (2 * Δ - B) / inner) :=
        add_le_add hpReal hcentralHull
      _ = _ := by ring
  refine ⟨hpReal, hcentralHull, hiReal, hnew, ?_⟩
  have hiInner : (oldInternal.card : ℝ) ≤ Z / inner := by
    apply (le_div_iff₀ hinner).mpr
    have hm := mul_le_mul_of_nonneg_left hinnerCap (Nat.cast_nonneg oldInternal.card)
    nlinarith
  calc
    _ ≤ (1 + (2 * Δ + (101 / 100 : ℝ) * B) / inner) + Z / inner := add_le_add hnew hiInner
    _ = _ := by ring

end Burning.PackingBudget
