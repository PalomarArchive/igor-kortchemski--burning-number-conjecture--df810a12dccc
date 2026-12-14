module

public import Burning.Geometry.ChargedBalancedCut

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The indices of the marks in a specified open tree direction. -/
@[expose] noncomputable def directionMarkFinset {q : ℕ} (mark : Fin q → X) (o a : X) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i => mark i ∈ openTreeDirection o a

/-- The excess of one open tree direction and the marks within it. -/
@[expose] noncomputable def chargedDirectionExcess {q : ℕ} (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ) (o a : X) : ℝ :=
  (RealTree.lengthMeasure X (indexedTreeSpan mark ∩ openTreeDirection o a)).toReal
    - ((directionMarkFinset mark o a).card : ℝ) * R + ∑ i ∈ directionMarkFinset mark o a, b i

private noncomputable def directionEquiv {q : ℕ} (A : Finset (Fin q)) :
    Fin Aᶜ.card ⊕ Fin A.card ≃ Fin q :=
  let f : (Aᶜ : Finset (Fin q)) ⊕ A ≃ Fin q := (Equiv.sumCongr
    (Equiv.subtypeEquivRight (fun i => (Finset.mem_compl (s := A) (a := i))))
    (Equiv.subtypeEquivRight (fun _ => not_not.symm))).trans (Equiv.sumCompl (fun i => i ∉ A))
  (Equiv.sumCongr (Aᶜ : Finset (Fin q)).equivFin.symm A.equivFin.symm).trans f

private theorem directionEquiv_inl {q : ℕ} (A : Finset (Fin q)) (i : Fin Aᶜ.card) :
    directionEquiv A (.inl i) = ((Aᶜ : Finset (Fin q)).equivFin.symm i).val := rfl

private theorem directionEquiv_inr {q : ℕ} (A : Finset (Fin q)) (i : Fin A.card) :
    directionEquiv A (.inr i) = (A.equivFin.symm i).val := rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem not_mem_direction_of_opposite {o x a : X} (h : o ∈ segment a x) :
    x ∉ openTreeDirection o a := by
  intro hx
  change 0 < gromovProduct o a x at hx
  rw [gromovProduct_eq] at hx
  linarith only [hx, mem_segment_iff.mp h, dist_comm a o]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem indexedTreeSpan_direction_compl {q : ℕ} (tree : TreeMetric X)
    (mark : Fin q → X) (o a : X) (hout : ∀ i, mark i ∉ openTreeDirection o a) :
    indexedTreeSpan mark ⊆ (openTreeDirection o a)ᶜ := by
  intro z hz hzD
  have hn : z ≠ o := fun h => root_notMem_treeDirection o a (h ▸ hzD)
  obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff _ _).mp hz
  have hnot (k : Fin q) (h : z ∈ segment o (mark k)) : False := by
    have hk : mark k ≠ o := by
      intro he
      rw [he] at h
      rw [mem_segment_iff, dist_self] at h
      exact hn (dist_eq_zero.mp (by linarith [dist_nonneg (x := o) (y := z), dist_nonneg (x := z) (y := o)]))
    apply hout k
    rw [treeDirection_eq_of_mem tree.1 hzD, ← openTreeDirection_eq_of_mem_segment tree.1 h hn]
    exact mem_own_treeDirection hk
  exact (CappedTerminalSites.segment_mem_from_root_to_one_side tree.1 (root := o) hz).elim (hnot i) (hnot j)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem indexedTreeSpan_eq_root_segments {q : ℕ} (tree : TreeMetric X)
    (mark : Fin q → X) {o : X} (ho : o ∈ indexedTreeSpan mark) :
    indexedTreeSpan mark = ⋃ i, segment o (mark i) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    rcases CappedTerminalSites.segment_mem_from_root_to_one_side tree.1 (root := o) hx with h | h
    · exact mem_iUnion_of_mem i h
    · exact mem_iUnion_of_mem j h
  · exact iUnion_subset fun i => indexedTreeSpan_convex tree mark _ ho _ (indexedTreeSpan_mark_mem mark i)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem span_cons_eq_root_segments {q : ℕ} (tree : TreeMetric X) (mark : Fin q → X)
    (o : X) : span (Fin.cons o mark) = {o} ∪ ⋃ i, segment o (mark i) := by
  let sample : Fin (q + 1) → X := Fin.cons o mark
  have ho : o ∈ indexedTreeSpan sample := indexedTreeSpan_mark_mem sample 0
  rw [← indexedTreeSpan_eq_span, indexedTreeSpan_eq_root_segments tree sample ho]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro hi
      change x ∈ segment o o at hi
      have h := mem_segment_iff.mp hi
      rw [dist_self] at h
      exact Or.inl (mem_singleton_iff.mpr (dist_eq_zero.mp (by
        linarith [dist_nonneg (x := o) (y := x), dist_nonneg (x := x) (y := o)])))
    · exact fun hi => Or.inr (mem_iUnion_of_mem _ hi)
  · rintro (hx | hx)
    · rw [mem_singleton_iff.mp hx]
      exact mem_iUnion_of_mem 0 (RealTree.left_mem_segment _ _)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem i.succ hi

/-- Splitting a finite hull at a root away from its marks distributes its
weighted excess among the finitely many occupied directions. At least one
direction with a mark meets the threshold for its number of marks. -/
theorem exists_charged_direction_of_excess {q : ℕ} (tree : TreeMetric X) (hq : 0 < q)
    (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) {o : X}
    (hNe : ∀ i, mark i ≠ o)
    (hExcess : (q : ℝ) / 2 ≤ chargedHullExcess mark R b) :
    ∃ i : Fin q, ((directionMarkFinset mark o (mark i)).card : ℝ) / 2 ≤
      chargedDirectionExcess mark R b o (mark i) := by
  classical
  let F := indexedTreeSpan mark
  let μ := RealTree.lengthMeasure X
  let D (i : Fin q) := openTreeDirection o (mark i)
  let branches := Finset.univ.image D
  let idx (U : Set X) := Finset.univ.filter fun i => D i = U
  let cost (U : Set X) := (μ (F ∩ U)).toReal - ((idx U).card : ℝ) * R + ∑ i ∈ idx U, b i
  have hIdx (i : Fin q) : idx (D i) = directionMarkFinset mark o (mark i) := by
    ext j
    simp only [idx, directionMarkFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => (treeDirection_eq_of_mem tree.1 h).symm⟩
    change mark j ∈ D i
    rw [← h]
    exact mem_own_treeDirection (hNe j)
  have hBranchCost (i : Fin q) : cost (D i) = chargedDirectionExcess mark R b o (mark i) := by
    dsimp only [cost, chargedDirectionExcess]
    rw [hIdx]
  have hUnion : (⋃ U ∈ branches, F ∩ U) = F \ {o} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨U, hU, hxF, hxU⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
      refine ⟨hxF, fun h => root_notMem_treeDirection o (mark i) ?_⟩
      change x ∈ D i at hxU
      rwa [h] at hxU
    · rintro ⟨hxF, hne⟩
      obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hxF
      have hbranch (k : Fin q) (hk : x ∈ segment o (mark k)) :
          ∃ U ∈ branches, x ∈ F ∧ x ∈ U := by
        refine ⟨D k, Finset.mem_image_of_mem _ (Finset.mem_univ _), hxF, ?_⟩
        change x ∈ openTreeDirection o (mark k)
        rw [openTreeDirection_eq_of_mem_segment tree.1 hk hne]
        exact mem_own_treeDirection hne
      obtain ⟨U, hU, hF, hxU⟩ := (CappedTerminalSites.segment_mem_from_root_to_one_side tree.1
        (root := o) hx).elim (hbranch i) (hbranch j)
      exact ⟨U, hU, hF, hxU⟩
  have hDis : (↑branches : Set (Set X)).PairwiseDisjoint (fun U => F ∩ U) := by
    intro U hU V hV hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hV
    exact (treeDirection_disjoint_of_ne tree.1 hne).mono inter_subset_right inter_subset_right
  have hMeas (U : Set X) (hU : U ∈ branches) : MeasurableSet (F ∩ U) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet.inter
      (isOpen_treeDirection _ _).measurableSet
  have hNull : μ (F \ (F \ {o})) = 0 := by
    apply measure_mono_null (μ := μ) ?_ (skeletal_length_singleton tree o)
    rintro x ⟨hxF, hx'⟩
    by_contra h
    exact hx' ⟨hxF, h⟩
  have hTotalLen : (∑ U ∈ branches, (μ (F ∩ U)).toReal) = (μ F).toReal := by
    rw [← ENNReal.toReal_sum (fun U _ =>
      ne_top_of_le_ne_top (indexedTreeSpan_lengthMeasure_ne_top tree mark) (measure_mono inter_subset_left)),
      ← measure_biUnion_finset hDis hMeas, hUnion, measure_eq_measure_of_null_sdiff sdiff_subset hNull]
  have hCount : (∑ U ∈ branches, (idx U).card) = q := by
    simpa [idx, branches] using (Finset.card_eq_sum_card_image D Finset.univ).symm
  have hCount' : (∑ U ∈ branches, ((idx U).card : ℝ)) = q := by exact_mod_cast hCount
  have hCharge : (∑ U ∈ branches, ∑ i ∈ idx U, b i) = ∑ i, b i := by
    apply Finset.sum_fiberwise_of_maps_to
    intro i hi
    exact Finset.mem_image_of_mem _ hi
  have hCost : (∑ U ∈ branches, cost U) = chargedHullExcess mark R b := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hTotalLen,
      hCount', hCharge, chargedHullExcess, F, μ]
  by_contra! hBad
  have hStrict (U : Set X) (hU : U ∈ branches) : cost U < ((idx U).card : ℝ) / 2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    rw [hBranchCost, hIdx]
    exact hBad i
  have hb : (D ⟨0, hq⟩) ∈ branches := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hlt := Finset.sum_lt_sum (fun U hU => (hStrict U hU).le)
    ⟨D ⟨0, hq⟩, hb, hStrict _ hb⟩
  rw [hCost, ← Finset.sum_div, hCount'] at hlt
  exact (not_lt_of_ge hExcess) hlt

omit [MeasurableSpace X] [BorelSpace X] in
/-- Each open direction based at the gate of an older direction contains either
only some of the older marks, or the marks on the opposite side. In particular
a direction containing an old mark contains no opposite mark and omits at
least one other old mark. -/
theorem exists_outward_gate_partition {q m : ℕ} (tree : TreeMetric X) (hm : 2 ≤ m)
    (mark : Fin q → X) (e : Fin m ⊕ Fin m ≃ Fin q) (o : X)
    (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hInjective : Function.Injective mark)
    (hCross : ∀ i j, dist (mark (e (.inl i))) (mark (e (.inr j))) =
      dist (mark (e (.inl i))) o + dist o (mark (e (.inr j)))) :
    ∃ p ∈ indexedTreeSpan (fun i => mark (e (.inl i))),
      (∀ i, mark (e (.inl i)) ≠ p) ∧
      ∀ c, (∃ i, mark (e (.inl i)) ∈ openTreeDirection p c) →
        (∀ j, mark (e (.inr j)) ∉ openTreeDirection p c) ∧
        ∃ i, mark (e (.inl i)) ∉ openTreeDirection p c := by
  let L (i : Fin m) := mark (e (.inl i))
  let M (i : Fin m) := mark (e (.inr i))
  let i₀ : Fin m := ⟨0, by omega⟩
  let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨p, ⟨hp, hGate⟩, _⟩ := exists_unique_gate tree (indexedTreeSpan_isCompact tree L)
    ⟨L i₀, indexedTreeSpan_mark_mem L i₀⟩ (indexedTreeSpan_convex tree L) o
  have hBetween (i j : Fin m) : p ∈ segment (L i) (M j) := by
    have h := hGate _ (indexedTreeSpan_mark_mem L i)
    have hc : dist (L i) (M j) = dist (L i) o + dist o (M j) := hCross i j
    apply mem_segment_iff.mpr (le_antisymm ?_ (dist_triangle _ _ _))
    linarith only [dist_triangle p o (M j), h, hc, dist_comm p o, dist_comm (L i) o,
      dist_comm (L i) p]
  have hMarkNe (i : Fin m) : L i ≠ p := by
    intro he
    obtain ⟨k, hk⟩ := exists_ne i
    have hmem : L i ∈ segment (L k) (M i₀) := by
      rw [he]
      exact hBetween k i₀
    have h := (hLeaf (e (.inl i))).2 _ (indexedTreeSpan_mark_mem mark (e (.inl k)))
      _ (indexedTreeSpan_mark_mem mark (e (.inr i₀))) (mem_segment_iff.mp hmem)
    rcases h with hkEq | hiEq
    · exact hk (Sum.inl.inj (e.injective (hInjective hkEq.symm)))
    · exact Sum.inl_ne_inr (e.injective (hInjective hiEq))
  refine ⟨p, hp, hMarkNe, fun c ⟨i, hi⟩ => ⟨fun j hj => ?_, ?_⟩⟩
  · have hdir := treeDirection_eq_of_mem tree.1 hi
    rw [hdir] at hj
    exact not_mem_direction_of_opposite (hBetween i j) hj
  · by_contra! hAll
    obtain ⟨i, j, hp⟩ := (mem_indexedTreeSpan_iff L p).mp hp
    exact root_notMem_treeDirection p c (segment_subset_treeDirection tree.1 (hAll i) (hAll j) hp)

/-- A surplus direction with strictly fewer than half of the marks can
be pruned. The unrooted hull of the other marks retains its own budget. -/
theorem charged_branchSplit_of_surplus_direction {q : ℕ} (tree : TreeMetric X)
    {mark : Fin q → X} {R : ℝ} {b : Fin q → ℝ} {o a : X}
    (hq : 3 ≤ q) (hNonempty : 0 < (directionMarkFinset mark o a).card)
    (hSmall : 2 * (directionMarkFinset mark o a).card < q)
    (hExcess : chargedHullExcess mark R b ≤ q / 2)
    (hSurplus : ((directionMarkFinset mark o a).card : ℝ) / 2 ≤ chargedDirectionExcess mark R b o a) :
    ChargedBranchSplit mark R b := by
  classical
  let F := indexedTreeSpan mark
  let μ := RealTree.lengthMeasure X
  let D := openTreeDirection o a
  let A := directionMarkFinset mark o a
  let B : Finset (Fin q) := Aᶜ
  let m := A.card
  let p := B.card
  have hcard : p + m = q := by
    have h := Finset.card_le_univ A
    simp only [Fintype.card_fin] at h
    simp only [p, m, B, Finset.card_compl, Fintype.card_fin]
    omega
  have hm : 0 < m := hNonempty
  have hlt : 2 * m < q := hSmall
  let e : Fin p ⊕ Fin m ≃ Fin q := directionEquiv A
  let L (i : Fin p) := mark (e (.inl i))
  let bL (i : Fin p) := b (e (.inl i))
  have hLeft := directionEquiv_inl A
  have hOut (i : Fin p) : L i ∉ D := by
    intro h
    apply Finset.mem_compl.mp (B.equivFin.symm i).property
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change mark ((B.equivFin.symm i).val) ∈ D
    rw [← hLeft]
    exact h
  have hLsub : indexedTreeSpan L ⊆ F \ D := by
    intro x hx
    refine ⟨?_, indexedTreeSpan_direction_compl tree L o a hOut hx⟩
    exact indexedTreeSpan_mono (p := L) (q := mark)
      (by rintro _ ⟨i, rfl⟩; exact ⟨e (.inl i), rfl⟩) hx
  have hBcharges : (∑ i, bL i) = ∑ i ∈ B, b i := by
    simp only [bL, ← Finset.sum_coe_sort B b]
    exact Equiv.sum_comp B.equivFin.symm (fun i : B => b i)
  have hCharge : (∑ i ∈ A, b i) + (∑ i, bL i) = ∑ i, b i := by
    rw [hBcharges]
    exact Finset.sum_add_sum_compl A b
  have hFinite : μ F ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree mark
  have hLenAdd : (μ (F ∩ D)).toReal + (μ (F \ D)).toReal = (μ F).toReal := by
    have hPart : (F ∩ D) ∪ (F \ D) = F := by
      ext x
      by_cases h : x ∈ D <;> simp_all
    have hdis : Disjoint (F ∩ D) (F \ D) := by
      exact Set.disjoint_left.mpr fun _ hl hr => hr.2 hl.2
    have hMeas : MeasurableSet (F \ D) :=
      (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet.diff (isOpen_treeDirection o a).measurableSet
    have h := congrArg ENNReal.toReal (measure_union (μ := μ) hdis hMeas)
    rw [hPart, ENNReal.toReal_add (ne_top_of_le_ne_top hFinite (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hFinite (measure_mono sdiff_subset))] at h
    exact h.symm
  have hLlen : (μ (indexedTreeSpan L)).toReal ≤ (μ (F \ D)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hFinite (measure_mono sdiff_subset)) (measure_mono hLsub)
  have hCardR : (p : ℝ) + (m : ℝ) = q := by exact_mod_cast hcard
  have hSurplus : (m : ℝ) / 2 ≤ (μ (F ∩ D)).toReal - (m : ℝ) * R + ∑ i ∈ A, b i := hSurplus
  have hExcess : (μ F).toReal - (q : ℝ) * R + (∑ i, b i) ≤ q / 2 := hExcess
  refine ChargedBranchSplit.unbalanced (by omega) hm (by omega) e
    (show (μ (indexedTreeSpan L)).toReal - (p : ℝ) * R + (∑ i, bL i) ≤ p / 2 from ?_)
  nlinarith only [hExcess, hLenAdd, hSurplus, hLlen, hCharge, hCardR, congrArg (· * R) hCardR]

/-- If the unrooted hull of a half already exceeds its budget, a direction
at its gate can be pruned from the global hull. Its mark count is strictly
smaller than half of the global count. -/
theorem charged_branchSplit_of_half_excess (tree : TreeMetric X)
    {q m : ℕ} (hm : 2 ≤ m) (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ)
    (e : Fin m ⊕ Fin m ≃ Fin q) (o : X)
    (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hInjective : Function.Injective mark)
    (hCross : ∀ i j, dist (mark (e (.inl i))) (mark (e (.inr j))) =
      dist (mark (e (.inl i))) o + dist o (mark (e (.inr j))))
    (hExcess : chargedHullExcess mark R b ≤ q / 2)
    (hHalf : (m : ℝ) / 2 ≤ chargedHullExcess (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i)))) :
    ChargedBranchSplit mark R b := by
  classical
  let L (i : Fin m) := mark (e (.inl i))
  let M (i : Fin m) := mark (e (.inr i))
  let bL (i : Fin m) := b (e (.inl i))
  let emb : Fin m ↪ Fin q := ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩
  have hCard : m + m = q := by
    simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr e
  obtain ⟨p, _, hNe, hOutward⟩ := exists_outward_gate_partition tree hm mark e o hLeaf hInjective hCross
  obtain ⟨i, hSurplus⟩ := exists_charged_direction_of_excess tree (by omega) L R bL hNe hHalf
  let a := L i
  let D := openTreeDirection p a
  let AL := directionMarkFinset L p a
  let A := directionMarkFinset mark p a
  have hi : L i ∈ D := mem_own_treeDirection (hNe i)
  obtain ⟨hRight, j, hMissing⟩ := hOutward a ⟨i, hi⟩
  have hALpos : 0 < AL.card := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hALsmall : AL.card < m := by
    have hne : AL ≠ Finset.univ := by
      intro he
      exact hMissing ((Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ j : j ∈ AL)).2)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hImage : A = AL.map emb := by
    ext k
    obtain ⟨k, rfl⟩ := e.surjective k
    cases k with
    | inl l =>
      constructor
      · intro hl
        exact Finset.mem_map.mpr ⟨l, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩
      · intro h
        obtain ⟨i, hi, he⟩ := Finset.mem_map.mp h
        have hf : i = l := Sum.inl.inj (e.injective he)
        subst i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    | inr r =>
      constructor
      · exact fun h => (hRight r (Finset.mem_filter.mp h).2).elim
      · intro h
        obtain ⟨l, _, hl⟩ := Finset.mem_map.mp h
        exact (Sum.inl_ne_inr (e.injective hl)).elim
  have hCount : A.card = AL.card := by rw [hImage, Finset.card_map]
  have hCharges : (∑ i ∈ A, b i) = ∑ i ∈ AL, bL i := by
    rw [hImage, Finset.sum_map]
    rfl
  let μ := RealTree.lengthMeasure X
  have hSub : indexedTreeSpan L ⊆ indexedTreeSpan mark :=
    indexedTreeSpan_mono (by rintro x ⟨j, rfl⟩; exact ⟨e (.inl j), rfl⟩)
  have hLen : (μ (indexedTreeSpan L ∩ D)).toReal ≤ (μ (indexedTreeSpan mark ∩ D)).toReal :=
    ENNReal.toReal_mono
      (ne_top_of_le_ne_top (indexedTreeSpan_lengthMeasure_ne_top tree mark) (measure_mono inter_subset_left))
      (measure_mono (inter_subset_inter_left _ hSub))
  have hSurplus' : (A.card : ℝ) / 2 ≤ chargedDirectionExcess mark R b p a := by
    change (A.card : ℝ) / 2 ≤ (μ (indexedTreeSpan mark ∩ D)).toReal - (A.card : ℝ) * R + _
    change (AL.card : ℝ) / 2 ≤ (μ (indexedTreeSpan L ∩ D)).toReal - (AL.card : ℝ) * R + _ at hSurplus
    rw [hCount, hCharges]
    linarith only [hSurplus, hLen]
  exact charged_branchSplit_of_surplus_direction tree (by omega) (by change 0 < A.card; omega)
    (by change 2 * A.card < q; omega) hExcess hSurplus'

private theorem charged_branchSplit_of_direction_half {q : ℕ} (tree : TreeMetric X)
    {mark : Fin q → X} {R : ℝ} {b : Fin q → ℝ} {o a : X} (hq : 3 ≤ q)
    (ho : o ∈ indexedTreeSpan mark) (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hInjective : Function.Injective mark)
    (hHalf : 2 * (directionMarkFinset mark o a).card = q)
    (hExcess : chargedHullExcess mark R b = q / 2)
    (hSurplus : ((directionMarkFinset mark o a).card : ℝ) / 2 ≤ chargedDirectionExcess mark R b o a) :
    ChargedBranchSplit mark R b := by
  classical
  let F := indexedTreeSpan mark
  let μ := RealTree.lengthMeasure X
  let D := openTreeDirection o a
  let A := directionMarkFinset mark o a
  let B : Finset (Fin q) := Aᶜ
  let m := A.card
  have hm : 2 ≤ m := by change 2 * m = q at hHalf; omega
  have hB : B.card = m := by
    change 2 * m = q at hHalf
    simp only [B, Finset.card_compl, Fintype.card_fin]
    change q - m = m
    omega
  let u := A.equivFin.symm
  let v : Fin m ≃ B := (finCongr hB.symm).trans B.equivFin.symm
  let e : Fin m ⊕ Fin m ≃ Fin q :=
    ((Equiv.sumCongr (Equiv.refl (Fin m)) (finCongr hB.symm)).trans (Equiv.sumComm _ _)).trans
      (directionEquiv A)
  let L (i : Fin m) := mark (e (.inl i))
  let M (i : Fin m) := mark (e (.inr i))
  let bL (i : Fin m) := b (e (.inl i))
  let bM (i : Fin m) := b (e (.inr i))
  have hAssignedL (i : Fin m) : e (.inl i) = (u i).val := rfl
  have hAssignedM (i : Fin m) : e (.inr i) = (v i).val := rfl
  have hIn (i : Fin m) : L i ∈ D := (Finset.mem_filter.mp (u i).property).2
  have hOut (i : Fin m) : M i ∉ D := by
    have h := Finset.mem_compl.mp (v i).property
    exact fun hD => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
  have hCross (i j : Fin m) : dist (L i) (M j) = dist (L i) o + dist o (M j) := by
    have hn : M j ∉ openTreeDirection o (L i) := by
      rw [← treeDirection_eq_of_mem tree.1 (hIn i)]
      exact hOut j
    change ¬0 < gromovProduct o (L i) (M j) at hn
    rw [gromovProduct_eq] at hn
    linarith only [not_lt.mp hn, dist_triangle (L i) o (M j), dist_comm o (L i)]
  by_cases hOver : (m : ℝ) / 2 ≤ chargedHullExcess L R bL
  · exact charged_branchSplit_of_half_excess tree hm mark R b e o hLeaf hInjective hCross hExcess.le hOver
  have hFull : F = ⋃ i, segment o (mark i) := indexedTreeSpan_eq_root_segments tree mark ho
  have hClosedLeft : span (Fin.cons o L) \ {o} = F ∩ D := by
    ext x
    rw [span_cons_eq_root_segments tree]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact (hn hx).elim
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        refine ⟨indexedTreeSpan_convex tree mark _ ho _ (indexedTreeSpan_mark_mem mark (e (.inl i))) hi, ?_⟩
        change x ∈ openTreeDirection o a
        rw [treeDirection_eq_of_mem tree.1 (hIn i), openTreeDirection_eq_of_mem_segment tree.1 hi hn]
        exact mem_own_treeDirection hn
    · rintro ⟨hx, hxD⟩
      have hn : x ≠ o := fun he => root_notMem_treeDirection o a (by rwa [he] at hxD)
      rw [hFull] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hMark : mark i ∈ D := by
        have hnMark : mark i ≠ o := by
          intro he
          rw [he, mem_segment_iff, dist_self] at hi
          exact hn (dist_eq_zero.mp (by linarith [dist_nonneg (x := o) (y := x), dist_nonneg (x := x) (y := o)]))
        change mark i ∈ openTreeDirection o a
        rw [treeDirection_eq_of_mem tree.1 hxD, ← openTreeDirection_eq_of_mem_segment tree.1 hi hn]
        exact mem_own_treeDirection hnMark
      obtain ⟨j, hj⟩ := u.surjective (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMark⟩⟩ : A)
      refine ⟨Or.inr (mem_iUnion_of_mem j ?_), hn⟩
      change x ∈ segment o (mark (e (.inl j)))
      rw [hAssignedL, hj]
      exact hi
  have hClosedRight : span (Fin.cons o M) = F \ D := by
    ext x
    rw [span_cons_eq_root_segments tree]
    constructor
    · rintro (hx | hx)
      · rw [mem_singleton_iff.mp hx]
        exact ⟨ho, root_notMem_treeDirection o a⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        refine ⟨indexedTreeSpan_convex tree mark _ ho _ (indexedTreeSpan_mark_mem mark (e (.inr i))) hi,
          fun hxD => hOut i ?_⟩
        have hn : x ≠ o := fun he => root_notMem_treeDirection o a (by rwa [he] at hxD)
        have hnMark : M i ≠ o := by
          intro he
          rw [he, mem_segment_iff, dist_self] at hi
          exact hn (dist_eq_zero.mp (by linarith [dist_nonneg (x := o) (y := x), dist_nonneg (x := x) (y := o)]))
        change M i ∈ openTreeDirection o a
        rw [treeDirection_eq_of_mem tree.1 hxD, ← openTreeDirection_eq_of_mem_segment tree.1 hi hn]
        exact mem_own_treeDirection hnMark
    · rintro ⟨hx, hxD⟩
      by_cases hn : x = o
      · exact Or.inl hn
      rw [hFull] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hMark : mark i ∉ D := by
        intro h
        apply hxD
        change x ∈ openTreeDirection o a
        rw [treeDirection_eq_of_mem tree.1 h, openTreeDirection_eq_of_mem_segment tree.1 hi hn]
        exact mem_own_treeDirection hn
      have hMem : i ∈ B := Finset.mem_compl.mpr (fun h => hMark (Finset.mem_filter.mp h).2)
      obtain ⟨j, hj⟩ := v.surjective ⟨i, hMem⟩
      refine Or.inr (mem_iUnion_of_mem j ?_)
      change x ∈ segment o (mark (e (.inr j)))
      rw [hAssignedM, hj]
      exact hi
  have hLenLeft : μ (span (Fin.cons o L)) = μ (F ∩ D) := by
    rw [← hClosedLeft]
    symm
    refine measure_eq_measure_of_null_sdiff sdiff_subset ?_
    apply measure_mono_null (μ := μ) ?_ (skeletal_length_singleton tree o)
    rintro x ⟨hx, hnot⟩
    by_contra hn
    exact hnot ⟨hx, hn⟩
  have hLenRight : μ (span (Fin.cons o M)) = μ (F \ D) := congrArg μ hClosedRight
  have hLenSum : (μ (span (Fin.cons o L))).toReal + (μ (span (Fin.cons o M))).toReal = (μ F).toReal := by
    have hPart : (F ∩ D) ∪ (F \ D) = F := by ext x; by_cases h : x ∈ D <;> simp_all
    have hdis : Disjoint (F ∩ D) (F \ D) := Set.disjoint_left.mpr fun _ hl hr => hr.2 hl.2
    have hMeas : MeasurableSet (F \ D) :=
      (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet.diff (isOpen_treeDirection o a).measurableSet
    have hFinite : μ F ≠ ⊤ := indexedTreeSpan_lengthMeasure_ne_top tree mark
    have h := congrArg ENNReal.toReal (measure_union (μ := μ) hdis hMeas)
    rw [hPart, ENNReal.toReal_add (ne_top_of_le_ne_top hFinite (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hFinite (measure_mono sdiff_subset))] at h
    rw [hLenLeft, hLenRight]
    exact h.symm
  have hChargeL : (∑ i, bL i) = ∑ i ∈ A, b i := by
    simp only [bL, hAssignedL, ← Finset.sum_coe_sort A b]
    exact Equiv.sum_comp u (fun i : A => b i)
  have hChargeM : (∑ i, bM i) = ∑ i ∈ B, b i := by
    simp only [bM, hAssignedM, ← Finset.sum_coe_sort B b]
    exact Equiv.sum_comp v (fun i : B => b i)
  have hTotalCharge : (∑ i, bL i) + (∑ i, bM i) = ∑ i, b i := by
    rw [hChargeL, hChargeM]
    exact Finset.sum_add_sum_compl A b
  have hCard : 2 * (m : ℝ) = q := by exact_mod_cast hHalf
  have hRootTotal : chargedRootedExcess L R bL o + chargedRootedExcess M R bM o = m := by
    unfold chargedRootedExcess
    change (μ F).toReal - (q : ℝ) * R + (∑ i, b i) = q / 2 at hExcess
    linarith only [hLenSum, hTotalCharge, hCard, hExcess, congrArg (· * R) hCard]
  have hRootSurplus : (m : ℝ) / 2 ≤ chargedRootedExcess L R bL o := by
    change (m : ℝ) / 2 ≤ (μ (F ∩ D)).toReal - (m : ℝ) * R + ∑ i ∈ A, b i at hSurplus
    change (m : ℝ) / 2 ≤ (μ (span (Fin.cons o L))).toReal - (m : ℝ) * R + ∑ i, bL i
    rwa [hLenLeft, hChargeL]
  exact exists_balanced_charged_cut tree hm mark R b e o hCross hRootTotal hRootSurplus (le_of_not_ge hOver)

/-- A centroid of a saturated tuple gives one of the two charged splits.
An equal-count direction can either be balanced by moving the cut or
give a strictly smaller surplus direction at its gate. -/
theorem charged_branchSplit_of_centroid (tree : TreeMetric X)
    {q : ℕ} (hq : 3 ≤ q) (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) {o : X}
    (ho : o ∈ indexedTreeSpan mark)
    (hCount : ∀ a, 2 * (directionMarkFinset mark o a).card ≤ q)
    (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hInjective : Function.Injective mark)
    (hExcess : chargedHullExcess mark R b = q / 2) :
    ChargedBranchSplit mark R b := by
  classical
  have hNe (i : Fin q) : mark i ≠ o := by
    intro he
    let : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have hDir (k : Fin q) (hk : k ≠ i) : mark k ∈ openTreeDirection o (mark j) := by
      by_contra hn
      change ¬0 < gromovProduct o (mark j) (mark k) at hn
      rw [gromovProduct_eq] at hn
      have h := (hLeaf i).2 (mark j) (indexedTreeSpan_mark_mem mark j)
        (mark k) (indexedTreeSpan_mark_mem mark k) (by
          rw [he]
          linarith only [not_lt.mp hn, dist_triangle (mark j) o (mark k), dist_comm o (mark j)])
      exact h.elim (fun h => hj (hInjective h.symm)) (fun h => hk (hInjective h.symm))
    have hsub : (Finset.univ : Finset (Fin q)).erase i ⊆ directionMarkFinset mark o (mark j) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDir k (Finset.ne_of_mem_erase hk)⟩
    have hCard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hCard
    have h := hCount (mark j)
    omega
  obtain ⟨i, hi⟩ := exists_charged_direction_of_excess tree (by omega) mark R b hNe hExcess.ge
  have h := hCount (mark i)
  rcases lt_or_eq_of_le h with h | h
  · have hNonempty : (directionMarkFinset mark o (mark i)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_own_treeDirection (hNe i)⟩⟩
    exact charged_branchSplit_of_surplus_direction tree hq (Finset.card_pos.mpr hNonempty) h hExcess.le hi
  · exact charged_branchSplit_of_direction_half tree hq ho hLeaf hInjective h hExcess hi

end Burning
