module

public import Burning.SeparatedCase
public import Burning.Geometry.Tour
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Hull length minus (qR), plus the total charge of the marked leaves. -/
@[expose] noncomputable def chargedHullExcess {q : ℕ} (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ) : ℝ :=
  (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (q : ℝ) * R + ∑ i, b i

/-- The same excess when the hull also contains the specified root. -/
@[expose] noncomputable def chargedRootedExcess {q : ℕ} (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ) (o : X) : ℝ :=
  (RealTree.lengthMeasure X (span (Fin.cons o mark))).toReal - (q : ℝ) * R + ∑ i, b i

/-- A saturated tuple splits into a strictly larger side with its own budget,
or two equal rooted sides meeting the budget and separated by their common root. -/
inductive ChargedBranchSplit {q : ℕ} (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) : Prop
  | unbalanced {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (hlt : m < p)
      (e : Fin p ⊕ Fin m ≃ Fin q)
      (budget : chargedHullExcess (fun i => mark (e (.inl i))) R
        (fun i => b (e (.inl i))) ≤ p / 2)
  | balanced {m : ℕ} (hm : 2 ≤ m) (e : Fin m ⊕ Fin m ≃ Fin q) (o : X)
      (cross : ∀ i j, dist (mark (e (.inl i))) (mark (e (.inr j))) =
        dist (mark (e (.inl i))) o + dist o (mark (e (.inr j))))
      (leftBudget : chargedRootedExcess (fun i => mark (e (.inl i))) R
        (fun i => b (e (.inl i))) o ≤ m / 2)
      (rightBudget : chargedRootedExcess (fun i => mark (e (.inr i))) R
        (fun i => b (e (.inr i))) o ≤ m / 2)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem indexedTreeSpan_eq_span {q : ℕ} (mark : Fin q → X) :
    indexedTreeSpan mark = span mark := by
  ext x
  rw [mem_indexedTreeSpan_iff]
  change _ ↔ x ∈ RealTree.span mark
  simp only [RealTree.span, mem_iUnion]

variable [CompactSpace X]

/-- Adding a root to a marked hull adds precisely the segment to its gate.
The increment in weighted excess is the distance from the root to that gate. -/
theorem chargedRootedExcess_eq_add_gate_distance (tree : TreeMetric X) {q : ℕ}
    (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) {o p : X}
    (hp : p ∈ indexedTreeSpan mark)
    (hgate : ∀ z ∈ indexedTreeSpan mark, dist o z = dist o p + dist p z) :
    chargedRootedExcess mark R b o = chargedHullExcess mark R b + dist o p := by
  let F := indexedTreeSpan mark
  let sample : Fin (q + 1) → X := Fin.cons o mark
  have hsub : F ⊆ indexedTreeSpan sample := by
    apply indexedTreeSpan_mono
    rintro z ⟨i, rfl⟩
    exact ⟨i.succ, Fin.cons_succ _ _ _⟩
  have ho : o ∈ indexedTreeSpan sample := indexedTreeSpan_mark_mem sample 0
  have hmark (i : Fin q) : RealTree.segment o (mark i) ⊆ F ∪ RealTree.segment o p := by
    have h := hgate _ (indexedTreeSpan_mark_mem mark i)
    rw [segment_eq_union_of_mem tree.1 (RealTree.mem_segment_iff.mpr h.symm)]
    exact union_subset subset_union_right
      ((indexedTreeSpan_convex tree mark _ hp _ (indexedTreeSpan_mark_mem mark i)).trans subset_union_left)
  have hJoin : span sample = F ∪ RealTree.segment o p := by
    rw [← indexedTreeSpan_eq_span]
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i, j, hz⟩ := (mem_indexedTreeSpan_iff _ _).mp hz
      refine Fin.cases ?_ (fun a => ?_) i hz
      · refine Fin.cases ?_ (fun a => ?_) j
        · intro hz
          change z ∈ RealTree.segment o o at hz
          have h := RealTree.mem_segment_iff.mp hz
          have hz' : z = o := dist_eq_zero.mp (by
            linarith [dist_nonneg (x := o) (y := z), dist_nonneg (x := z) (y := o), dist_self o])
          rw [hz']
          exact Or.inr (RealTree.left_mem_segment _ _)
        · intro hz
          exact hmark a hz
      · refine Fin.cases ?_ (fun c => ?_) j
        · intro hz
          change z ∈ RealTree.segment (mark a) o at hz
          rw [RealTree.segment_comm] at hz
          exact hmark a hz
        · exact fun hz => Or.inl ((mem_indexedTreeSpan_iff mark z).mpr ⟨a, c, hz⟩)
    · exact union_subset hsub (indexedTreeSpan_convex tree sample _ ho _ (hsub hp))
  let μ := RealTree.lengthMeasure X
  let path := RealTree.segment o p
  have hIntersect : μ (F ∩ path) = 0 := by
    refine measure_mono_null (fun z hz => mem_singleton_iff.mpr ?_) (skeletal_length_singleton tree p)
    have hd := RealTree.mem_segment_iff.mp hz.2
    have hg := hgate _ hz.1
    exact dist_eq_zero.mp (by linarith [dist_comm p z])
  have hAdd := measure_union_add_inter (μ := μ) F (RealTree.measurableSet_segment o p)
  change μ (F ∪ path) + μ (F ∩ path) = μ F + μ path at hAdd
  rw [← hJoin, hIntersect, add_zero] at hAdd
  have hPath : μ path = ENNReal.ofReal (dist o p) :=
    RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1)
  have hLength : (μ (span sample)).toReal = (μ F).toReal + dist o p := by
    rw [hAdd, hPath, ENNReal.toReal_add (indexedTreeSpan_lengthMeasure_ne_top tree mark)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg]
  unfold chargedRootedExcess chargedHullExcess
  linarith only [hLength]

private theorem spanLength_eq_lengthReal (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) :
    (RealTree.lengthMeasure X (span sample)).toReal = spanLength sample := by
  have hnonneg : 0 ≤ spanLength sample := Finset.sum_nonneg fun _ _ => infDist_nonneg
  rw [length_span tree, ENNReal.toReal_ofReal hnonneg]

private theorem chargedHullExcess_le_chargedRootedExcess (tree : TreeMetric X) {q : ℕ}
    (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) (o : X) :
    chargedHullExcess mark R b ≤ chargedRootedExcess mark R b o := by
  have hsub : indexedTreeSpan mark ⊆ span (Fin.cons o mark) := by
    rw [← indexedTreeSpan_eq_span]
    apply indexedTreeSpan_mono
    rintro z ⟨i, rfl⟩
    exact ⟨i.succ, Fin.cons_succ _ _ _⟩
  have hfinite : RealTree.lengthMeasure X (span (Fin.cons o mark)) ≠ ⊤ := by
    rw [← indexedTreeSpan_eq_span]
    exact indexedTreeSpan_lengthMeasure_ne_top tree _
  have h := ENNReal.toReal_mono hfinite (measure_mono hsub)
  unfold chargedHullExcess chargedRootedExcess
  linarith

private theorem chargedPair_global_bound (tree : TreeMetric X) {q : ℕ}
    (mark : Fin q → X) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (b : Fin q → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbudget : chargedHullExcess mark R b ≤ q / 2) :
    ∀ i j, i ≠ j → dist (mark i) (mark j) - 2 * R + 2 * b i + 2 * b j ≤ q := by
  cases q with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    intro i j hij
    have hgap := span_tour_prescribed_pair_gap_bound tree mark mark
      (RealTree.sample_mem_span mark) (show 0 < 2 * R by positivity)
      (fun i j h => (hsep i j h).le) hij
    rw [← spanLength_eq_lengthReal tree, ← indexedTreeSpan_eq_span] at hgap
    let L := (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal
    have hbudget' : L - (Fintype.card (Fin (n + 1)) : ℝ) * R + (∑ i, b i) ≤
        (Fintype.card (Fin (n + 1)) : ℝ) / 2 := by
      simpa only [chargedHullExcess, Fintype.card_fin, L] using hbudget
    have hgap' : dist (mark i) (mark j) +
        2 * R * ((Fintype.card (Fin (n + 1)) : ℝ) - 1) ≤ 2 * L := by
      linarith only [hgap]
    simpa only [Fintype.card_fin] using charged_pair_le_leaf_count b hb hij hbudget' hgap'

/-- For a closed traversal through the root, the charged score of any leaf
plus the smallest charged score satisfies the endpoint estimate (6.5). -/
theorem chargedRooted_pair_scores_le (tree : TreeMetric X) {q : ℕ} (hq : 2 ≤ q)
    (mark : Fin q → X) (o : X) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j)) (b : Fin q → ℝ)
    (hb : ∀ i, 0 ≤ b i) (least : Fin q)
    (hmin : ∀ i, dist o (mark least) - R + 2 * b least ≤ dist o (mark i) - R + 2 * b i)
    (i : Fin q) : (dist o (mark i) - R + 2 * b i) +
      (dist o (mark least) - R + 2 * b least) ≤ 2 * chargedRootedExcess mark R b o := by
  classical
  obtain ⟨first, _, hfirst⟩ := (Finset.univ : Finset (Fin q)).exists_max_image
    (fun j => dist o (mark j) - R + 2 * b j) ⟨least, Finset.mem_univ _⟩
  let sample : Fin (q + 1) → X := Fin.cons o mark
  have hmark (j : Fin q) : mark j ∈ span sample := by
    change mark j ∈ RealTree.span sample
    simpa [sample] using RealTree.sample_mem_span sample j.succ
  have hroot : o ∈ span sample := by
    change o ∈ RealTree.span sample
    simpa [sample] using RealTree.sample_mem_span sample 0
  obtain ⟨last, hlast, htour⟩ := span_tour_rooted_gap_bound tree sample mark hmark hroot
    first (show 0 < 2 * R by positivity) (fun i j h => (hsep _ _ h).le)
  have hcard : 1 < Fintype.card (Fin q) := by rw [Fintype.card_fin]; omega
  have hestimate := charged_endpoint_cost_sum_le b (fun j => dist o (mark j)) hb (hlast hcard)
    (fun j => hfirst j (Finset.mem_univ _)) hmin
    (L := spanLength sample) (by linarith only [htour]) i
  simpa only [chargedRootedExcess, spanLength_eq_lengthReal tree, Fintype.card_fin] using hestimate

private theorem split_card {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q) : p + m = q := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e

private def extendRank {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q)
    (left : Fin p ≃ Fin p) (right : Fin m ≃ Fin m) : Fin q ≃ Fin q :=
  e.symm.trans ((Equiv.sumCongr left right).trans (finSumFinEquiv.trans (finCongr (split_card e))))

private theorem extendRank_left {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q)
    (left : Fin p ≃ Fin p) (right : Fin m ≃ Fin m) (i : Fin p) :
    (extendRank e left right (e (.inl i))).val = (left i).val := by
  simp [extendRank]

private theorem extendRank_right {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q)
    (left : Fin p ≃ Fin p) (right : Fin m ≃ Fin m) (i : Fin m) :
    (extendRank e left right (e (.inr i))).val = p + (right i).val := by
  simp [extendRank]

private theorem mem_left_of_extendRank_lt {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q)
    (left : Fin p ≃ Fin p) (right : Fin m ≃ Fin m) {i : Fin q}
    (hi : (extendRank e left right i).val < p) : ∃ j, e (.inl j) = i := by
  have h := e.apply_symm_apply i
  cases hval : e.symm i with
  | inl j => exact ⟨j, by rwa [hval] at h⟩
  | inr j =>
    rw [hval] at h
    rw [← h, extendRank_right] at hi
    omega

private theorem chargedPairs_extend_left {p m q : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q)
    (left : Fin p ≃ Fin p) (right : Fin m ≃ Fin m) (b : Fin q → ℝ) (demand : Fin q → Fin q → ℝ)
    (hpair : ∀ i j, i ≠ j → demand (e (.inl i)) (e (.inl j)) ≤
      chargedLeafWidth (left i) (b (e (.inl i))) + chargedLeafWidth (left j) (b (e (.inl j)))) :
    ∀ i j, i ≠ j → (extendRank e left right i).val < p → (extendRank e left right j).val < p →
      demand i j ≤ chargedLeafWidth (extendRank e left right i) (b i) +
        chargedLeafWidth (extendRank e left right j) (b j) := by
  intro i j hij hi hj
  obtain ⟨l, rfl⟩ := mem_left_of_extendRank_lt e left right hi
  obtain ⟨r, rfl⟩ := mem_left_of_extendRank_lt e left right hj
  simpa only [chargedLeafWidth, extendRank_left] using
    hpair l r (fun h => hij (congrArg (fun z => e (.inl z)) h))

private noncomputable def chargedDemand {q : ℕ} (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ) (i j : Fin q) : ℝ :=
  dist (mark i) (mark j) - 2 * R + 2 * b i + 2 * b j

private def HasChargedRank {q : ℕ} (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) : Prop :=
  ∃ rank : Fin q ≃ Fin q, ∀ i j, i ≠ j →
    chargedDemand mark R b i j ≤ chargedLeafWidth (rank i) (b i) + chargedLeafWidth (rank j) (b j)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem chargedDemand_comm {q : ℕ} (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ) (i j : Fin q) : chargedDemand mark R b i j = chargedDemand mark R b j i := by
  dsimp only [chargedDemand]
  rw [dist_comm (mark i) (mark j)]
  ring

private theorem hasChargedRank_two (tree : TreeMetric X) (mark : Fin 2 → X)
    (R : ℝ) (b : Fin 2 → ℝ) (hBudget : chargedHullExcess mark R b ≤ 1) :
    HasChargedRank mark R b := by
  have hspan : indexedTreeSpan mark = RealTree.segment (mark 0) (mark 1) := by
    ext z
    rw [mem_indexedTreeSpan_iff]
    constructor
    · rintro ⟨i, j, hz⟩
      fin_cases i <;> fin_cases j
      · exact (segment_subset_of_endpoints_in_segment tree
          (RealTree.left_mem_segment _ _) (RealTree.left_mem_segment _ _)) hz
      · exact hz
      · rwa [RealTree.segment_comm] at hz
      · exact (segment_subset_of_endpoints_in_segment tree
          (RealTree.right_mem_segment _ _) (RealTree.right_mem_segment _ _)) hz
    · exact fun hz => ⟨0, 1, hz⟩
  let D := dist (mark 0) (mark 1)
  have hlen : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal = D := by
    rw [hspan, RealTree.lengthMeasure_segment tree.1 (((treeMetric_iff _).mp tree _ _).1),
      ENNReal.toReal_ofReal dist_nonneg]
  have hBudget' : D - 2 * R + b 0 + b 1 ≤ 1 := by
    simpa only [chargedHullExcess, hlen, Fin.sum_univ_two, Nat.cast_ofNat, add_assoc] using hBudget
  obtain ⟨h, hh⟩ := exists_distinguished_leaf_two b hBudget'
  let rank := Equiv.swap h (0 : Fin 2)
  have hz : rank h = 0 := by simp [rank]
  have hpos (i : Fin 2) (hi : i ≠ h) : (rank i).val = 1 := by
    have hne : rank i ≠ 0 := fun hzero => hi (rank.injective (hzero.trans hz.symm))
    have hv : (rank i).val ≠ 0 := fun hzero => hne (Fin.ext hzero)
    have := (rank i).isLt
    omega
  have hp (i : Fin 2) (hi : i ≠ h) :
      chargedDemand mark R b h i ≤ chargedLeafWidth (rank h) (b h) + chargedLeafWidth (rank i) (b i) := by
    have hD : dist (mark h) (mark i) = D := by
      fin_cases h <;> fin_cases i <;> simp_all [D, dist_comm]
    simp [chargedDemand, chargedLeafWidth, hD, hz, hpos i hi]
    linarith only [hh i hi]
  refine ⟨rank, fun i j hij => ?_⟩
  by_cases hi : i = h
  · subst i
    exact hp j hij.symm
  · have hj : j = h := by fin_cases i <;> fin_cases j <;> fin_cases h <;> simp_all
    subst j
    rw [chargedDemand_comm, add_comm]
    exact hp i hi

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem hasChargedRank_of_le {q : ℕ} (mark : Fin q → X) (R : ℝ) {a b : Fin q → ℝ}
    (hle : ∀ i, a i ≤ b i) (hRank : HasChargedRank mark R b) :
    HasChargedRank mark R a := by
  obtain ⟨rank, hpair⟩ := hRank
  refine ⟨rank, fun i j hij => ?_⟩
  have h := hpair i j hij
  dsimp only [chargedDemand, chargedLeafWidth] at h ⊢
  by_cases hi : (rank i).val = 0 <;> by_cases hj : (rank j).val = 0 <;>
    simp [hi, hj] at h ⊢ <;> linarith only [h, hle i, hle j]

omit [CompactSpace X] in
private theorem chargedHullExcess_saturate {q : ℕ} (hq : 2 ≤ q) (mark : Fin q → X)
    (R : ℝ) (b : Fin q → ℝ)
    (hbudget : chargedHullExcess mark R b ≤ q / 2) :
    ∃ c : Fin q → ℝ, (∀ i, b i ≤ c i) ∧ chargedHullExcess mark R c = q / 2 := by
  let origin : Fin q := ⟨0, by omega⟩
  let slack : ℝ := q / 2 - chargedHullExcess mark R b
  let c (i : Fin q) := b i + if i = origin then slack else 0
  have hslack : 0 ≤ slack := sub_nonneg.mpr hbudget
  have hsum : (∑ i, c i) = (∑ i, b i) + slack := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨c, fun i => le_add_of_nonneg_right (ite_nonneg hslack le_rfl), ?_⟩
  dsimp only [chargedHullExcess, slack] at hsum ⊢
  rw [hsum]
  ring

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem subtuple_leaf_and_sep {q m : ℕ} {mark : Fin q → X} {R : ℝ}
    (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (inject : Fin m ↪ Fin q) :
    (∀ i, mark (inject i) ∈ leaves (indexedTreeSpan fun j => mark (inject j))) ∧
      ∀ i j, i ≠ j → 2 * R < dist (mark (inject i)) (mark (inject j)) := by
  have hsub : indexedTreeSpan (fun j => mark (inject j)) ⊆ indexedTreeSpan mark :=
    indexedTreeSpan_mono (by rintro x ⟨i, rfl⟩; exact ⟨inject i, rfl⟩)
  exact ⟨fun i => ⟨indexedTreeSpan_mark_mem (fun j => mark (inject j)) i,
    fun x hx y hy => (hLeaf (inject i)).2 x (hsub hx) y (hsub hy)⟩,
    fun i j h => hsep (inject i) (inject j) (fun e => h (inject.injective e))⟩

private theorem hasChargedRank_oriented_even (tree : TreeMetric X)
    {m : ℕ} (hm : 2 ≤ m) (mark : Fin (2 * m) → X) {R : ℝ} (hR : 0 < R)
    (b : Fin (2 * m) → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hglobal : ∀ i j, i ≠ j → chargedDemand mark R b i j ≤ (2 * m : ℕ))
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (o : X)
    (hcross : ∀ i j, dist (mark (e (.inl i))) (mark (e (.inr j))) =
      dist (mark (e (.inl i))) o + dist o (mark (e (.inr j))))
    (hBudget : chargedRootedExcess (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i))) o ≤ m / 2)
    (leastLeft leastRight : Fin m)
    (hmin : ∀ i, dist o (mark (e (.inl leastLeft))) - R + 2 * b (e (.inl leastLeft)) ≤
      dist o (mark (e (.inl i))) - R + 2 * b (e (.inl i)))
    (hOrder : dist o (mark (e (.inr leastRight))) - R + 2 * b (e (.inr leastRight)) ≤
      dist o (mark (e (.inl leastLeft))) - R + 2 * b (e (.inl leastLeft)))
    (hLeft : HasChargedRank (fun i => mark (e (.inl i))) R (fun i => b (e (.inl i)))) :
    HasChargedRank mark R b := by
  obtain ⟨left, hleft⟩ := hLeft
  let zero : Fin m := ⟨0, by omega⟩
  let right := Equiv.swap leastRight zero
  let rank := extendRank e left right
  have hright : right leastRight = zero := by simp [right]
  have hsepLeft (i j : Fin m) (h : i ≠ j) :
      2 * R < dist (mark (e (.inl i))) (mark (e (.inl j))) :=
    hsep _ _ (fun h' => h (Sum.inl.inj (e.injective h')))
  have hEarly := chargedPairs_extend_left e left right b (chargedDemand mark R b) hleft
  refine ⟨rank, chargedOddPairs_of_even_split (by omega) rank b hb (chargedDemand mark R b)
    (chargedDemand_comm mark R b) hglobal hEarly (fun i j hi hj => ?_)⟩
  have hiFirst : (rank i).val < m := by omega
  obtain ⟨l, rfl⟩ := mem_left_of_extendRank_lt e left right hiFirst
  have hjEq : j = e (.inr leastRight) := by
    apply rank.injective
    apply Fin.ext
    rw [hj, extendRank_right, hright]
    exact (Nat.add_zero m).symm
  subst j
  have hScores := chargedRooted_pair_scores_le tree hm
    (fun i => mark (e (.inl i))) o hR hsepLeft (fun i => b (e (.inl i)))
    (fun i => hb _) leastLeft hmin l
  have hScores' : (dist o (mark (e (.inl l))) - R + 2 * b (e (.inl l))) +
      (dist o (mark (e (.inl leastLeft))) - R + 2 * b (e (.inl leastLeft))) ≤ m := by
    linarith only [hScores, hBudget]
  have h := charged_even_split_exception (p := m) (by omega) (hb (e (.inl l))) hScores' hOrder
  simpa only [chargedDemand, hcross, dist_comm (mark (e (.inl l))) o, chargedLeafWidth,
    hi, hj, ite_true, show m ≠ 0 by omega, ite_false] using
    (show dist o (mark (e (.inl l))) + dist o (mark (e (.inr leastRight))) - 2 * R
          + 2 * b (e (.inl l)) + 2 * b (e (.inr leastRight)) ≤
        2 * b (e (.inl l)) + (2 * (m : ℝ) - 1) by linarith only [h])

/-- Every saturated marked hull admits one of the two splits used by the
charged width induction. The radius is unchanged in every recursive call. -/
@[expose] def ChargedBranchSplitAtSaturation (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ),
    0 < R →
    (∀ i, mark i ∈ leaves (indexedTreeSpan mark)) →
    (∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j)) →
    (∀ i, 0 ≤ b i) →
    chargedHullExcess mark R b = q / 2 → ChargedBranchSplit mark R b

private theorem hasChargedRank_of_split (tree : TreeMetric X)
    (hSplit : ChargedBranchSplitAtSaturation X) (q : ℕ) (hq : 2 ≤ q)
    (mark : Fin q → X) (R : ℝ) (b : Fin q → ℝ) (hR : 0 < R)
    (hLeaf : ∀ i, mark i ∈ leaves (indexedTreeSpan mark))
    (hsep : ∀ i j, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hb : ∀ i, 0 ≤ b i) (hbudget : chargedHullExcess mark R b ≤ q / 2) :
    HasChargedRank mark R b := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases htwo : q = 2
    · subst q
      exact hasChargedRank_two tree mark R b (by simpa using hbudget)
    have hq' : 3 ≤ q := by omega
    obtain ⟨c, hc, hsat⟩ := chargedHullExcess_saturate hq mark R b hbudget
    have hnonneg (i) := (hb i).trans (hc i)
    suffices h : HasChargedRank mark R c from hasChargedRank_of_le mark R hc h
    have hGlobal := chargedPair_global_bound tree mark hR hsep c hnonneg hsat.le
    have hLeftOfPartition {p m : ℕ} (e : Fin p ⊕ Fin m ≃ Fin q) (hp : 2 ≤ p) (hsmall : p < q)
        (hbudget : chargedHullExcess (fun i => mark (e (.inl i))) R (fun i => c (e (.inl i))) ≤ p / 2) :
        HasChargedRank (fun i => mark (e (.inl i))) R (fun i => c (e (.inl i))) := by
      let emb : Fin p ↪ Fin q := ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩
      obtain ⟨hLeaf', hsep'⟩ := subtuple_leaf_and_sep hLeaf hsep emb
      exact ih p hsmall hp (fun i => mark (e (.inl i))) (fun i => c (e (.inl i)))
        hLeaf' hsep' (fun i => hnonneg _) hbudget
    cases hSplit q hq' mark R c hR hLeaf hsep hnonneg hsat with
    | @unbalanced p m hp hm hlt e hBudget =>
      have hCard := split_card e
      obtain ⟨left, hleft⟩ := hLeftOfPartition e hp (by omega) hBudget
      let right := Equiv.refl (Fin m)
      let rank := extendRank e left right
      exact ⟨rank, chargedOddPairs_of_small_branch (by omega) (by omega) rank c hnonneg
        (chargedDemand mark R c) hGlobal (chargedPairs_extend_left e left right c
          (chargedDemand mark R c) hleft)⟩
    | @balanced m hm e o hCross hBudgetLeft hBudgetRight =>
      have hCard : q = 2 * m := by have := split_card e; omega
      subst q
      let score (j : Fin (2 * m)) := dist o (mark j) - R + 2 * c j
      have hExistsLeast (f : Fin m → ℝ) : ∃ j, ∀ i, f j ≤ f i := by
        obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin m)).exists_min_image f
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩
      obtain ⟨leastLeft, hminLeft⟩ := hExistsLeast (fun i => score (e (.inl i)))
      obtain ⟨leastRight, hminRight⟩ := hExistsLeast (fun i => score (e (.inr i)))
      by_cases hOrder : score (e (.inr leastRight)) ≤ score (e (.inl leastLeft))
      · exact hasChargedRank_oriented_even tree hm mark hR c hnonneg hsep hGlobal e o hCross
          hBudgetLeft leastLeft leastRight hminLeft hOrder
          (hLeftOfPartition e hm (by omega) ((chargedHullExcess_le_chargedRootedExcess tree _ _ _ _).trans
            hBudgetLeft))
      · let rev := (Equiv.sumComm (Fin m) (Fin m)).trans e
        have hCross' (i j : Fin m) : dist (mark (rev (.inl i))) (mark (rev (.inr j))) =
            dist (mark (rev (.inl i))) o + dist o (mark (rev (.inr j))) := by
          change dist (mark (e (.inr i))) (mark (e (.inl j))) =
            dist (mark (e (.inr i))) o + dist o (mark (e (.inl j)))
          linarith only [hCross j i, dist_comm (mark (e (.inr i))) (mark (e (.inl j))),
            dist_comm (mark (e (.inr i))) o, dist_comm o (mark (e (.inl j)))]
        exact hasChargedRank_oriented_even tree hm mark hR c hnonneg hsep hGlobal rev o hCross'
          hBudgetRight leastRight leastLeft hminRight (le_of_not_ge hOrder)
          (hLeftOfPartition rev hm (by omega) ((chargedHullExcess_le_chargedRootedExcess tree _ _ _ _).trans
            hBudgetRight))

/-- The §6.2 odd widths follow by strong induction once the saturated
marked hulls admit the stated geometric splits. -/
theorem chargedOddWidthAssignment_of_split (tree : TreeMetric X)
    (hSplit : ChargedBranchSplitAtSaturation X) : ChargedOddWidthAssignment X := by
  intro q hq mark R b hR hLeaf hsep hb hbudget
  obtain ⟨rank, hpair⟩ := hasChargedRank_of_split tree hSplit q hq mark R b hR hLeaf hsep hb hbudget
  cases q with
  | zero => omega
  | succ n =>
    let label := rank.trans (finRotate (n + 1)).symm
    let h := rank.symm 0
    have hh : rank h = 0 := rank.apply_symm_apply _
    have hLast : label h = Fin.last n := by
      change (finRotate (n + 1)).symm (rank h) = _
      rw [hh, ← finRotate_last, Equiv.symm_apply_apply]
    have hWidth (i : Fin (n + 1)) : chargedLeafWidth (rank i) (b i) = separatedPairWidth label h b i := by
      by_cases hi : i = h
      · subst i
        simp [chargedLeafWidth, hh, separatedPairWidth]
      · have hai : rank i ≠ 0 := fun hzero => hi (rank.injective (hzero.trans hh.symm))
        have hval : (rank i).val ≠ 0 := fun hz => hai (Fin.ext hz)
        have hLabelVal : (label i).val = (rank i).val - 1 := coe_finRotate_symm_of_ne_zero hai
        have hNat : (label i).val + 1 = (rank i).val := by omega
        have hReal : ((label i).val : ℝ) + 1 = (rank i).val := by exact_mod_cast hNat
        simp only [chargedLeafWidth, separatedPairWidth, hval, hi, ite_false]
        linarith only [hReal]
    refine ⟨label, h, by simp [hLast], fun i j hij => ?_⟩
    simpa only [chargedDemand, hWidth] using hpair i j hij

/-- In a finite span with (k) separated leaves, the single remaining
geometric split hypothesis suffices for the cover with all (k) radii. -/
theorem covers_span_of_separated_leaves_and_split (tree : TreeMetric X)
    (hSplit : ChargedBranchSplitAtSaturation X) {n k : ℕ} (hk : 3 ≤ k)
    (sample : Fin (n + 1) → X) (hLength : spanLength sample ≤ (k : ℝ)^2)
    (mark : Fin k → X) (hLeaf : ∀ i, mark i ∈ leaves (span sample))
    (hsep : ∀ i j, i ≠ j → 2 * ((k : ℝ) - 1 / 2) < dist (mark i) (mark j)) :
    Covers (span sample) k := by
  have hS : indexedTreeSpan sample = span sample := indexedTreeSpan_eq_span sample
  have hCompact : IsCompact (span sample) := hS ▸ indexedTreeSpan_isCompact tree sample
  have hConv := hS ▸ indexedTreeSpan_convex tree sample
  have hFinite : RealTree.lengthMeasure X (span sample) ≠ ⊤ :=
    hS ▸ indexedTreeSpan_lengthMeasure_ne_top tree sample
  obtain ⟨L, hL, _⟩ := exists_exact_leaf_sample tree.1 hCompact hConv sample rfl
  have hLeafFinite : (leaves (span sample)).Finite := hL ▸ L.finite_toSet
  rw [← spanLength_eq_lengthReal tree] at hLength
  exact covers_of_separated_leaves tree (chargedOddWidthAssignment_of_split tree hSplit)
    hCompact hConv hFinite hLeafFinite hk hLength mark hLeaf hsep

end Burning
