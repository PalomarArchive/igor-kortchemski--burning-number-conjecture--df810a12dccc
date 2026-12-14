module

public import Burning.Geometry.Directions
public import Burning.Geometry.Tour
public import Burning.TreeDirections
public import Burning.Widths

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The charged distance of a marked leaf from a prospective root. -/
noncomputable def chargedRootDistance (R : ℝ) (charge : ℝ) (root leaf : X) : ℝ :=
  dist root leaf - R + 2 * charge

/-- Marks lying in one open direction from `o`. -/
noncomputable def markedDirection {n : ℕ} (sample : Fin (n + 1) → X) (o a : X) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun i => sample i ∈ openTreeDirection o a

/-- Marks in the complementary rooted side. -/
noncomputable def remainingMarkedDirection {n : ℕ} (sample : Fin (n + 1) → X)
    (o a : X) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun i => sample i ∉ openTreeDirection o a

variable [MeasurableSpace X] [BorelSpace X]

/-- Length of the closed direction branch inside the marked hull. -/
noncomputable def directionLength {n : ℕ} (sample : Fin (n + 1) → X) (o a : X) : ℝ :=
  (RealTree.lengthMeasure X (span sample ∩ insert o (openTreeDirection o a))).toReal

/-- Length of the complementary rooted side inside the marked hull. -/
noncomputable def remainingDirectionLength {n : ℕ} (sample : Fin (n + 1) → X)
    (o a : X) : ℝ :=
  (RealTree.lengthMeasure X (span sample \ openTreeDirection o a)).toReal

/-- Length deficit plus leaf charges on a closed direction branch. -/
noncomputable def directionWeightedExcess {n : ℕ} (sample : Fin (n + 1) → X)
    (charge : Fin (n + 1) → ℝ) (R : ℝ) (o a : X) : ℝ :=
  directionLength sample o a - (markedDirection sample o a).card * R +
    ∑ i ∈ markedDirection sample o a, charge i

/-- Length deficit plus leaf charges on the complementary rooted side. -/
noncomputable def remainingWeightedExcess {n : ℕ} (sample : Fin (n + 1) → X)
    (charge : Fin (n + 1) → ℝ) (R : ℝ) (o a : X) : ℝ :=
  remainingDirectionLength sample o a - (remainingMarkedDirection sample o a).card * R +
    ∑ i ∈ remainingMarkedDirection sample o a, charge i

/-- A point is a centroid of finitely many marks when no open tree direction
contains strictly more than half of them. -/
@[expose] noncomputable def IsMarkedCentroid {n : ℕ} (sample : Fin (n + 1) → X) (o : X) : Prop := by
  classical
  exact o ∈ span sample ∧ ∀ a : X,
    2 * (Finset.univ.filter fun i => sample i ∈ openTreeDirection o a).card ≤ n + 1

namespace ChargedBranchSplit

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem dist_eq_sub_of_mem_segment {p q m : X} (hq : q ∈ segment p m) : dist q m = dist p m - dist p q := by
  have h := mem_segment_iff.mp hq
  linarith

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Moving from `p` towards `a`, all marks in that direction lose exactly the
elapsed distance until their common initial segment has been passed. -/
private theorem dist_step_towards (h : TreeMetric X) {p a q m : X}
    (hq : q ∈ segment p a) :
    dist p q ≤ gromovProduct p a m → dist q m = dist p m - dist p q := by
  intro hle
  have hpm : q ∈ segment p m := (mem_segment_iff_le_gromovProduct h.1 hq).mpr hle
  exact dist_eq_sub_of_mem_segment hpm

omit [MeasurableSpace X] [BorelSpace X] in
/-- A finite marked tree has a centroid in its compact convex hull.  The proof
minimizes the sum of marked distances.  A direction with a strict majority
would give a common short step on which that sum strictly decreases. -/
theorem exists_markedCentroid (h : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X) :
    ∃ o, IsMarkedCentroid sample o := by
  classical
  let hseg := fun a b => ((treeMetric_iff X).mp h a b).1
  let S := span sample
  have hScompact : IsCompact S := RealTree.isCompact_span h.1 hseg sample
  have hSne : S.Nonempty := ⟨sample 0, RealTree.sample_mem_span sample 0⟩
  let cost : X → ℝ := fun p => ∑ i, dist p (sample i)
  have hcontinuous : Continuous cost := by
    apply continuous_finsetSum
    intro i _
    exact continuous_id.dist continuous_const
  obtain ⟨o, hoS, hmin⟩ := hScompact.exists_isMinOn hSne hcontinuous.continuousOn
  refine ⟨o, hoS, fun a => ?_⟩
  by_contra! hheavy
  let A := Finset.univ.filter fun i => sample i ∈ openTreeDirection o a
  have hAcard : n + 1 < 2 * A.card := hheavy
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have hN : 0 < n + 1 := Nat.succ_pos n
    omega
  obtain ⟨i₀, hi₀⟩ := hAne
  let b := sample i₀
  have hdir : openTreeDirection o a = openTreeDirection o b :=
    treeDirection_eq_of_mem h.1 (Finset.mem_filter.mp hi₀).2
  have hob : b ≠ o := by
    intro hbo
    have hbmem : b ∈ openTreeDirection o b := by
      rw [← hdir]
      exact (Finset.mem_filter.mp hi₀).2
    rw [hbo] at hbmem
    exact root_notMem_treeDirection o o hbmem
  let H := Finset.univ.filter fun i => sample i ∈ openTreeDirection o b
  have hHcard : n + 1 < 2 * H.card := by
    have heq : H = A := by
      ext i
      simp only [H, A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdir]
    rw [heq]
    exact hAcard
  let L : Finset ℝ := insert (dist o b) (H.image fun i => gromovProduct o b (sample i))
  have hLne : L.Nonempty := Finset.insert_nonempty _ _
  have hLpos : ∀ r ∈ L, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact dist_pos.mpr hob.symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp hi).2
  let δ := L.min' hLne / 2
  have hδ : 0 < δ := by
    have := hLpos _ (Finset.min'_mem L hLne)
    dsimp [δ]
    linarith
  have hδle {r : ℝ} (hr : r ∈ L) : δ ≤ r := by
    have hmin' := Finset.min'_le L r hr
    have hpos : 0 < L.min' hLne := hLpos _ (Finset.min'_mem L hLne)
    dsimp only [δ]
    linarith
  have hδob : δ ≤ dist o b := hδle (Finset.mem_insert_self _ _)
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h o b).1
  let q := γ δ
  have hδI : δ ∈ Icc 0 (dist o b) := ⟨hδ.le, hδob⟩
  have hoq : dist o q = δ := hγ.dist_left hδI
  have hqseg : q ∈ segment o b := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨δ, hδI, rfl⟩
  have hqS : q ∈ S := RealTree.segment_subset_span h.1 hseg sample hoS
    (RealTree.sample_mem_span sample i₀) hqseg
  have hstep (i : Fin (n + 1)) :
      dist q (sample i) + (if i ∈ H then δ else -δ) ≤ dist o (sample i) := by
    by_cases hi : i ∈ H
    · rw [ite_eq_left hi]
      have hg : δ ≤ gromovProduct o b (sample i) := hδle <|
        Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have heq := dist_step_towards h hqseg (hoq.le.trans hg)
      rw [hoq] at heq
      linarith
    · rw [ite_eq_right hi]
      have htriangle := dist_triangle q o (sample i)
      rw [dist_comm q o, hoq] at htriangle
      linarith only [htriangle]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hsplit : (∑ i, (dist q (sample i) + (if i ∈ H then δ else -δ))) =
      cost q + ∑ i, (if i ∈ H then δ else -δ) := by
    rw [Finset.sum_add_distrib]
  rw [hsplit] at hsum
  have hcount : ∑ i : Fin (n + 1), (if i ∈ H then δ else -δ) =
      (2 * (H.card : ℝ) - (n + 1 : ℝ)) * δ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [nsmul_eq_mul]
    have hcard : H.card + (Finset.univ.filter fun i => i ∉ H).card = n + 1 := by
      have hcard' := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1))))
        (p := fun i => sample i ∈ openTreeDirection o b)
      have hcomp : (Finset.univ.filter fun i => i ∉ H) =
          Finset.univ.filter fun i => ¬sample i ∈ openTreeDirection o b := by
        ext i
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcomp]
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard'
    have hcardR : (H.card : ℝ) + ((Finset.univ.filter fun i => i ∉ H).card : ℝ) = n + 1 := by
      exact_mod_cast hcard
    have hfilter : (Finset.univ.filter fun i => i ∈ H) = H := by
      ext i
      simp
    rw [mul_neg, hfilter]
    linear_combination -δ * hcardR
  rw [hcount] at hsum
  have hcostlt : cost q < cost o := by
    have hpos : 0 < (2 * (H.card : ℝ) - (n + 1 : ℝ)) * δ := by
      apply mul_pos _ hδ
      exact sub_pos.mpr (by exact_mod_cast hHcard)
    dsimp only [cost] at hsum ⊢
    linarith
  exact (not_lt_of_ge (hmin hqS)) hcostlt

end ChargedBranchSplit

/-- Cutting a finite hull into a closed direction and its complement adds their
lengths.  Their intersection is precisely the root, whose length measure is zero. -/
theorem directionLength_add_remainingDirectionLength (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {o : X} (ho : o ∈ span sample) (a : X) :
    directionLength sample o a + remainingDirectionLength sample o a = spanLength sample := by
  classical
  let μ := RealTree.lengthMeasure X
  let B := span sample ∩ insert o (openTreeDirection o a)
  let C := span sample \ openTreeDirection o a
  have hUnion : B ∪ C = span sample := by
    ext x
    by_cases hxS : x ∈ span sample <;>
      by_cases hxD : x ∈ openTreeDirection o a <;> simp [B, C, hxS, hxD]
  have hInter : B ∩ C = {o} := by
    ext x
    by_cases hxo : x = o <;> by_cases hxD : x ∈ openTreeDirection o a <;>
      simp [B, C, hxo, hxD, ho, root_notMem_treeDirection o a]
  have hclosedDirection : IsClosed (insert o (openTreeDirection o a)) := by
    by_cases hao : a = o
    · subst a
      have hdir : openTreeDirection o o = ∅ := by
        ext x
        constructor
        · intro hx
          change 0 < gromovProduct o o x at hx
          have hg : gromovProduct o o x = 0 := by
            rw [gromovProduct_eq]
            simp
          rw [hg] at hx
          exact (lt_irrefl 0 hx).elim
        · simp
      simp only [hdir]
      simp
    · rw [← closure_treeDirection tree hao]
      exact isClosed_closure
  have hCmeas : MeasurableSet C :=
    (RealTree.isCompact_span tree.1 (fun a b => ((treeMetric_iff X).mp tree a b).1)
      sample).isClosed.measurableSet.diff (isOpen_treeDirection o a).measurableSet
  let : NullSingletonClass (μH[1] : Measure X) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff X zero_lt_one
  have hoμ : μ {o} = 0 := by
    change RealTree.lengthMeasure X {o} = 0
    rw [RealTree.lengthMeasure_apply (measurableSet_singleton o)]
    exact measure_mono_null inter_subset_left (measure_singleton o)
  have hadd := measure_union_add_inter (μ := μ) B hCmeas
  rw [hUnion, hInter, hoμ, add_zero] at hadd
  have hSfin : μ (span sample) ≠ ⊤ := by
    change RealTree.lengthMeasure X (span sample) ≠ ⊤
    rw [length_span tree sample]
    exact ENNReal.ofReal_ne_top
  have hBfin : μ B ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
  have hCfin : μ C ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono sdiff_subset)
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hBfin hCfin, length_span tree sample,
    ENNReal.toReal_ofReal (show 0 ≤ spanLength sample from
      Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)] at hreal
  simpa only [directionLength, remainingDirectionLength, μ, B, C] using hreal.symm

/-- The direction and its complement have the original weighted excess, with no
attached edge or exact half-total hypothesis. -/
theorem directionWeightedExcess_add_remainingWeightedExcess (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) (charge : Fin (n + 1) → ℝ) (R : ℝ)
    {o : X} (ho : o ∈ span sample) (a : X) :
    directionWeightedExcess sample charge R o a + remainingWeightedExcess sample charge R o a =
      spanLength sample - (n + 1 : ℝ) * R + ∑ i, charge i := by
  classical
  have hlen := directionLength_add_remainingDirectionLength tree sample ho a
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun i => sample i ∈ openTreeDirection o a)
  have hcardNat : (markedDirection sample o a).card +
      (remainingMarkedDirection sample o a).card = n + 1 := by
    dsimp only [markedDirection, remainingMarkedDirection]
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have hcardR : ((markedDirection sample o a).card : ℝ) +
      (remainingMarkedDirection sample o a).card = (n + 1 : ℝ) := by
    exact_mod_cast hcardNat
  have hchargeSum := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun i => sample i ∈ openTreeDirection o a) charge
  dsimp only [directionWeightedExcess, remainingWeightedExcess]
  dsimp only [markedDirection, remainingMarkedDirection] at hcardR hchargeSum ⊢
  linear_combination hlen - R * hcardR + hchargeSum

omit [CompactSpace X] in
/-- Average excess selects a direction meeting its own leaf threshold.  At a
centroid this is exactly the small-branch/equal-branch alternative. -/
theorem exists_direction_small_or_equal_of_weightedExcess {n : ℕ}
    (sample : Fin (n + 1) → X) {o : X} (ho : IsMarkedCentroid sample o)
    {κ : Type*} [Fintype κ] (a : κ → X) (charge : Fin (n + 1) → ℝ) (R : ℝ)
    (hcount : ∑ k, (markedDirection sample o (a k)).card = n + 1)
    (htotal : (n + 1 : ℝ) / 2 ≤ ∑ k, directionWeightedExcess sample charge R o (a k)) :
    ∃ k, ((markedDirection sample o (a k)).card : ℝ) / 2 ≤
        directionWeightedExcess sample charge R o (a k) ∧
      (2 * (markedDirection sample o (a k)).card < n + 1 ∨
        2 * (markedDirection sample o (a k)).card = n + 1) := by
  classical
  have hN : 0 < (n + 1 : ℝ) / 2 := by positivity
  have hκ : (Finset.univ : Finset κ).Nonempty := by
    cases isEmpty_or_nonempty κ
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at htotal
      linarith
    · exact Finset.univ_nonempty
  have hselect : ∃ k, ((markedDirection sample o (a k)).card : ℝ) / 2 ≤
      directionWeightedExcess sample charge R o (a k) := by
    by_contra! hall
    obtain ⟨k₀, hk₀⟩ := hκ
    have hlt := Finset.sum_lt_sum
      (fun k (_ : k ∈ (Finset.univ : Finset κ)) => (hall k).le)
      ⟨k₀, hk₀, hall k₀⟩
    have hcountR : ∑ k, ((markedDirection sample o (a k)).card : ℝ) = (n + 1 : ℝ) := by
      exact_mod_cast hcount
    rw [← Finset.sum_div, hcountR] at hlt
    linarith
  obtain ⟨k, hk⟩ := hselect
  refine ⟨k, hk, ?_⟩
  have hle : 2 * (markedDirection sample o (a k)).card ≤ n + 1 := by
    simpa only [markedDirection] using ho.2 (a k)
  exact Nat.lt_or_eq_of_le hle

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A finite family of directions that covers every mark exactly once partitions
the marked indices, so their cardinalities add to the total leaf count. -/
theorem sum_markedDirection_card {n : ℕ} (sample : Fin (n + 1) → X) (o : X)
    {κ : Type*} [Fintype κ] (a : κ → X)
    (hcover : ∀ i, ∃ k, sample i ∈ openTreeDirection o (a k))
    (hunique : ∀ i k l, sample i ∈ openTreeDirection o (a k) →
      sample i ∈ openTreeDirection o (a l) → k = l) :
    ∑ k, (markedDirection sample o (a k)).card = n + 1 := by
  classical
  have hdis : (↑(Finset.univ : Finset κ) : Set κ).PairwiseDisjoint
      (fun k => markedDirection sample o (a k)) := by
    intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro i hik hil
    apply hkl
    exact hunique i k l (Finset.mem_filter.mp hik).2 (Finset.mem_filter.mp hil).2
  have hunion : Finset.univ.biUnion (fun k => markedDirection sample o (a k)) =
      (Finset.univ : Finset (Fin (n + 1))) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hcover i
    exact ⟨k, trivial, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩⟩
  calc
    _ = (Finset.univ.biUnion fun k => markedDirection sample o (a k)).card :=
      (Finset.card_biUnion hdis).symm
    _ = _ := by rw [hunion]; simp

omit [CompactSpace X] in
/-- The small/equal branch alternative with the count partition supplied by
actual direction cover and uniqueness of membership. -/
theorem exists_direction_small_or_equal {n : ℕ} (sample : Fin (n + 1) → X)
    {o : X} (ho : IsMarkedCentroid sample o) {κ : Type*} [Fintype κ] (a : κ → X)
    (hcover : ∀ i, ∃ k, sample i ∈ openTreeDirection o (a k))
    (hunique : ∀ i k l, sample i ∈ openTreeDirection o (a k) →
      sample i ∈ openTreeDirection o (a l) → k = l)
    (charge : Fin (n + 1) → ℝ) (R : ℝ)
    (htotal : (n + 1 : ℝ) / 2 ≤ ∑ k, directionWeightedExcess sample charge R o (a k)) :
    ∃ k, ((markedDirection sample o (a k)).card : ℝ) / 2 ≤
        directionWeightedExcess sample charge R o (a k) ∧
      (2 * (markedDirection sample o (a k)).card < n + 1 ∨
        2 * (markedDirection sample o (a k)).card = n + 1) := by
  exact exists_direction_small_or_equal_of_weightedExcess sample ho a charge R
    (sum_markedDirection_card sample o a hcover hunique) htotal

omit [MeasurableSpace X] [BorelSpace X] in
/-- The rooted-side weighted excess estimate (6.5).  The first mark maximizes
charged root distance, the last is supplied by the contour, and the least mark
attains the minimum.  The two endpoint charges are bounded by the total charge. -/
theorem span_rooted_weighted_excess (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {ι : Type*} [Fintype ι] (mark : ι → X)
    (hmark : ∀ i, mark i ∈ span sample) {root : X} (hroot : root ∈ span sample)
    (charge : ι → ℝ) (hcharge : ∀ i, 0 ≤ charge i) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 2 * R ≤ dist (mark i) (mark j))
    (hcard : 1 < Fintype.card ι) :
    ∃ first last least : ι, first ≠ last ∧
      (∀ i, chargedRootDistance R (charge i) root (mark i) ≤
        chargedRootDistance R (charge first) root (mark first)) ∧
      (∀ i, chargedRootDistance R (charge least) root (mark least) ≤
        chargedRootDistance R (charge i) root (mark i)) ∧
      chargedRootDistance R (charge first) root (mark first) +
        chargedRootDistance R (charge least) root (mark least) ≤
      2 * (spanLength sample - (Fintype.card ι : ℝ) * R + ∑ i, charge i) := by
  classical
  let : Nonempty ι := ⟨(Fintype.one_lt_card_iff.mp hcard).choose⟩
  let e : ι → ℝ := fun i => chargedRootDistance R (charge i) root (mark i)
  obtain ⟨first, _, hfirst⟩ := Finset.univ.exists_max_image e Finset.univ_nonempty
  obtain ⟨least, _, hleast⟩ := Finset.univ.exists_min_image e Finset.univ_nonempty
  obtain ⟨last, hne, htour⟩ := span_tour_rooted_gap_bound tree sample mark hmark hroot
    first (by positivity : 0 < 2 * R) hsep
  have hfirst' (i : ι) : e i ≤ e first := hfirst i (Finset.mem_univ i)
  have hleast' (i : ι) : e least ≤ e i := hleast i (Finset.mem_univ i)
  have htour' : dist root (mark first) + dist root (mark last) +
      2 * R * ((Fintype.card ι : ℝ) - 1) ≤ 2 * spanLength sample := by
    nlinarith only [htour]
  have hbound := charged_endpoint_cost_sum_le charge (fun i => dist root (mark i))
    hcharge (hne hcard) (fun i => hfirst' i) (fun i => hleast' i) htour' first
  exact ⟨first, last, least, hne hcard, hfirst', hleast', hbound⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The global charged-pair estimate from the prescribed-pair contour.  Its
conclusion is exactly the global hypothesis used by the odd-width combinatorics. -/
theorem span_charged_pair_le_leaf_count (tree : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {ι : Type*} [Fintype ι] (mark : ι → X)
    (hmark : ∀ i, mark i ∈ span sample) (charge : ι → ℝ)
    (hcharge : ∀ i, 0 ≤ charge i) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 2 * R ≤ dist (mark i) (mark j))
    (hbudget : spanLength sample - (Fintype.card ι : ℝ) * R + ∑ i, charge i ≤
      (Fintype.card ι : ℝ) / 2)
    {i j : ι} (hij : i ≠ j) :
    dist (mark i) (mark j) - 2 * R + 2 * charge i + 2 * charge j ≤
      Fintype.card ι := by
  have htour := span_tour_prescribed_pair_gap_bound tree sample mark hmark
    (by positivity : 0 < 2 * R) hsep hij
  apply charged_pair_le_leaf_count charge hcharge hij hbudget
  nlinarith only [htour]

end Burning
