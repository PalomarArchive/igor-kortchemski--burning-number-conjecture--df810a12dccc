module

public import Burning.Geometry.BoundaryArms
public import Burning.Geometry.RestoredPartition

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment openSegment)

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem lengthMeasure_iUnion_sum_of_finite_inter {J : Type*} [Fintype J] (P : J → Set X)
    (hmeas : ∀ i, MeasurableSet (P i)) (hfin : ∀ i j, i ≠ j → (P i ∩ P j).Finite) :
    RealTree.lengthMeasure X (⋃ i, P i) = ∑ i, RealTree.lengthMeasure X (P i) := by
  have hd : Pairwise (fun i j ↦ AEDisjoint (RealTree.lengthMeasure X) (P i) (P j)) :=
    fun i j hij ↦ finiteSet_lengthMeasure_zero (hfin i j hij)
  rw [measure_iUnion₀ hd (fun i ↦ (hmeas i).nullMeasurableSet), tsum_fintype]

variable [CompactSpace X] [Fintype ι] [LinearOrder ι]

/-- The combined cut gain is at least one third of the arm length times the number of
cut and final components. This counts the disjoint centre tripods and the retained
boundary arms missed by all cut diameters. -/
theorem restored_cut_savings_bound (h : TreeMetric X) {T : Set X}
    (hconv : ∀ a ∈ T, ∀ b' ∈ T, segment a b' ⊆ T)
    (hfinite : RealTree.lengthMeasure X T ≠ ⊤)
    {c : ι → X} {a b R : ℝ} (hb : 0 < b) (hheavy : ∀ i, HeavyAt (core T a) b (c i))
    {q : ℕ} (C : CoreCutPartition (core T a) c b R q)
    (P : RestoredCoreCut T c a b R C.retained) (arms : RetainedBoundaryArms C)
    (x y : ι → X) (hx : ∀ i, x i ∈ P.pieces (.inl i))
    (hy : ∀ i, y i ∈ P.pieces (.inl i)) :
    b * ((Fintype.card ι + C.retained.card : ℕ) : ℝ) / 3 ≤
      ∑ i, ((RealTree.lengthMeasure X (P.pieces (.inl i))).toReal - dist (x i) (y i)) := by
  classical
  let μ := RealTree.lengthMeasure X
  let U := cutRegion (core T a) c R
  let Q (i : ι) := P.pieces (.inl i)
  let d (i : ι) := segment (x i) (y i)
  let allCut := ⋃ i, Q i
  let allD := ⋃ i, d i
  let A (p : ↥arms.points) := openSegment (arms.armStart p) (p : X)
  have hdQ (i : ι) : d i ⊆ Q i := P.segment_closed _ _ (hx i) _ (hy i)
  have hdU (i : ι) : d i ∩ U ⊆ closure (nearestCell (core T a) c R i) := by
    rw [← P.cut_on_region i]
    exact inter_subset_inter_left _ (hdQ i)
  have hHits (i : ι) := arms.cut_hits_two i (x i) (y i) (hdU i)
  choose hits hhitCard hhit using hHits
  let bad := (Finset.univ : Finset ι).biUnion hits
  let good := (Finset.univ : Finset ↥arms.points) \ bad
  have hBad : bad.card ≤ (Fintype.card ι) * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun i _ ↦ hhitCard i)
  have hGood : C.retained.card ≤ good.card + (Fintype.card ι) * 2 := by
    have hc : good.card = arms.points.card - bad.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    have hge := arms.card_ge
    omega
  have hgoodNo (p : ↥good) (i : ι) : A p.val ∩ d i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have hh := (hhit i p.val).mpr ⟨z, hz⟩
    exact (Finset.mem_sdiff.mp p.property).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hh⟩)
  have hUcut : U ⊆ allCut := by
    intro p hp
    change p ∈ core T a ∩ ⋃ i, closedBall (c i) R at hp
    rw [← iUnion_nearestCell] at hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hic := subset_closure hi
    rw [← P.cut_on_region i] at hic
    exact mem_iUnion.mpr ⟨i, hic.1⟩
  have hArm (i : ι) : ∃ L ⊆ (core T a ∩ closedBall (c i) b) \ d i,
      MeasurableSet L ∧ μ L = ENNReal.ofReal b :=
    exists_uncovered_arm_of_heavy h (core_segment_closed h.1 a hconv) hb (hheavy i)
      Subset.rfl (x i) (y i)
  choose arm harm hArmMeas hArmMeasure using hArm
  let J := ι ⊕ ↥good
  let W : J → Set X := fun j ↦ match j with
    | .inl i => arm i
    | .inr p => A p.val
  let allW := ⋃ j, W j
  have hWmeas (j : J) : MeasurableSet (W j) := by
    rcases j with i | p
    · exact hArmMeas i
    · exact RealTree.measurableSet_openSegment _ _
  have hWμ (j : J) : μ (W j) = ENNReal.ofReal b := by
    rcases j with i | p
    · exact hArmMeasure i
    · change μ (openSegment (arms.armStart p.val) (p.val : X)) = _
      rw [RealTree.lengthMeasure_openSegment h.1 (((treeMetric_iff X).mp h) _ _).1, arms.armLength]
  have hWcut : allW ⊆ allCut := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    rcases j with i | p
    · exact mem_iUnion.mpr ⟨i, P.cut_ball i (harm i hj).1⟩
    · exact hUcut (arms.core p.val hj)
  have hDcut : allD ⊆ allCut := iUnion_mono hdQ
  have hQpair {i j : ι} (hij : i ≠ j) : (Q i ∩ Q j).Finite :=
    P.finite_inter _ _ (fun he ↦ hij (Sum.inl.inj he))
  have hDpair (i j : ι) (hij : i ≠ j) : (d i ∩ d j).Finite :=
    (hQpair hij).subset (inter_subset_inter (hdQ i) (hdQ j))
  have hDmeas (i : ι) : MeasurableSet (d i) := RealTree.measurableSet_segment _ _
  have hWdis (i j : J) (hne : i ≠ j) : (W i ∩ W j).Finite := by
    rcases i with i | p <;> rcases j with j | p'
    · have hne' : i ≠ j := fun he ↦ hne (congrArg Sum.inl he)
      exact (hQpair hne').subset (inter_subset_inter
        (fun _ hz ↦ P.cut_ball i (harm i hz).1) (fun _ hz ↦ P.cut_ball j (harm j hz).1))
    · have hd : Disjoint (arm i) (A p'.val) := Set.disjoint_left.mpr fun z hzi hzp ↦
        (not_le_of_gt (arms.far p'.val z hzp i)) ((harm i hzi).1.2)
      change (arm i ∩ A p'.val).Finite
      rw [Set.disjoint_iff_inter_eq_empty.mp hd]
      exact finite_empty
    · have hd : Disjoint (A p.val) (arm j) := Set.disjoint_left.mpr fun z hzp hzj ↦
        (not_le_of_gt (arms.far p.val z hzp j)) ((harm j hzj).1.2)
      change (A p.val ∩ arm j).Finite
      rw [Set.disjoint_iff_inter_eq_empty.mp hd]
      exact finite_empty
    · have hne' : p.val ≠ p'.val := fun he ↦ hne (congrArg Sum.inr (Subtype.ext he))
      change (A p.val ∩ A p'.val).Finite
      rw [Set.disjoint_iff_inter_eq_empty.mp (arms.pairwise p.val p'.val hne')]
      exact finite_empty
  have hnull (j : J) (i : ι) : μ (W j ∩ d i) = 0 := by
    rcases j with j | p
    · by_cases he : j = i
      · subst j
        have hE : W (.inl i) ∩ d i = ∅ := eq_empty_of_forall_notMem fun z ⟨hz, hzd⟩ ↦
          (harm i hz).2 hzd
        rw [hE, measure_empty]
      · exact finiteSet_lengthMeasure_zero ((hQpair he).subset
          (inter_subset_inter (fun _ hz ↦ P.cut_ball j (harm j hz).1) (hdQ i)))
    · change μ (A p.val ∩ d i) = 0
      rw [hgoodNo, measure_empty]
  have hWD : AEDisjoint μ allW allD := by
    change μ (allW ∩ allD) = 0
    rw [iUnion_inter]
    apply measure_iUnion_null_iff.mpr
    intro j
    rw [inter_iUnion]
    exact measure_iUnion_null_iff.mpr (hnull j)
  have hsub : allW ∪ allD ⊆ allCut := union_subset hWcut hDcut
  have hmain : μ allW + μ allD ≤ μ allCut := by
    rw [← measure_union₀ (MeasurableSet.iUnion hDmeas).nullMeasurableSet hWD]
    exact measure_mono hsub
  have hcutT : allCut ⊆ T := iUnion_subset fun i ↦ P.pieces_subset (.inl i)
  have hCutFin : μ allCut ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono hcutT)
  have hWFin : μ allW ≠ ⊤ := ne_top_of_le_ne_top hCutFin (measure_mono hWcut)
  have hDFin : μ allD ≠ ⊤ := ne_top_of_le_ne_top hCutFin (measure_mono hDcut)
  have hQFin (i : ι) : μ (Q i) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono (P.pieces_subset (.inl i)))
  have hDReal : (μ allD).toReal = ∑ i, dist (x i) (y i) := by
    rw [lengthMeasure_iUnion_sum_of_finite_inter d hDmeas hDpair,
      ENNReal.toReal_sum (fun i _ ↦ ne_top_of_le_ne_top (hQFin i) (measure_mono (hdQ i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) (x i) (y i)).1,
      ENNReal.toReal_ofReal dist_nonneg]
  have hQReal : (μ allCut).toReal = ∑ i, (μ (Q i)).toReal := by
    rw [lengthMeasure_iUnion_sum_of_finite_inter Q
      (fun i ↦ (P.compact (.inl i)).isClosed.measurableSet) (fun _ _ hij ↦ hQpair hij),
      ENNReal.toReal_sum (fun i _ ↦ hQFin i)]
  have hWReal : (μ allW).toReal = (Fintype.card ι + good.card : ℕ) * b := by
    rw [lengthMeasure_iUnion_sum_of_finite_inter W hWmeas hWdis,
      ENNReal.toReal_sum (fun j _ ↦ by rw [hWμ]; exact ENNReal.ofReal_ne_top)]
    change (∑ j : J, (μ (W j)).toReal) = _
    calc
      (∑ j : J, (μ (W j)).toReal) = ∑ _j : J, b := by
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hWμ, ENNReal.toReal_ofReal hb.le]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          show Fintype.card J = Fintype.card ι + good.card by simp [J]]
  have hmain' := ENNReal.toReal_mono hCutFin hmain
  rw [ENNReal.toReal_add hWFin hDFin, hWReal, hDReal, hQReal] at hmain'
  have hc : (C.retained.card : ℝ) ≤ (good.card : ℝ) + (Fintype.card ι : ℝ) * 2 := by exact_mod_cast hGood
  have hg : ((Fintype.card ι + C.retained.card : ℕ) : ℝ) / 3 ≤
      ((Fintype.card ι + good.card : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) good.card]
  have hm := mul_le_mul_of_nonneg_right hg hb.le
  rw [Finset.sum_sub_distrib]
  linarith

end Burning
