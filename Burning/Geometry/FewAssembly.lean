module

public import Burning.Geometry.FewCertificate
public import Burning.Geometry.WalkCovers
public import Burning.FewRemainingLabels

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees SweepOverlap FewRemainingLabels

variable {X : Type*} [MetricSpace X]

private structure FewResidualDemand (T : Set X) (k : ℕ) where
  points : Set X
  points_subset : points ⊆ T
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  plan : {walk : ℝ → X // 0 < cost ∧ LipschitzWith 1 walk ∧ walk '' Icc 0 cost = points} ⊕
    {c : X // c ∈ T ∧ points ⊆ closedBall c (cost / 2) ∧ cost < 3 * (k : ℝ) / 4}

namespace FewResidualDemand

variable {T : Set X} {k : ℕ}

private def isSmall (A : FewResidualDemand T k) : Bool :=
  match A.plan with
  | .inl _ => false
  | .inr _ => true

private def walkCost (A : FewResidualDemand T k) : ℝ :=
  match A.plan with
  | .inl _ => A.cost
  | .inr _ => 0

private theorem walkCost_nonneg (A : FewResidualDemand T k) : 0 ≤ A.walkCost := by
  unfold walkCost
  cases A.plan with
  | inl w => exact A.cost_nonneg
  | inr c => rfl

private theorem cost_lt (A : FewResidualDemand T k) (h : A.isSmall) : A.cost < 3 * (k : ℝ) / 4 := by
  cases he : A.plan with
  | inl => simp [isSmall, he] at h
  | inr c => exact c.property.2.2

private theorem cost_split (A : FewResidualDemand T k) :
    (if A.isSmall then A.cost else 0) + A.walkCost = A.cost := by
  unfold isSmall walkCost
  cases A.plan <;> simp

private theorem walkCost_eq_zero (A : FewResidualDemand T k) (hs : A.isSmall) : A.walkCost = 0 := by
  cases he : A.plan with
  | inl => simp [isSmall, he] at hs
  | inr => simp [walkCost, he]

private theorem allocatedCover (A : FewResidualDemand T k) (short : ℕ) (walks : Finset ℕ)
    (hshort : A.isSmall → short < k) (hfit : A.isSmall → A.cost ≤ oddWidth short)
    (hwalks : walks ⊆ Finset.range k) (hbudget : A.walkCost ≤ ∑ j ∈ walks, oddWidth j) :
    Nonempty (AllocatedCover T A.points
      (toLabels k (if A.isSmall then {short} else walks))) := by
  classical
  cases hplan : A.plan with
  | inl w =>
    have hlen : A.cost ≤ ∑ j ∈ walks, oddWidth j := by simpa [walkCost, hplan] using hbudget
    have hne : walks.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [he, Finset.sum_empty] at hlen
      exact (not_lt_of_ge hlen) w.property.1
    have hmap : MapsTo w.val (Icc 0 A.cost) T := by
      intro t ht
      apply A.points_subset
      exact w.property.2.2.le (mem_image_of_mem w.val ht)
    have hwidth : A.cost ≤ ∑ j ∈ toLabels k walks, (2 * j.val + 1 : ℝ) := by
      rw [sum_toLabels hwalks]
      exact hlen
    obtain ⟨cover⟩ := allocatedCover_timedWalk (toLabels_nonempty hwalks hne) A.cost_nonneg
      w.property.2.1 hmap hwidth
    have hcover : Nonempty (AllocatedCover T A.points (toLabels k walks)) :=
      ⟨⟨cover.centre, cover.centre_mem, fun x hx ↦ cover.cover x (w.property.2.2.symm ▸ hx)⟩⟩
    simpa [isSmall, hplan] using hcover
  | inr c =>
    have hs : A.isSmall := by simp [isSmall, hplan]
    have hk : short < k := hshort hs
    have hlen : A.cost ≤ oddWidth short := hfit hs
    rw [ite_eq_left hs]
    refine ⟨⟨fun _ ↦ c, fun _ ↦ c.property.1, fun x hx ↦ ?_⟩⟩
    refine ⟨⟨⟨short, hk⟩, mem_toLabels.mpr (by simp)⟩, ?_⟩
    change dist (c : X) x ≤ (short : ℝ) + 1 / 2
    have hball := mem_closedBall.mp (c.property.2.1 hx)
    rw [oddWidth] at hlen
    linarith [dist_comm x (c : X)]

end FewResidualDemand

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

namespace FewCutPreparation

variable {T : Set X} {k : ℕ} (P : FewCutPreparation T k)

private noncomputable def residualDemands (h : TreeMetric X)
    (sweep : ∀ i : Fin P.finalCount, FewFinalSweep (P.pieces (.inr i)) k) :
    (Fin P.cutCount ⊕ Fin P.finalCount) → FewResidualDemand T k
  | .inl i =>
    let c := Classical.choose (P.exists_cut_centre h i)
    let hc := Classical.choose_spec (P.exists_cut_centre h i)
    { points := P.pieces (.inl i)
      points_subset := P.pieces_subset (.inl i)
      cost := P.cutWidth i
      cost_nonneg := P.cutWidth_nonneg i
      plan := .inr ⟨c, P.pieces_subset (.inl i) hc.1, hc.2, P.cutWidth_lt i⟩ }
  | .inr i =>
    { points := (sweep i).residual
      points_subset := (sweep i).residual_subset.trans (P.pieces_subset (.inr i))
      cost := (sweep i).cost
      cost_nonneg := (sweep i).cost_nonneg
      plan := Classical.choice (by
        rcases (sweep i).completion with ⟨hp, walk, hw, hcov⟩ | ⟨c, hc, hcov, hwidth⟩
        · exact ⟨.inl ⟨walk, hp, hw, hcov⟩⟩
        · exact ⟨.inr ⟨c, P.pieces_subset (.inr i) hc, hcov, hwidth⟩⟩) }

private theorem covers_of_allocations (h : TreeMetric X) (hne : T.Nonempty)
    (sweep : ∀ i : Fin P.finalCount, FewFinalSweep (P.pieces (.inr i)) k)
    (hused : ∀ i, (sweep i).used ⊆ Finset.range k)
    (hdis : Pairwise fun i j ↦ Disjoint (sweep i).used (sweep j).used)
    (short : (Fin P.cutCount ⊕ Fin P.finalCount) → ℕ)
    (walks : (Fin P.cutCount ⊕ Fin P.finalCount) → Finset ℕ)
    (hshort : ∀ i, (P.residualDemands h sweep i).isSmall → short i < k)
    (hfit : ∀ i, (P.residualDemands h sweep i).isSmall →
      (P.residualDemands h sweep i).cost ≤ oddWidth (short i))
    (hwalks : ∀ i, walks i ⊆ Finset.range k)
    (hbudget : ∀ i, (P.residualDemands h sweep i).walkCost ≤ ∑ j ∈ walks i, oddWidth j)
    (hseparate : ∀ i j, Disjoint (sweep i).used
      (if (P.residualDemands h sweep j).isSmall then {short j} else walks j))
    (hresdis : Pairwise fun i j ↦ Disjoint
      (if (P.residualDemands h sweep i).isSmall then {short i} else walks i)
      (if (P.residualDemands h sweep j).isSmall then {short j} else walks j)) : Covers T k := by
  classical
  let I := Fin P.cutCount ⊕ Fin P.finalCount
  let A := P.residualDemands h sweep
  let swept (i : Fin P.finalCount) := ⋃ j ∈ (sweep i).used, closedBall ((sweep i).centre j) (oddWidth j / 2)
  let demands : (Fin P.finalCount ⊕ I) → Set X := Sum.elim swept fun i ↦ (A i).points
  let index : (Fin P.finalCount ⊕ I) → Finset ℕ := Sum.elim (fun i ↦ (sweep i).used)
    fun i ↦ if (A i).isSmall then {short i} else walks i
  let labels (i : Fin P.finalCount ⊕ I) := toLabels k (index i)
  have hlabel : Pairwise fun i j ↦ Disjoint (labels i) (labels j) := by
    intro i j hij
    apply toLabels_disjoint
    rcases i with i | i <;> rcases j with j | j
    · exact hdis (fun he ↦ hij (congrArg Sum.inl he))
    · exact hseparate i j
    · exact (hseparate j i).symm
    · exact hresdis (fun he ↦ hij (congrArg Sum.inr he))
  have hparts (i : Fin P.finalCount ⊕ I) : Nonempty (AllocatedCover T (demands i) (labels i)) := by
    rcases i with i | i
    · refine ⟨⟨fun j ↦ (sweep i).centre j.val.val,
        fun j ↦ P.pieces_subset (.inr i) ((sweep i).centre_mem _ (mem_toLabels.mp j.property)), ?_⟩⟩
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      refine ⟨⟨⟨j, Finset.mem_range.mp (hused i hj)⟩, mem_toLabels.mpr hj⟩, ?_⟩
      change dist ((sweep i).centre j) x ≤ (j : ℝ) + 1 / 2
      have hball := mem_closedBall.mp hxj
      rw [oddWidth] at hball
      linarith [dist_comm x ((sweep i).centre j)]
    · exact (A i).allocatedCover (short i) (walks i) (hshort i) (hfit i) (hwalks i) (hbudget i)
  let allocation := AllocatedCover.iUnion hlabel fun i ↦ Classical.choice (hparts i)
  refine allocation.complete hne fun x hx ↦ ?_
  rw [← P.cover] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rcases i with i | i
  · exact mem_iUnion.mpr ⟨.inr (.inl i), hi⟩
  · rcases (sweep i).cover hi with hs | hr
    · exact mem_iUnion.mpr ⟨.inl i, hs⟩
    · exact mem_iUnion.mpr ⟨.inr (.inr i), hr⟩

private theorem covers_after_rounding (h : TreeMetric X) (hne : T.Nonempty)
    (sweep : ∀ i : Fin P.finalCount, FewFinalSweep (P.pieces (.inr i)) k)
    (hused : ∀ i, (sweep i).used ⊆ Finset.range k)
    (hdis : Pairwise fun i j ↦ Disjoint (sweep i).used (sweep j).used)
    (short : (Fin P.cutCount ⊕ Fin P.finalCount) → ℕ)
    (hholes : ((Finset.univ.biUnion fun i ↦ (sweep i).used) ∩ Finset.range ((k + 1) / 2)).card ≤
      10 * (P.cutCount + P.finalCount))
    (hshort : ∀ i, (P.residualDemands h sweep i).isSmall →
      short i ∈ Finset.range ((k + 1) / 2) \ Finset.univ.biUnion (fun j ↦ (sweep j).used))
    (hfit : ∀ i, (P.residualDemands h sweep i).isSmall →
      (P.residualDemands h sweep i).cost ≤ oddWidth (short i))
    (hover : ∀ i, (P.residualDemands h sweep i).isSmall →
      oddWidth (short i) ≤ (P.residualDemands h sweep i).cost + 30 * (P.cutCount + P.finalCount : ℕ))
    (hinj : Set.InjOn short {i | (P.residualDemands h sweep i).isSmall}) : Covers T k := by
  classical
  let I := Fin P.cutCount ⊕ Fin P.finalCount
  let N := P.cutCount + P.finalCount
  let m := (k + 1) / 2
  let A := P.residualDemands h sweep
  let small : Finset I := Finset.univ.filter fun i ↦ (A i).isSmall
  let picked := small.image short
  let used := Finset.univ.biUnion fun i ↦ (sweep i).used
  let spent := used ∪ picked
  let stock := Finset.range k \ spent
  have hcard : Fintype.card I = N := by simp [I, N]
  have hsmallCard : small.card ≤ N := (Finset.card_le_univ _).trans_eq hcard
  have hshort' (i : I) (hi : i ∈ small) : short i ∈ Finset.range m \ used :=
    hshort i (Finset.mem_filter.mp hi).2
  have hinj' : Set.InjOn short (small : Set I) := fun i hi j hj he ↦
    hinj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he
  have hpicks : picked ⊆ Finset.range m \ used := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hshort' i hi
  have hdisPick : Disjoint used picked := Finset.disjoint_left.mpr fun _ hj hp ↦
    (Finset.mem_sdiff.mp (hpicks hp)).2 hj
  have hm : m ≤ k := by dsimp [m]; omega
  have husedK : used ⊆ Finset.range k := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact hused i hi
  have hspentK : spent ⊆ Finset.range k := by
    refine Finset.union_subset husedK ?_
    exact hpicks.trans (Finset.sdiff_subset.trans (Finset.range_mono hm))
  have hcost : (∑ i : I, (A i).cost) =
      (∑ i, P.cutWidth i) + ∑ i, (sweep i).cost := by
    rw [Fintype.sum_sum_type]
    rfl
  have hsweep : (∑ j ∈ used, oddWidth j) = ∑ i, ∑ j ∈ (sweep i).used, oddWidth j := by
    exact Finset.sum_biUnion (fun i _ j _ hne ↦ hdis hne)
  have hcostBudget : (∑ j ∈ used, oddWidth j) + (∑ i : I, (A i).cost) +
      (if P.cutCount = 0 then 0 else (k : ℝ) * N / 1024) ≤ (k : ℝ)^2 := by
    rw [hsweep, hcost]
    have hb := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin P.finalCount))) ↦ (sweep i).budget
    rw [Finset.sum_add_distrib] at hb
    linarith [P.budget]
  have hcostSplit : (∑ i ∈ small, (A i).cost) + (∑ i : I, (A i).walkCost) = ∑ i : I, (A i).cost := by
    have hfilter : (∑ i ∈ small, (A i).cost) = ∑ i : I, if (A i).isSmall then (A i).cost else 0 :=
      Finset.sum_filter _ _
    rw [hfilter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (A i).cost_split
  have hstockSum : (∑ j ∈ stock, oddWidth j) =
      (k : ℝ)^2 - ((∑ j ∈ used, oddWidth j) + ∑ j ∈ picked, oddWidth j) := by
    rw [sum_remaining_oddWidth hspentK, Finset.sum_union hdisPick]
  have hwalkChoose : ∃ walks : I → Finset ℕ, (∀ i, walks i ⊆ stock) ∧
      (Pairwise fun i j ↦ Disjoint (walks i) (walks j)) ∧
      ∀ i, (A i).walkCost ≤ ∑ j ∈ walks i, oddWidth j := by
    by_cases hz : P.cutCount = 0
    · have hOne : Fintype.card I ≤ 1 := by rw [hcard]; simp [N, hz, P.zero_cuts hz]
      have hAll (i j : I) : i = j := Fintype.card_le_one_iff.mp hOne i j
      refine ⟨fun _ ↦ stock, fun _ ↦ Finset.Subset.rfl, fun i j hij ↦ (hij (hAll i j)).elim, ?_⟩
      intro i
      by_cases hi : (A i).isSmall
      · rw [(A i).walkCost_eq_zero hi]
        exact Finset.sum_nonneg fun j _ ↦ by unfold oddWidth; positivity
      · have hempty : small = ∅ := by
          ext j
          rw [hAll j i]
          simp [small, hi]
        have hnoPick : picked = ∅ := by simp [picked, hempty]
        have hmain := hcostBudget
        rw [ite_eq_left hz, add_zero, ← hcostSplit, hempty, Finset.sum_empty, zero_add] at hmain
        rw [hstockSum, hnoPick, Finset.sum_empty, add_zero]
        have hsingle : (A i).walkCost ≤ ∑ j : I, (A j).walkCost :=
          Finset.single_le_sum (fun j _ ↦ (A j).walkCost_nonneg) (Finset.mem_univ i)
        linarith
    · have hround : (∑ j ∈ picked, oddWidth j) ≤ (∑ i ∈ small, (A i).cost) + 30 * (N : ℝ)^2 := by
        rw [show picked = small.image short from rfl, Finset.sum_image hinj']
        calc
          _ ≤ ∑ i ∈ small, ((A i).cost + 30 * (N : ℝ)) := Finset.sum_le_sum fun i hi ↦
            hover i (Finset.mem_filter.mp hi).2
          _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hc : (small.card : ℝ) ≤ N := by exact_mod_cast hsmallCard
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hc)]
      have hcount : 10^8 * N ≤ 3 * k := P.count_bound
      have hgain : 60 * (N : ℝ)^2 ≤ (k : ℝ) * N / 1024 := by
        have hNK : 61440 * N ≤ k := by omega
        have hc : 61440 * (N : ℝ) ≤ k := by exact_mod_cast hNK
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hc)]
      have hroom : 30 * (N : ℝ)^2 ≤ (∑ j ∈ stock, oddWidth j) - ∑ i : I, (A i).walkCost := by
        rw [ite_eq_right hz, ← hcostSplit] at hcostBudget
        rw [hstockSum]
        linarith
      have hlowStock : (Finset.range m \ stock).card ≤ 11 * N := by
        have hsub : Finset.range m \ stock ⊆ (used ∩ Finset.range m) ∪ picked := by
          intro j hj
          obtain ⟨hjm, hn⟩ := Finset.mem_sdiff.mp hj
          have hsp : j ∈ spent := by
            by_contra hn'
            exact hn (Finset.mem_sdiff.mpr ⟨Finset.range_mono hm hjm, hn'⟩)
          exact (Finset.mem_union.mp hsp).elim
            (fun hu ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hjm⟩)) (Finset.mem_union_right _)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le (used ∩ Finset.range m) picked)
        have hp : picked.card ≤ N := Finset.card_image_le.trans hsmallCard
        have hu : (used ∩ Finset.range m).card ≤ 10 * N := hholes
        omega
      exact exists_remaining_label_allocation stock (fun i : I ↦ (A i).walkCost)
        Finset.sdiff_subset (hcard ▸ hcount) (hcard ▸ hlowStock)
        (fun i ↦ (A i).walkCost_nonneg) (hcard ▸ hroom)
  obtain ⟨walks, hwalks, hwalkDis, hwalkCost⟩ := hwalkChoose
  apply P.covers_of_allocations h hne sweep hused hdis short walks
  · intro i hi
    exact Finset.mem_range.mp (Finset.range_mono hm (Finset.mem_sdiff.mp (hshort i hi)).1)
  · exact hfit
  · exact fun i ↦ (hwalks i).trans Finset.sdiff_subset
  · exact hwalkCost
  · intro i j
    have hui : (sweep i).used ⊆ used := fun a ha ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
    by_cases hs : (A j).isSmall
    · rw [ite_eq_left hs]
      exact Finset.disjoint_left.mpr fun a ha hb ↦
        (Finset.mem_sdiff.mp (hshort j hs)).2 (hui (Finset.mem_singleton.mp hb ▸ ha))
    · rw [ite_eq_right hs]
      exact Finset.disjoint_left.mpr fun a ha hb ↦
        (Finset.mem_sdiff.mp (hwalks j hb)).2 (Finset.mem_union_left _ (hui ha))
  · intro i j hij
    by_cases hi : (A i).isSmall <;> by_cases hj : (A j).isSmall
    · rw [ite_eq_left hi, ite_eq_left hj]
      exact Finset.disjoint_left.mpr fun a ha hb ↦ hij
        (hinj hi hj ((Finset.mem_singleton.mp ha).symm.trans (Finset.mem_singleton.mp hb)))
    · rw [ite_eq_left hi, ite_eq_right hj]
      exact Finset.disjoint_left.mpr fun a ha hb ↦ (Finset.mem_sdiff.mp (hwalks j hb)).2
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
          (Finset.mem_singleton.mp ha).symm⟩))
    · rw [ite_eq_right hi, ite_eq_left hj]
      exact Finset.disjoint_left.mpr fun a ha hb ↦ (Finset.mem_sdiff.mp (hwalks i ha)).2
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
          (Finset.mem_singleton.mp hb).symm⟩))
    · rw [ite_eq_right hi, ite_eq_right hj]
      exact hwalkDis hij

/-- Finish the few-leaf cover once disjoint sweeps have supplied the residual
sets and their length budgets. -/
theorem covers_of_final_sweeps (h : TreeMetric X) (hk : 10^9 ≤ k) (hne : T.Nonempty)
    (sweep : ∀ i : Fin P.finalCount, FewFinalSweep (P.pieces (.inr i)) k)
    (hused : ∀ i, (sweep i).used ⊆ SweepLabels.highLabels k ∪ SweepLabels.lowLabels k)
    (hdis : Pairwise fun i j ↦ Disjoint (sweep i).used (sweep j).used)
    (hlow : ((Finset.univ.biUnion fun i ↦ (sweep i).used) ∩ SweepLabels.lowLabels k).card ≤
      10 * (P.cutCount + P.finalCount)) : Covers T k := by
  classical
  let I := Fin P.cutCount ⊕ Fin P.finalCount
  let N := P.cutCount + P.finalCount
  let m := (k + 1) / 2
  let A := P.residualDemands h sweep
  let small : Finset I := Finset.univ.filter fun i ↦ (A i).isSmall
  let used := Finset.univ.biUnion fun i ↦ (sweep i).used
  let low := used ∩ SweepLabels.lowLabels k
  have husedBand : used ⊆ SweepLabels.highLabels k ∪ SweepLabels.lowLabels k := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact hused i hi
  have husedK (i : Fin P.finalCount) : (sweep i).used ⊆ Finset.range k := by
    intro j hj
    rcases Finset.mem_union.mp (hused i hj) with hj | hj
    · exact Finset.mem_range.mpr (SweepLabels.mem_highLabels.mp hj).2
    · exact Finset.mem_range.mpr (SweepLabels.mem_lowLabels.mp hj).1
  have hN : (N : ℝ) ≤ 3 * 10^(-8 : ℝ) * (k : ℝ) := by
    have hc : (10^8 : ℝ) * N ≤ 3 * (k : ℝ) := by exact_mod_cast P.count_bound
    norm_num at hc ⊢
    linarith
  have hsmall : small.card ≤ N := by
    have hc : Fintype.card I = N := by simp [I, N]
    exact (Finset.card_le_univ _).trans_eq hc
  obtain ⟨assign⟩ := SweepLabels.exists_smallSetAssignment k N small low (fun i ↦ (A i).cost)
    hk hN Finset.inter_subset_right hlow hsmall (fun i _ ↦ (A i).cost_nonneg)
    (fun i hi ↦ (A i).cost_lt (Finset.mem_filter.mp hi).2)
  have hUsedLow : used ∩ Finset.range m ⊆ low := by
    intro j hj
    obtain ⟨hju, hjm⟩ := Finset.mem_inter.mp hj
    refine Finset.mem_inter.mpr ⟨hju, ?_⟩
    rcases Finset.mem_union.mp (husedBand hju) with hj | hj
    · exact ((not_lt_of_ge (SweepLabels.mem_highLabels.mp hj).1) (Finset.mem_range.mp hjm)).elim
    · exact hj
  have hRoundWidth : 3 * (k : ℝ) / 4 + 24 * (N : ℝ) < k := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    norm_num at hN
    linarith
  have hbelowHigh {j : ℕ} (hj : oddWidth j < (k : ℝ)) : j < m := by
    by_contra! hge
    have hn : k ≤ 2 * j + 1 := by dsimp [m] at hge; omega
    have hr : (k : ℝ) ≤ oddWidth j := by rw [oddWidth]; exact_mod_cast hn
    exact not_lt_of_ge hr hj
  have hmem (i : I) (hi : (A i).isSmall) : i ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  apply P.covers_after_rounding h hne sweep husedK hdis assign.label ((Finset.card_le_card hUsedLow).trans hlow)
  · intro i hi
    have hjm : assign.label i < m := hbelowHigh ((assign.label_small i (hmem i hi)).2.trans_lt hRoundWidth)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjm, fun hju ↦ ?_⟩
    exact assign.label_fresh i (hmem i hi) (hUsedLow (Finset.mem_inter.mpr ⟨hju, Finset.mem_range.mpr hjm⟩))
  · exact fun i hi ↦ assign.fits i (hmem i hi)
  · intro i hi
    have hl := assign.loss_le i (hmem i hi)
    have hnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  · exact fun i hi j hj he ↦ assign.label_injective (hmem i hi) (hmem j hj) he

end FewCutPreparation

end Burning
