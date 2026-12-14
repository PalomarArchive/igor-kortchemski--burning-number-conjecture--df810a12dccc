module

public import Burning.RigidityStar
import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)
open scoped ENNReal NNReal Interval

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private theorem open_direction_mass_inside_unit_ball_zero (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hint : IntervalIntegrable M volume 0 1) (hFone : PriceCalculus.primitive M 1 = 1)
    {x : X} (hxσ : σ {x} = 0)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z))
    {a b z : X}
    (hab : openTreeDirection x a ≠ openTreeDirection x b)
    (haz : openTreeDirection x a ≠ openTreeDirection x z)
    (hbz : openTreeDirection x b ≠ openTreeDirection x z)
    (ha : RealTree.lengthMeasure X (closedTreeBranch x a) = 1)
    (hb : RealTree.lengthMeasure X (closedTreeBranch x b) = 1) :
    σ (openTreeDirection x z ∩ ball x 1) = 0 := by
  let μ := RealTree.lengthMeasure X
  let P := closedTreeBranch x a
  let Q := closedTreeBranch x b
  let J := P ∪ Q
  have hP := compactSubtree_closedTreeBranch h x a
  have hQ := compactSubtree_closedTreeBranch h x b
  have hJ : CompactSubtree J := hP.union_of_mem hQ h.1
    (mem_closedTreeBranch x a) (mem_closedTreeBranch x b)
  have hxJ : x ∈ J := Or.inl (mem_closedTreeBranch x a)
  have hμ : μ J = ENNReal.ofReal 2 := by
    change μ (P ∪ Q) = _
    rw [measure_union_closedTreeBranches μ (skeletal_length_singleton h x) hab h.1 hQ.compact,
      ha, hb]
    norm_num
  have hσ : σ J = ENNReal.ofReal 2 := by
    change σ (P ∪ Q) = _
    rw [measure_union_closedTreeBranches σ hxσ hab h.1 hQ.compact,
      htight a, htight b, ha, hb]
    norm_num
  have hprice' (c : X) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      σ (closedBall c r) ≤ ENNReal.ofReal (1 + r) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ (closedBall c r))
      (by linarith)).mpr ((hprice c r ⟨hr, hr'⟩).trans (hupper r ⟨hr, hr'⟩))
  obtain ⟨p, q, hJseg, hpq⟩ := tight_length_two_is_segment h σ hJ.compact ⟨x, hxJ⟩ hJ.convex
    hμ hσ hprice'
  have hJdist (y : X) (hy : y ∈ J) : dist x y ≤ 1 := by
    rcases hy with hy | hy
    · have hfin : μ P ≠ ∞ := by change μ (closedTreeBranch x a) ≠ ∞; rw [ha]; exact ENNReal.one_ne_top
      have hh := dist_le_closedTreeBranch_length h hy hfin
      rw [ha, ENNReal.toReal_one] at hh
      exact hh
    · have hfin : μ Q ≠ ∞ := by change μ (closedTreeBranch x b) ≠ ∞; rw [hb]; exact ENNReal.one_ne_top
      have hh := dist_le_closedTreeBranch_length h hy hfin
      rw [hb, ENNReal.toReal_one] at hh
      exact hh
  have hpJ : p ∈ J := hJseg.symm ▸ RealTree.left_mem_segment p q
  have hqJ : q ∈ J := hJseg.symm ▸ RealTree.right_mem_segment p q
  have hxpq : x ∈ segment p q := hJseg ▸ hxJ
  have hpx : dist p x = 1 := by
    have hh := mem_segment_iff.mp hxpq
    linarith [hJdist p hpJ, hJdist q hqJ, dist_comm x p]
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h p q).1
  have hg1 : (1 : ℝ) ∈ Icc 0 (dist p q) := ⟨by norm_num, by rw [hpq]; norm_num⟩
  have hxγ : γ 1 = x := by
    rw [RealTree.segment_eq_image h.1 hγ] at hxpq
    obtain ⟨s, hs, hγs⟩ := hxpq
    have he := hγ.dist_left hs
    rw [hγs, hpx] at he
    rwa [← he] at hγs
  have hwitness (r : ℝ) (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
      ∃ c d : X, J ⊆ closedBall c r ∪ closedBall d (1-r) ∧ dist c x = 1 - r := by
    have hrγ : r ∈ Icc 0 (dist p q) := ⟨by linarith [hr.1], by rw [hpq]; linarith [hr.2]⟩
    have hsγ : 1 + r ∈ Icc 0 (dist p q) := ⟨by linarith [hr.1], by rw [hpq]; linarith [hr.2]⟩
    refine ⟨γ r, γ (1 + r), ?_, ?_⟩
    · rw [hJseg, RealTree.segment_eq_image h.1 hγ]
      rintro y ⟨s, hs, rfl⟩
      by_cases hsr : s ≤ 2 * r
      · left
        rw [mem_closedBall, hγ.2.2 _ hs _ hrγ, abs_le]
        exact ⟨by linarith [hs.1], by linarith⟩
      · right
        rw [mem_closedBall, hγ.2.2 _ hs _ hsγ, abs_le]
        have hs' := hs.2
        rw [hpq] at hs'
        constructor <;> linarith
    · rw [← hxγ, hγ.2.2 _ hrγ _ hg1, abs_of_nonpos (by linarith [hr.2])]
      ring
  have hcost {S : Set X} {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) {c d : X}
      (hcov : S ⊆ closedBall c r ∪ closedBall d (1-r)) :
      (σ S).toReal ≤ M r + M (1-r) := by
    have ha' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hb' : 1-r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    calc
      (σ S).toReal ≤ (σ (closedBall c r) + σ (closedBall d (1-r))).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hcov).trans (measure_union_le _ _))
      _ = (σ (closedBall c r)).toReal + (σ (closedBall d (1-r))).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      _ ≤ _ := add_le_add (hprice c r ha') (hprice d (1-r) hb')
  apply le_antisymm ?_ bot_le
  apply measure_inter_ball_le_of_inner σ (openTreeDirection x z) x zero_lt_one
  intro t ht
  let E := openTreeDirection x z ∩ closedBall x t
  let v : ℝ := (1 + t) / 2
  let f (r : ℝ) := M r + M (1-r)
  have hv : v ∈ Ioo (1 / 2 : ℝ) 1 := by dsimp [v]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdis : Disjoint J E := by
    refine Set.disjoint_left.mpr fun y hyJ hyE => ?_
    have hyx : y ≠ x := fun he => root_notMem_treeDirection x z (he ▸ hyE.1)
    rcases hyJ with hya | hyb
    · exact Set.disjoint_left.mp (treeDirection_disjoint_of_ne h.1 haz)
        (hya.resolve_left hyx) hyE.1
    · exact Set.disjoint_left.mp (treeDirection_disjoint_of_ne h.1 hbz)
        (hyb.resolve_left hyx) hyE.1
  have hEmeas : MeasurableSet E := (isOpen_treeDirection x z).measurableSet.inter
    isClosed_closedBall.measurableSet
  have hlow (r : ℝ) (hr : r ∈ Ioo (1 / 2 : ℝ) 1) : 2 ≤ f r := by
    obtain ⟨c, d, hcov, _⟩ := hwitness r hr
    have hh := hcost hr hcov
    rwa [hσ, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hh
  have hhigh (r : ℝ) (hr : r ∈ Ioo v 1) : 2 + (σ E).toReal ≤ f r := by
    have hr' : r ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hv.1.trans hr.1, hr.2⟩
    obtain ⟨c, d, hcov, hc⟩ := hwitness r hr'
    have hEball : E ⊆ closedBall c r := by
      intro y hy
      rw [mem_closedBall]
      have hrad : dist y x ≤ t := hy.2
      have htri := dist_triangle y x c
      rw [dist_comm x c, hc] at htri
      have hrt : v < r := hr.1
      dsimp [v] at hrt
      linarith
    have h := hcost hr' (union_subset hcov (hEball.trans subset_union_left))
    rwa [measure_union hdis hEmeas, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hσ, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h0half : IntervalIntegrable M volume 0 (1 / 2) := by
    apply hint.mono_set
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hhalf1 : IntervalIntegrable M volume (1 / 2) 1 := by
    apply hint.mono_set
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hhalf1' : IntervalIntegrable (fun r => M (1-r)) volume (1 / 2) 1 := by
    have hh := (h0half.comp_sub_left (1 : ℝ)).symm
    norm_num at hh ⊢
    exact hh
  have hf : IntervalIntegrable f volume (1 / 2) 1 := hhalf1.add hhalf1'
  have hfwhole : (∫ r in (1 / 2 : ℝ)..1, f r) = 1 := by
    unfold f
    rw [intervalIntegral.integral_add hhalf1 hhalf1',
      intervalIntegral.integral_comp_sub_left (f := M) 1]
    norm_num
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals h0half hhalf1]
    exact hFone
  have hflo : IntervalIntegrable f volume (1 / 2) v := by
    apply hf.mono_set
    rw [uIcc_of_le hv.1.le, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hv.2.le
  have hfhi : IntervalIntegrable f volume v 1 := by
    apply hf.mono_set
    rw [uIcc_of_le hv.2.le, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hv.1.le le_rfl
  have hlo : (v - 1 / 2) * 2 ≤ ∫ r in (1 / 2 : ℝ)..v, f r := by
    calc
      (v - 1 / 2) * 2 = ∫ _r in (1 / 2 : ℝ)..v, (2 : ℝ) := by simp
      _ ≤ ∫ r in (1 / 2 : ℝ)..v, f r :=
        intervalIntegral.integral_mono_on_of_le_Ioo hv.1.le intervalIntegrable_const hflo
          (fun r hr => hlow r ⟨hr.1, hr.2.trans hv.2⟩)
  have hhi : (1 - v) * (2 + (σ E).toReal) ≤ ∫ r in v..1, f r := by
    calc
      (1 - v) * (2 + (σ E).toReal) = ∫ _r in v..1, (2 + (σ E).toReal) := by simp [mul_add]
      _ ≤ ∫ r in v..1, f r :=
        intervalIntegral.integral_mono_on_of_le_Ioo hv.2.le intervalIntegrable_const hfhi hhigh
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hflo hfhi
  rw [hfwhole] at hsplit
  have hmul : (1-v) * (σ E).toReal ≤ 0 := by linarith
  have hreal : (σ E).toReal = 0 := by
    apply le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra! hpos
    exact (mul_pos (sub_pos.mpr hv.2) hpos).not_ge hmul
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top σ _) |>.le

private theorem exists_tip_of_open_ball_mass_zero (h : TreeMetric X)
    (σ : Measure X) {x z : X} (hz : z ≠ x) (hxσ : σ {x} = 0)
    (hcap : RealTree.lengthMeasure X (closedTreeBranch x z) ≤ 1)
    (htight : σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z))
    (hzero : σ (openTreeDirection x z ∩ ball x 1) = 0) :
    ∃ p : X, closedTreeBranch x z = segment x p ∧ dist x p = 1 ∧ σ {p} = 1 ∧
      σ (closedTreeBranch x z \ {p}) = 0 := by
  let μ := RealTree.lengthMeasure X
  let B := closedTreeBranch x z
  have hB := compactSubtree_closedTreeBranch h x z
  have hBpos : 0 < μ B := by
    have hseg := hB.convex x (mem_closedTreeBranch x z) z (mem_closedTreeBranch_of_ne hz)
    apply lt_of_lt_of_le ?_ (measure_mono hseg)
    rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x z).1]
    exact ENNReal.ofReal_pos.mpr (dist_pos.mpr hz.symm)
  have hBzero : σ (B ∩ ball x 1) = 0 := by
    apply measure_mono_null ?_ (measure_union_null hxσ hzero)
    rintro y ⟨he | hy, hyball⟩
    · exact Or.inl he
    · exact Or.inr ⟨hy, hyball⟩
  have hs : σ (B \ ball x 1) = σ B := measure_sdiff_null' hBzero
  obtain ⟨p, hpB, hpBall⟩ := nonempty_of_measure_ne_zero
    (hs.trans_ne (htight.trans_ne hBpos.ne'))
  have hBfin : μ B ≠ ∞ := hcap.trans_lt ENNReal.one_lt_top |>.ne
  have hpup : dist x p ≤ 1 := (dist_le_closedTreeBranch_length h hpB hBfin).trans
    (ENNReal.toReal_mono ENNReal.one_ne_top hcap |>.trans_eq ENNReal.toReal_one)
  have hpdist : dist x p = 1 := by
    apply le_antisymm hpup
    apply le_of_not_gt
    rw [dist_comm x p]
    exact hpBall
  have hℓB : μ B = 1 := by
    apply le_antisymm hcap
    have hm := measure_mono (μ := μ) (hB.convex x (mem_closedTreeBranch x z) p hpB)
    rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x p).1, hpdist,
      ENNReal.ofReal_one] at hm
    exact hm
  have hBeq : B = segment x p := eq_segment_of_length_eq_dist h hB.convex
    (mem_closedTreeBranch x z) hpB (by rw [hℓB, hpdist, ENNReal.ofReal_one])
  have htip : B \ ball x 1 = {p} := by
    ext y
    constructor
    · rintro ⟨hyB, hyBall⟩
      change y = p
      have hseg := mem_segment_iff.mp (hBeq ▸ hyB)
      have hy : 1 ≤ dist x y := by
        apply le_of_not_gt
        rw [dist_comm x y]
        exact hyBall
      have hd : 0 ≤ dist y p := dist_nonneg
      exact dist_eq_zero.mp (by linarith)
    · intro hy
      have he : y = p := hy
      subst y
      exact ⟨hpB, hpBall⟩
  have hPμ : σ {p} = 1 := htip ▸ (hs.trans (htight.trans hℓB))
  refine ⟨p, hBeq, hpdist, hPμ, ?_⟩
  apply measure_mono_null ?_ hBzero
  intro y hy
  refine ⟨hy.1, ?_⟩
  by_contra! hyBall
  exact hy.2 (htip ▸ (show y ∈ B \ ball x 1 from ⟨hy.1, hyBall⟩))

/-- Every nontrivial branch at a strict-contact hub is a unit segment and its mass is a
unit atom at its tip. -/
theorem rigidity_unit_branch_tips (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hint : IntervalIntegrable M volume 0 1) (hFone : PriceCalculus.primitive M 1 = 1)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    {x : X} (hxσ : σ {x} = 0)
    (hcap : ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) ≤ 1)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z)) :
    ∀ z ≠ x, ∃ p : X, closedTreeBranch x z = segment x p ∧ dist x p = 1 ∧ σ {p} = 1 ∧
      σ (closedTreeBranch x z \ {p}) = 0 := by
  intro z hz
  obtain ⟨a, b, hab, haz, hbz, ha, hb⟩ :=
    exists_two_other_unit_branches h σ hprice hupper hL hxσ hcap htight z
  have hzero := open_direction_mass_inside_unit_ball_zero h σ hprice hupper hint hFone
    hxσ htight hab haz hbz ha hb
  exact exists_tip_of_open_ball_mass_zero h σ hz hxσ (hcap z) (htight z) hzero

/-- Unit branches give a finite star, one unit atom at each tip, zero mass away
from the tips, and total length equal to the number of tips. -/
theorem finite_tip_star_of_unit_branches (h : TreeMetric X) (σ : Measure X) {x : X}
    (hL : 0 < RealTree.lengthMeasure X univ)
    (hunit : ∀ z ≠ x, ∃ p : X, closedTreeBranch x z = segment x p ∧ dist x p = 1 ∧
      σ {p} = 1 ∧ σ (closedTreeBranch x z \ {p}) = 0) :
    ∃ tips : Finset X, tips.Nonempty ∧ (∀ p ∈ tips, dist x p = 1) ∧
      (tips : Set X).Pairwise (fun p q => dist p q = 2) ∧
      (⋃ p ∈ tips, segment x p) = univ ∧ (∀ p ∈ tips, σ {p} = 1) ∧
      σ ((tips : Set X)ᶜ) = 0 ∧ RealTree.lengthMeasure X univ = tips.card := by
  classical
  let μ := RealTree.lengthMeasure X
  let T : Set X := {p | dist x p = 1}
  have hxzero := skeletal_length_singleton h x
  have htip_prop (p : X) (hp : p ∈ T) : closedTreeBranch x p = segment x p ∧
      σ {p} = 1 ∧ σ (closedTreeBranch x p \ {p}) = 0 := by
    change dist x p = 1 at hp
    have hpx : p ≠ x := fun he => (by simp [he] at hp)
    obtain ⟨q, hB, hq, hqσ, hq0⟩ := hunit p hpx
    have hh := mem_segment_iff.mp (hB ▸ mem_closedTreeBranch_of_ne hpx)
    have he : p = q := dist_eq_zero.mp (by linarith [dist_nonneg (x := p) (y := q)])
    rw [← he] at hB hqσ hq0
    exact ⟨hB, hqσ, hq0⟩
  have hsep : T.Pairwise (fun p q => dist p q = 2) := by
    intro p hp q hq hne
    have hzero : gromovProduct x p q = 0 := by
      apply le_antisymm ?_ (gromovProduct_nonneg ..)
      apply le_of_not_gt
      intro hpos
      have hqseg : q ∈ segment x p := (htip_prop p hp).1 ▸ (Or.inr hpos : q ∈ closedTreeBranch x p)
      have hh := mem_segment_iff.mp hqseg
      change dist x p = 1 at hp
      change dist x q = 1 at hq
      exact hne (dist_eq_zero.mp (by linarith [dist_nonneg (x := q) (y := p)])).symm
    change dist x p = 1 at hp
    change dist x q = 1 at hq
    rw [gromovProduct_eq, hp, hq] at hzero
    linarith
  have hsepE : Metric.IsSeparated 1 T := by
    intro p hp q hq hne
    change (1 : ℝ≥0∞) < edist p q
    rw [edist_dist, hsep hp hq hne]
    norm_num
  obtain ⟨N, _, hNfinite, hNcover⟩ := Metric.exists_finite_isCover_of_isCompact
    (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (isCompact_univ : IsCompact (univ : Set X))
  have hpack := Metric.packingNumber_two_mul_le_externalCoveringNumber (1 / 2) (univ : Set X)
  rw [show (2 * (1 / 2) : ℝ≥0) = 1 by norm_num] at hpack
  have hTF : T.Finite := Set.encard_lt_top_iff.mp ((hsepE.encard_le_packingNumber
    (subset_univ T)).trans_lt (hpack.trans_lt (hNcover.externalCoveringNumber_le_encard.trans_lt
      (Set.encard_lt_top_iff.mpr hNfinite))))
  let t := hTF.toFinset
  have htT : (t : Set X) = T := hTF.coe_toFinset
  have ht (p : X) : p ∈ t ↔ dist x p = 1 := by
    change p ∈ (t : Set X) ↔ _
    rw [htT]
    rfl
  have hBne : (univ \ {x} : Set X).Nonempty :=
    nonempty_of_measure_ne_zero (μ := μ) ((measure_sdiff_null hxzero).trans_ne hL.ne')
  obtain ⟨z, _, hzx⟩ := hBne
  obtain ⟨p, _, hp, _, _⟩ := hunit z hzx
  have htne : t.Nonempty := ⟨p, (ht p).mpr hp⟩
  have hcover : (⋃ p ∈ t, segment x p) = univ := by
    apply Subset.antisymm (subset_univ _) ?_
    intro y _
    by_cases hyx : y = x
    · exact mem_iUnion₂.mpr ⟨p, (ht p).mpr hp, hyx.symm ▸ RealTree.left_mem_segment x p⟩
    · obtain ⟨q, hB, hq, _, _⟩ := hunit y hyx
      exact mem_iUnion₂.mpr ⟨q, (ht q).mpr hq, hB ▸ mem_closedTreeBranch_of_ne hyx⟩
  have hopenCover : (⋃ p ∈ t, openTreeDirection x p) = ({x} : Set X)ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨q, _, hq⟩ := mem_iUnion₂.mp hy
      exact fun he => root_notMem_treeDirection x q (he ▸ hq)
    · intro hy
      obtain ⟨q, hB, hq, _, _⟩ := hunit y hy
      have hqB : q ∈ closedTreeBranch x y := hB.symm ▸ RealTree.right_mem_segment x q
      have hqx : q ≠ x := fun he => (by simp [he] at hq)
      have he := treeDirection_eq_of_mem h.1 (hqB.resolve_left hqx)
      exact mem_iUnion₂.mpr ⟨q, (ht q).mpr hq, he ▸ mem_own_treeDirection hy⟩
  have hdis : (t : Set X).PairwiseDisjoint (openTreeDirection x) := by
    intro a ha b hb hab
    apply treeDirection_disjoint_of_ne h.1
    intro he
    have ha' := (ht a).mp ha
    have hb' := (ht b).mp hb
    have han : a ≠ x := fun he => (by simp [he] at ha')
    have hab' : a ∈ openTreeDirection x b := he ▸ mem_own_treeDirection han
    have hseg : a ∈ segment x b :=
      (htip_prop b hb').1 ▸ (Or.inr hab' : a ∈ closedTreeBranch x b)
    have hh := mem_segment_iff.mp hseg
    exact hab (dist_eq_zero.mp (by linarith [dist_nonneg (x := a) (y := b)]))
  have hμtips : μ univ = (t.card : ℝ≥0∞) := by
    have he := measure_biUnion_finset (μ := μ) hdis
      (fun p _ => (isOpen_treeDirection x p).measurableSet)
    have hc : ({x} : Set X)ᶜ = univ \ {x} := by simp [Set.sdiff_eq]
    rw [hopenCover, hc, measure_sdiff_null hxzero] at he
    rw [he]
    have hunitmass (p : X) (hp : p ∈ t) : μ (openTreeDirection x p) = 1 := by
      rw [← measure_closedTreeBranch_eq μ hxzero, (htip_prop p ((ht p).mp hp)).1,
        RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x p).1,
        (ht p).mp hp, ENNReal.ofReal_one]
    rw [Finset.sum_congr rfl hunitmass, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsupp : σ ((t : Set X)ᶜ) = 0 := by
    have hsub : ((t : Set X)ᶜ : Set X) ⊆ ⋃ p ∈ t, (closedTreeBranch x p \ {p}) := by
      intro y hy
      obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.mp (hcover.symm ▸ (mem_univ y))
      exact mem_iUnion₂.mpr ⟨q, hqt, (htip_prop q ((ht q).mp hqt)).1.symm ▸ hyq,
        fun he => hy (he.symm ▸ hqt)⟩
    apply nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_))
    have h := Finset.sum_congr (s₁ := t) rfl (fun p hp => (htip_prop p ((ht p).mp hp)).2.2)
    rw [h, Finset.sum_const_zero]
  exact ⟨t, htne, (fun p hp => (ht p).mp hp), htT ▸ hsep, hcover,
    (fun p hp => (htip_prop p ((ht p).mp hp)).2.1), hsupp, hμtips⟩

end Burning
