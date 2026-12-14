module

public import Burning.RigidityHub
public import Burning.RigidityPrice
public import Burning.Geometry.Directions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal Interval

variable {X : Type*} [MetricSpace X]

/-- The branch of a direction includes the point from which the direction is taken. -/
def closedTreeBranch (x z : X) : Set X := insert x (openTreeDirection x z)

theorem closedTreeBranch_eq_insert (x z : X) :
    closedTreeBranch x z = insert x (treeDirection univ x z) := by
  simp [closedTreeBranch, treeDirection, openTreeDirection]

theorem closedTreeBranch_inter {x y z : X} (h4 : RealTree.FourPoint X)
    (hne : openTreeDirection x y ≠ openTreeDirection x z) :
    closedTreeBranch x y ∩ closedTreeBranch x z = {x} := by
  ext p
  constructor
  · rintro ⟨he | hp, hq⟩
    · exact he
    · rcases hq with he | hq
      · exact he
      · exact (Set.disjoint_left.mp (treeDirection_disjoint_of_ne h4 hne) hp hq).elim
  · intro hp
    have he : p = x := hp
    subst p
    exact ⟨mem_insert _ _, mem_insert _ _⟩

private theorem segment_halves_inter' {a b m : X} (hm : m ∈ segment a b) :
    segment a m ∩ segment m b = {m} := by
  ext z
  constructor
  · rintro ⟨ha, hb⟩
    change z = m
    have h₀ := mem_segment_iff.mp hm
    have h₁ := mem_segment_iff.mp ha
    have h₂ := mem_segment_iff.mp hb
    have hpos : 0 ≤ dist z m := dist_nonneg
    exact dist_eq_zero.mp (by linarith [dist_triangle a z b, dist_comm z m, hpos])
  · intro hz
    have he : z = m := hz
    subst z
    exact ⟨RealTree.right_mem_segment a m, RealTree.left_mem_segment m b⟩

variable [CompactSpace X]

theorem compactSubtree_closedTreeBranch (h : TreeMetric X) (x z : X) :
    CompactSubtree (closedTreeBranch x z) := by
  refine ⟨?_, fun _ hp _ hq => segment_subset_closedTreeDirection h.1 hp hq⟩
  by_cases hzx : z = x
  · subst z
    have he : openTreeDirection x x = ∅ := by ext w; simp [openTreeDirection]
    simp [closedTreeBranch, he]
  · rw [closedTreeBranch, ← closure_treeDirection h hzx]
    exact isClosed_closure.isCompact

omit [CompactSpace X] in
theorem mem_closedTreeBranch (x z : X) : x ∈ closedTreeBranch x z := mem_insert _ _

omit [CompactSpace X] in
theorem mem_closedTreeBranch_of_ne {x z : X} (hz : z ≠ x) : z ∈ closedTreeBranch x z :=
  Or.inr (mem_own_treeDirection hz)

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [BorelSpace X] in
theorem measure_closedTreeBranch_eq (ν : Measure X) {x z : X} (hx : ν {x} = 0) :
    ν (closedTreeBranch x z) = ν (openTreeDirection x z) := by
  apply le_antisymm ?_ (measure_mono (subset_insert _ _))
  rw [← singleton_union]
  exact (measure_union_le _ _).trans_eq (by rw [hx, zero_add])

omit [CompactSpace X] in
theorem measure_union_closedTreeBranches (ν : Measure X) {x y z : X}
    (hx : ν {x} = 0) (hne : openTreeDirection x y ≠ openTreeDirection x z)
    (h4 : RealTree.FourPoint X) (hclosed : IsCompact (closedTreeBranch x z)) :
    ν (closedTreeBranch x y ∪ closedTreeBranch x z) =
      ν (closedTreeBranch x y) + ν (closedTreeBranch x z) := by
  have h := measure_union_add_inter (μ := ν) (closedTreeBranch x y)
    hclosed.isClosed.measurableSet
  rwa [closedTreeBranch_inter h4 hne, hx, add_zero] at h

private theorem closedTreeBranch_segment_from_hub_of_length_two (h : TreeMetric X)
    (σ : Measure X) {x z : X}
    (hℓ : RealTree.lengthMeasure X (closedTreeBranch x z) = ENNReal.ofReal 2)
    (hσ : σ (closedTreeBranch x z) = ENNReal.ofReal 2)
    (hprice : ∀ c : X, ∀ r : ℝ, 0 < r → r < 1 → σ (closedBall c r) ≤ ENNReal.ofReal (1 + r)) :
    ∃ b : X, closedTreeBranch x z = segment x b ∧ dist x b = 2 := by
  have hB := compactSubtree_closedTreeBranch h x z
  obtain ⟨a, b, he, hd⟩ := tight_length_two_is_segment h σ hB.compact
    ⟨x, mem_closedTreeBranch x z⟩ hB.convex hℓ hσ hprice
  have hx : x ∈ segment a b := he ▸ mem_closedTreeBranch x z
  by_cases ha : a = x
  · exact ⟨b, ha ▸ he, ha ▸ hd⟩
  have hb : b = x := by
    by_contra hb
    have haB : a ∈ openTreeDirection x z :=
      (he.symm ▸ (RealTree.left_mem_segment a b : a ∈ segment a b)).resolve_left ha
    have hbB : b ∈ openTreeDirection x z :=
      (he.symm ▸ (RealTree.right_mem_segment a b : b ∈ segment a b)).resolve_left hb
    have hpos : 0 < gromovProduct x a b := same_direction_trans h.1
      (mem_treeDirection_symm haB) hbB
    exact hpos.ne' (RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hx)
  exact ⟨a, (hb ▸ he).trans (segment_comm a x), (dist_comm x a).trans (hb ▸ hd)⟩

private theorem impossible_length_two_branch_with_smaller_branch
    (h : TreeMetric X) (σ : Measure X) (hforbid : HasForbiddenTightSplit σ)
    {x b : X} (hb : dist x b = 2) {G : Set X} (hG : CompactSubtree G)
    (hi : G ∩ segment x b = {x})
    (hGpos : 0 < RealTree.lengthMeasure X G)
    (hGsmall : RealTree.lengthMeasure X G < ENNReal.ofReal 2)
    (htight : σ (segment x b ∪ G) = RealTree.lengthMeasure X (segment x b ∪ G)) : False := by
  let μ := RealTree.lengthMeasure X
  have hx : x ∈ G ∩ segment x b := by rw [hi]; exact mem_singleton _
  have htree := (treeMetric_iff X).mp h
  have hGfin : μ G ≠ ∞ := hGsmall.trans_le le_top |>.ne
  let d := (μ G).toReal
  let t := (2 - d) / 2
  have htpos : 0 < t := by dsimp [t, d]; linarith [ENNReal.toReal_lt_of_lt_ofReal hGsmall]
  have httwo : t ≤ 2 := by dsimp [t, d]; linarith [ENNReal.toReal_nonneg (a := μ G)]
  have httail : t + d < 2 := by dsimp [t, d]; linarith [ENNReal.toReal_lt_of_lt_ofReal hGsmall]
  obtain ⟨γ, hγ⟩ := (htree x b).1
  have ht : t ∈ Icc 0 (dist x b) := ⟨htpos.le, hb ▸ httwo⟩
  let m := γ t
  have hm : m ∈ segment x b := by
    rw [RealTree.segment_eq_image h.1 hγ]
    exact ⟨t, ht, rfl⟩
  let A := segment x m
  let C := segment m b
  have hA : CompactSubtree A :=
    ⟨compact_metricSegment h x m, fun _ hs _ ht => segment_subset_of_endpoints_in_segment h hs ht⟩
  have hC : CompactSubtree C :=
    ⟨compact_metricSegment h m b, fun _ hs _ ht => segment_subset_of_endpoints_in_segment h hs ht⟩
  have hAC : A ∪ C = segment x b := (segment_eq_union_of_mem h.1 hm).symm
  have hAseg : A ⊆ segment x b := hAC ▸ subset_union_left
  have hCseg : C ⊆ segment x b := hAC ▸ subset_union_right
  have hAvG : (A ∪ G) ∩ C = {m} := by
    ext z
    constructor
    · rintro ⟨hzA | hzG, hzC⟩
      · exact (segment_halves_inter' hm) ▸ (show z ∈ A ∩ C from ⟨hzA, hzC⟩)
      · have hz' : z ∈ ({x} : Set X) := hi ▸ (show z ∈ G ∩ segment x b from ⟨hzG, hCseg hzC⟩)
        have hz : z = x := hz'
        have hzA : z ∈ A := hz.symm ▸ RealTree.left_mem_segment x m
        exact (segment_halves_inter' hm) ▸ (show z ∈ A ∩ C from ⟨hzA, hzC⟩)
    · intro hz
      have he : z = m := hz
      subst z
      exact ⟨Or.inl (RealTree.right_mem_segment x m), RealTree.left_mem_segment m b⟩
  have hcut : PointSplit (segment x b ∪ G) m (A ∪ G) C :=
    ⟨by rw [union_right_comm, hAC], hAvG,
      hA.union_of_mem hG h.1 (RealTree.left_mem_segment x m) hx.1, hC⟩
  have hinter : A ∩ G = {x} := by
    apply Subset.antisymm ?_ ?_
    · exact fun _ hz => hi ▸ (show _ ∈ G ∩ segment x b from ⟨hz.2, hAseg hz.1⟩)
    · intro z hz
      have he : z = x := hz
      subst z
      exact ⟨RealTree.left_mem_segment x m, hx.1⟩
  have hv := measure_union_add_inter (μ := μ) A hG.compact.isClosed.measurableSet
  have hAμ : μ A = ENNReal.ofReal t :=
    (RealTree.lengthMeasure_segment h.1 (htree x m).1).trans (congrArg _ (hγ.dist_left ht))
  have hCμ : μ C = ENNReal.ofReal (2 - t) := by
    have he := hγ.dist_right ht
    rw [hb] at he
    exact (RealTree.lengthMeasure_segment h.1 (htree m b).1).trans (congrArg _ he)
  rw [hinter, skeletal_length_singleton h, add_zero, hAμ] at hv
  have hlen : ENNReal.ofReal 2 < μ (segment x b ∪ G) := by
    have hv := measure_union_add_inter (μ := μ) (segment x b) hG.compact.isClosed.measurableSet
    rw [inter_comm, hi, skeletal_length_singleton h, add_zero,
      RealTree.lengthMeasure_segment h.1 (htree x b).1, hb] at hv
    rw [hv]
    simpa only [add_zero] using
      (ENNReal.add_lt_add_iff_left (ENNReal.ofReal_ne_top (r := 2))).mpr hGpos
  refine hforbid _ _ _ _ hcut htight hlen ?_ ?_
  · rw [hv, ← ENNReal.ofReal_toReal hGfin, ← ENNReal.ofReal_add htpos.le ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr httail
  · rw [hCμ]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

omit [CompactSpace X] [BorelSpace X] in
private theorem exists_branch_markers (ν : Measure X) {x : X} {F : Set X} (hxF : x ∈ F)
    {N : ℕ} {m : ℝ≥0∞} (hcap : ∀ z, ν (closedTreeBranch x z) ≤ m)
    (hroom : ∀ n : ℕ, n < N → ν F + n • m < ν univ) :
    ∃ t : Finset X, t.card = N ∧ (∀ z ∈ t, z ∉ F) ∧
      Set.InjOn (openTreeDirection x) (t : Set X) := by
  classical
  have aux (n : ℕ) (hn : n ≤ N) :
      ∃ t : Finset X, t.card = n ∧ (∀ z ∈ t, z ∉ F) ∧
        Set.InjOn (openTreeDirection x) (t : Set X) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
        obtain ⟨t, hcard, hto, htinj⟩ := ih (by omega)
        let U := ⋃ i ∈ t, closedTreeBranch x i
        have hμ : ν (F ∪ U) ≤ ν F + n • m := by
          apply (measure_union_le _ _).trans
          apply add_le_add le_rfl
          apply (measure_biUnion_finset_le _ _).trans
          exact (Finset.sum_le_sum (fun z hz => hcap z)).trans_eq (by simp [hcard])
        have he : F ∪ U ≠ univ := by
          intro he
          rw [he] at hμ
          exact (hroom n (by omega)).not_ge hμ
        obtain ⟨z, hz⟩ := Set.nonempty_compl.2 he
        have hzF : z ∉ F := fun hp => hz (Or.inl hp)
        have hzx : z ≠ x := fun he => hzF (he ▸ hxF)
        have hn_dir (a : X) (ha : a ∈ t) : openTreeDirection x z ≠ openTreeDirection x a := by
          intro he
          have hzd : z ∈ openTreeDirection x a := he ▸ mem_own_treeDirection hzx
          exact hz (Or.inr (mem_iUnion₂.mpr ⟨a, ha, Or.inr hzd⟩))
        have hzt : z ∉ t := fun hzt => hn_dir z hzt rfl
        refine ⟨insert z t, Finset.card_insert_of_notMem hzt |>.trans (by rw [hcard]), ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hzF
          · exact hto a ha
        · intro a ha b hb heab
          rcases Finset.mem_insert.mp ha with hza | ha <;>
            rcases Finset.mem_insert.mp hb with hzb | hb
          · exact hza.trans hzb.symm
          · exact (hn_dir b hb (by simpa only [hza] using heab)).elim
          · exact (hn_dir a ha (by simpa only [hzb] using heab.symm)).elim
          · exact htinj ha hb heab
  exact aux N le_rfl

private theorem branch_initial_mass_lower_of_length_two (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r) {x z b : X} (hxzero : σ {x} = 0)
    (hB : closedTreeBranch x z = segment x b) (hb : dist x b = 2)
    (hσ : σ (closedTreeBranch x z) = ENNReal.ofReal 2) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (r / 2) ≤ σ (openTreeDirection x z ∩ closedBall x r) := by
  let A := openTreeDirection x z ∩ closedBall x r
  let B := closedTreeBranch x z
  have hAB : A ⊆ B := fun _ hz => Or.inr hz.1
  have hAmeas : MeasurableSet A := (isOpen_treeDirection x z).measurableSet.inter
    (isClosed_closedBall.measurableSet : MeasurableSet (closedBall x r))
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h x b).1
  let u := 1 + r / 2
  let q := 1 - r / 2
  let c := γ u
  have hu : u ∈ Icc 0 (dist x b) := by rw [hb]; dsimp [u]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hq : q ∈ Ioo (0 : ℝ) 1 := by dsimp [q]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hdiff : B \ A ⊆ closedBall c q ∪ {x} := by
    intro p hp
    by_cases hpx : p = x
    · exact Or.inr hpx
    have hdir : p ∈ openTreeDirection x z := hp.1.resolve_left hpx
    have hpr : r < dist x p := by
      apply lt_of_not_ge
      intro he
      exact hp.2 ⟨hdir, mem_closedBall.mpr ((dist_comm p x).trans_le he)⟩
    have hpB : p ∈ segment x b := hB ▸ hp.1
    rw [RealTree.segment_eq_image h.1 hγ] at hpB
    obtain ⟨s, hs, rfl⟩ := hpB
    left
    change dist (γ s) (γ u) ≤ q
    rw [hγ.2.2 _ hs _ hu, abs_le]
    have hs' := hs.2
    rw [hb] at hs'
    have hs'' : r < s := hpr.trans_eq (hγ.dist_left hs)
    dsimp [u, q]
    exact ⟨by linarith, by linarith⟩
  have hball : σ (closedBall c q) ≤ ENNReal.ofReal (2 - r / 2) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ (closedBall c q)) (by linarith [hr.2])).mpr
    exact (hprice c q hq).trans ((hupper q hq).trans_eq (by dsimp [q]; ring))
  have hrest := (measure_mono hdiff).trans ((measure_union_le _ _).trans
    (add_le_add hball (le_of_eq hxzero)))
  rw [add_zero] at hrest
  have hsplit := measure_inter_add_sdiff (μ := σ) B hAmeas
  rw [inter_eq_right.mpr hAB, hσ] at hsplit
  have hsum : ENNReal.ofReal (r / 2) + ENNReal.ofReal (2 - r / 2) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.2])]
    ring_nf
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (hsum.trans hsplit.symm |>.le.trans (add_le_add_right hrest _))

/-- In the strict-contact regime no closed branch has length two. Otherwise every nontrivial
branch would be a length-two interval, forcing the price to be at least `2r` by four branches. -/
theorem rigidity_branch_length_lt_two (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hint : IntervalIntegrable M volume 0 1) (hFone : PriceCalculus.primitive M 1 = 1)
    (hstrict : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 2 < PriceCalculus.primitive M r)
    (hforbid : HasForbiddenTightSplit σ)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    {x : X} (hhub : ∀ z, RealTree.lengthMeasure X (treeDirection univ x z) ≤ ENNReal.ofReal 2)
    (hxσ : σ {x} = 0)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z)) :
    ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) < ENNReal.ofReal 2 := by
  classical
  let μ := RealTree.lengthMeasure X
  let two := ENNReal.ofReal 2
  have hxzero := skeletal_length_singleton h x
  have hbound (z : X) : μ (closedTreeBranch x z) ≤ two := by
    rw [measure_closedTreeBranch_eq μ hxzero]
    simpa [treeDirection, openTreeDirection, μ, two] using hhub z
  have hprice' (c : X) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      σ (closedBall c r) ≤ ENNReal.ofReal (1 + r) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ (closedBall c r))
      (by linarith)).mpr ((hprice c r ⟨hr, hr'⟩).trans (hupper r ⟨hr, hr'⟩))
  intro z
  by_contra! hzn
  have hz : μ (closedTreeBranch x z) = two := le_antisymm (hbound z) hzn
  obtain ⟨b, hb', hb⟩ := closedTreeBranch_segment_from_hub_of_length_two h σ hz
    ((htight z).trans hz) hprice'
  have hAll (a : X) (ha : a ≠ x) : μ (closedTreeBranch x a) = two := by
    by_contra hne
    have ha_lt : μ (closedTreeBranch x a) < two := lt_of_le_of_ne (hbound a) hne
    have hab : openTreeDirection x a ≠ openTreeDirection x z := by
      intro he
      exact hne ((congrArg (fun S : Set X => μ (insert x S)) he).trans hz)
    have hi := closedTreeBranch_inter h.1 hab
    rw [hb'] at hi
    let G := closedTreeBranch x a
    have hG := compactSubtree_closedTreeBranch h x a
    have hGpos : 0 < μ G := by
      have hseg := hG.convex x (mem_closedTreeBranch x a) a (mem_closedTreeBranch_of_ne ha)
      apply lt_of_lt_of_le ?_ (measure_mono hseg)
      rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x a).1]
      exact ENNReal.ofReal_pos.mpr (dist_pos.mpr ha.symm)
    have hσU := measure_union_closedTreeBranches σ hxσ hab.symm h.1 hG.compact
    have hμU := measure_union_closedTreeBranches μ hxzero hab.symm h.1 hG.compact
    have htotal : σ (closedTreeBranch x z ∪ G) = μ (closedTreeBranch x z ∪ G) := by
      rw [hσU, hμU, htight z, htight a]
    rw [hb'] at htotal
    exact impossible_length_two_branch_with_smaller_branch h σ hforbid hb hG hi hGpos ha_lt htotal
  have hroom (n : ℕ) (hn : n < 4) : μ {x} + n • two < μ univ := by
    apply lt_of_lt_of_le ?_ hL
    rw [hxzero, zero_add, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    have hn' : (n : ℝ) < 4 := by exact_mod_cast hn
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  obtain ⟨t, hcard, hto, htinj⟩ := exists_branch_markers μ (mem_singleton x) hbound hroom
  have hMlower (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 2 * r ≤ M r := by
    let A (y : X) := openTreeDirection x y ∩ closedBall x r
    have hlower (y : X) (hy : y ∈ t) : ENNReal.ofReal (r / 2) ≤ σ (A y) := by
      have hyne : y ≠ x := fun he => hto y hy he
      have hyeq := hAll y hyne
      have hσeq := (htight y).trans hyeq
      obtain ⟨v, hB, hv⟩ := closedTreeBranch_segment_from_hub_of_length_two h σ hyeq hσeq hprice'
      exact branch_initial_mass_lower_of_length_two h σ hprice hupper hxσ hB hv hσeq hr
    have hdis : (t : Set X).PairwiseDisjoint A := by
      intro a ha b hb hab
      exact (treeDirection_disjoint_of_ne h.1 (fun he => hab (htinj ha hb he))).mono
        inter_subset_left inter_subset_left
    have htotal : ENNReal.ofReal (2 * r) ≤ σ (closedBall x r) := by
      calc
        _ = ∑ _y ∈ t, ENNReal.ofReal (r / 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          change ENNReal.ofReal (2 * r) = (4 : ℝ≥0∞) * ENNReal.ofReal (r / 2)
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1
          ring
        _ ≤ ∑ y ∈ t, σ (A y) := Finset.sum_le_sum hlower
        _ = σ (⋃ y ∈ t, A y) := (measure_biUnion_finset hdis
          (fun y _ => (isOpen_treeDirection x y).measurableSet.inter
            isClosed_closedBall.measurableSet)).symm
        _ ≤ σ (closedBall x r) := measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ (closedBall x r))).mp htotal
      |>.trans (hprice x r hr)
  let a : ℝ := 1 / 2
  have ha : a ∈ Ioo (0 : ℝ) 1 := by norm_num [a]
  have h0a : IntervalIntegrable M volume 0 a := by
    apply hint.mono_set
    rw [uIcc_of_le ha.1.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl ha.2.le
  have ha1 : IntervalIntegrable M volume a 1 := by
    apply hint.mono_set
    rw [uIcc_of_le ha.2.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha.1.le le_rfl
  have hlowerint : 1 - a ^ 2 ≤ ∫ s in a..1, M s := by
    calc
      1 - a ^ 2 = ∫ s in a..1, 2 * s := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      _ ≤ ∫ s in a..1, M s := intervalIntegral.integral_mono_on_of_le_Ioo ha.2.le
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) ha1
        (fun s hs => hMlower s ⟨ha.1.trans hs.1, hs.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0a ha1
  change (∫ s in (0 : ℝ)..a, M s) + (∫ s in a..1, M s) = ∫ s in (0 : ℝ)..1, M s at hsplit
  unfold PriceCalculus.primitive at hFone
  have haStrict := hstrict a ha
  unfold PriceCalculus.primitive at haStrict
  linarith

omit [CompactSpace X] [BorelSpace X] in
theorem measure_inter_ball_le_of_inner (ν : Measure X) (S : Set X) (x : X)
    {a : ℝ} (ha : 0 < a) {w : ℝ≥0∞}
    (hsmall : ∀ r ∈ Ioo (0 : ℝ) a, ν (S ∩ closedBall x r) ≤ w) :
    ν (S ∩ ball x a) ≤ w := by
  let r (n : ℕ) := a - a / ((n : ℝ) + 2)
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) a := by
    have hn : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdivlt : a / ((n : ℝ) + 2) < a := div_lt_self ha hn
    have hdivpos : 0 < a / ((n : ℝ) + 2) := div_pos ha (by positivity)
    exact ⟨sub_pos.mpr hdivlt, sub_lt_self _ hdivpos⟩
  have hrmono : Monotone r := by
    intro n m hnm
    apply sub_le_sub_left (div_le_div_of_nonneg_left ha.le (by positivity) ?_)
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact add_le_add hnm' le_rfl
  have he : S ∩ ball x a = ⋃ n, S ∩ closedBall x (r n) := by
    ext z
    constructor
    · rintro ⟨hz, hza⟩
      have hd : 0 < a - dist z x := sub_pos.mpr hza
      obtain ⟨n, hn⟩ := exists_nat_gt (a / (a - dist z x))
      have hmul := (div_lt_iff₀ hd).mp hn
      have hdiv : a / ((n : ℝ) + 2) < a - dist z x :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hmul, hd])
      exact mem_iUnion.mpr ⟨n, hz, mem_closedBall.mpr (by dsimp [r]; linarith)⟩
    · intro hz
      obtain ⟨n, hS, hzn⟩ := mem_iUnion.mp hz
      exact ⟨hS, mem_ball.mpr (hzn.trans_lt (hr n).2)⟩
  rw [he, Monotone.measure_iUnion (fun n m hnm => inter_subset_inter_right _
    (closedBall_subset_closedBall (hrmono hnm)))]
  exact iSup_le fun n => hsmall _ (hr n)

private noncomputable def shortDirectionFamily (x : X) : Set (Set X) :=
  {U | U ∈ range (openTreeDirection x) ∧ RealTree.lengthMeasure X (insert x U) < 1}

private noncomputable def shortDirections (x : X) : Set X := ⋃₀ shortDirectionFamily x

private theorem measure_sUnion_directions_eq (h : TreeMetric X) (σ : Measure X)
    {x : X} (hxσ : σ {x} = 0)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z))
    {D : Set (Set X)} (hD : D ⊆ range (openTreeDirection x)) :
    σ (⋃₀ D) = RealTree.lengthMeasure X (⋃₀ D) := by
  let μ := RealTree.lengthMeasure X
  have hcount : D.Countable := (countable_range_treeDirection h.1 x).mono hD
  have hdis : D.Pairwise Disjoint := by
    intro U hU V hV hne
    obtain ⟨u, rfl⟩ := hD hU
    obtain ⟨v, rfl⟩ := hD hV
    exact treeDirection_disjoint_of_ne h.1 hne
  have hm (U) (hU : U ∈ D) : MeasurableSet U := by
    obtain ⟨u, rfl⟩ := hD hU
    exact (isOpen_treeDirection x u).measurableSet
  simp only [measure_sUnion hcount hdis hm]
  apply tsum_congr
  intro U
  obtain ⟨u, hu⟩ := hD U.property
  change σ U.val = μ U.val
  rw [← hu, ← measure_closedTreeBranch_eq σ hxσ,
    ← measure_closedTreeBranch_eq μ (skeletal_length_singleton h x)]
  exact htight u

theorem dist_le_closedTreeBranch_length (h : TreeMetric X) {x z y : X}
    (hy : y ∈ closedTreeBranch x z)
    (hfinite : RealTree.lengthMeasure X (closedTreeBranch x z) ≠ ∞) :
    dist x y ≤ (RealTree.lengthMeasure X (closedTreeBranch x z)).toReal := by
  have hs := (compactSubtree_closedTreeBranch h x z).convex x (mem_closedTreeBranch x z) y hy
  have hm := measure_mono (μ := RealTree.lengthMeasure X) hs
  rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x y).1] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hm

private theorem measure_shortDirections_le_two (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    {x : X} (hxσ : σ {x} = 0)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z)) :
    σ (shortDirections x) ≤ ENNReal.ofReal 2 ∧
      RealTree.lengthMeasure X (shortDirections x) ≤ ENNReal.ofReal 2 := by
  have hsub : shortDirections x ⊆ ball x 1 := by
    rintro y ⟨U, hU, hy⟩
    change U ∈ range (openTreeDirection x) ∧ RealTree.lengthMeasure X (insert x U) < 1 at hU
    obtain ⟨⟨z, rfl⟩, hz⟩ := hU
    rw [mem_ball, dist_comm y x]
    have hfinite := (hz.trans_le le_top).ne
    exact (dist_le_closedTreeBranch_length h (Or.inr hy : y ∈ closedTreeBranch x z) hfinite).trans_lt
      (ENNReal.lt_ofReal_iff_toReal_lt hfinite |>.mp (by simpa using hz))
  have hball : σ (ball x 1) ≤ ENNReal.ofReal 2 := by
    rw [← univ_inter (ball x 1)]
    apply measure_inter_ball_le_of_inner σ univ x zero_lt_one
    intro r hr
    rw [univ_inter]
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ _) (by norm_num)).mpr
    exact (hprice x r hr).trans ((hupper r hr).trans (by linarith [hr.2]))
  have hσ := (measure_mono hsub).trans hball
  exact ⟨hσ, (measure_sUnion_directions_eq h σ hxσ htight
    (inter_subset_left : shortDirectionFamily x ⊆ range (openTreeDirection x))).symm.trans_le hσ⟩

private theorem distinct_rigidity_branches_length_sum_le_two (h : TreeMetric X)
    (σ : Measure X) (hforbid : HasForbiddenTightSplit σ)
    {x y z : X} (hxσ : σ {x} = 0)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z))
    (hcap : ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) < ENNReal.ofReal 2)
    (hne : openTreeDirection x y ≠ openTreeDirection x z) :
    RealTree.lengthMeasure X (closedTreeBranch x y) + RealTree.lengthMeasure X
      (closedTreeBranch x z) ≤ ENNReal.ofReal 2 := by
  let μ := RealTree.lengthMeasure X
  let P := closedTreeBranch x y
  let Q := closedTreeBranch x z
  have hP := compactSubtree_closedTreeBranch h x y
  have hQ := compactSubtree_closedTreeBranch h x z
  have hsplit : PointSplit (P ∪ Q) x P Q :=
    ⟨rfl, closedTreeBranch_inter h.1 hne, hP, hQ⟩
  have hσ := measure_union_closedTreeBranches σ hxσ hne h.1 hQ.compact
  have hμ := measure_union_closedTreeBranches μ (skeletal_length_singleton h x) hne h.1 hQ.compact
  have hPQ : σ (P ∪ Q) = μ (P ∪ Q) := by
    rw [hσ, hμ, htight y, htight z]
  apply le_of_not_gt
  intro hl
  exact hforbid _ _ _ _ hsplit hPQ (hμ ▸ hl) (hcap y) (hcap z)

/-- The closed branches at a strict-contact hub have length at most one. -/
theorem rigidity_branch_length_le_one (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hforbid : HasForbiddenTightSplit σ) (hfin : RealTree.lengthMeasure X univ ≠ ∞)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    {x : X} (hxσ : σ {x} = 0)
    (hcap : ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) < ENNReal.ofReal 2)
    (htotal : σ univ = RealTree.lengthMeasure X univ)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z)) :
    ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) ≤ 1 := by
  let μ := RealTree.lengthMeasure X
  have hxzero := skeletal_length_singleton h x
  have hs := (measure_shortDirections_le_two h σ hprice hupper hxσ htight).1
  intro z
  let A := openTreeDirection x z
  let Q := Aᶜ
  have hAmeas := (isOpen_treeDirection x z).measurableSet
  by_contra! hlong
  have hpair (y : X) (hy : openTreeDirection x y ≠ A) :
      μ (closedTreeBranch x y) < 1 := by
    have hp := distinct_rigidity_branches_length_sum_le_two h σ hforbid hxσ htight hcap hy
    apply lt_of_not_ge
    intro hge
    have hlt : (1 : ℝ≥0∞) + 1 < μ (closedTreeBranch x y) + μ (closedTreeBranch x z) :=
      ENNReal.add_lt_add_of_le_of_lt (by norm_num) hge hlong
    have h₂ : (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 := by norm_num
    exact (h₂ ▸ hlt).not_ge hp
  have hsub : Q ⊆ insert x (shortDirections x) := by
    intro y hy
    by_cases hxy : y = x
    · exact Or.inl hxy
    · right
      have hyOwn := mem_own_treeDirection hxy
      have hne : openTreeDirection x y ≠ A := fun he => hy (he ▸ hyOwn)
      exact mem_sUnion_of_mem hyOwn ⟨mem_range_self y, hpair y hne⟩
  have hσQ : σ Q ≤ ENNReal.ofReal 2 := by
    have hh := (measure_mono (μ := σ) hsub)
    rw [← singleton_union] at hh
    exact hh.trans ((measure_union_le _ _).trans (by rw [hxσ, zero_add]; exact hs))
  have hσA : σ A = μ A :=
    (measure_closedTreeBranch_eq σ hxσ).symm.trans
      ((htight z).trans (measure_closedTreeBranch_eq μ hxzero))
  have hσsplit := measure_add_measure_compl (μ := σ) hAmeas
  have hμsplit := measure_add_measure_compl (μ := μ) hAmeas
  rw [htotal, hσA, ← hμsplit] at hσsplit
  have hQA : σ Q = μ Q :=
    (ENNReal.add_right_inj (((measure_mono (μ := μ) (subset_univ A)).trans_lt hfin.lt_top).ne)).mp
      hσsplit
  have hμA : μ A ≤ ENNReal.ofReal 2 :=
    (measure_closedTreeBranch_eq μ hxzero).symm.trans_le (hcap z).le
  have hμle : μ univ ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := by
    rw [← hμsplit, ← hQA]
    exact add_le_add hμA hσQ
  have hf : ENNReal.ofReal (2 : ℝ) + ENNReal.ofReal 2 < ENNReal.ofReal 8 := by norm_num
  exact (hμle.trans_lt hf).not_ge hL

/-- Given any branch, two other distinct branches have length one. -/
theorem exists_two_other_unit_branches (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : PriceCalculus.ClosedBallPrice σ M)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, M r ≤ 1 + r)
    (hL : ENNReal.ofReal 8 ≤ RealTree.lengthMeasure X univ)
    {x : X} (hxσ : σ {x} = 0)
    (hcap : ∀ z, RealTree.lengthMeasure X (closedTreeBranch x z) ≤ 1)
    (htight : ∀ z, σ (closedTreeBranch x z) = RealTree.lengthMeasure X (closedTreeBranch x z))
    (z : X) :
    ∃ a b : X, openTreeDirection x a ≠ openTreeDirection x b ∧
      openTreeDirection x a ≠ openTreeDirection x z ∧ openTreeDirection x b ≠ openTreeDirection x z ∧
      RealTree.lengthMeasure X (closedTreeBranch x a) = 1 ∧
      RealTree.lengthMeasure X (closedTreeBranch x b) = 1 := by
  let μ := RealTree.lengthMeasure X
  let F := shortDirections x ∪ closedTreeBranch x z
  have hshort := (measure_shortDirections_le_two h σ hprice hupper hxσ htight).2
  have hF : μ F ≤ ENNReal.ofReal 2 + 1 := (measure_union_le _ _).trans (add_le_add hshort (hcap z))
  have hroom (n : ℕ) (hn : n < 2) : μ F + n • (1 : ℝ≥0∞) < μ univ := by
    have hn' : (n : ℝ≥0∞) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    calc
      μ F + n • (1 : ℝ≥0∞) ≤ (ENNReal.ofReal 2 + 1) + 1 := by
        rw [nsmul_eq_mul, mul_one]
        exact add_le_add hF hn'
      _ < ENNReal.ofReal 8 := by norm_num
      _ ≤ μ univ := hL
  obtain ⟨t, hcard, hto, htinj⟩ :=
    exists_branch_markers μ (Or.inr (mem_closedTreeBranch x z) : x ∈ F) hcap hroom
  obtain ⟨a, b, hat, hbt, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < t.card)
  have hneq (y : X) (hy : y ∈ t) : openTreeDirection x y ≠ openTreeDirection x z := by
    intro he
    have hyx : y ≠ x := fun hyx => hto y hy (Or.inr (hyx.symm ▸ mem_closedTreeBranch x z))
    exact hto y hy (Or.inr (Or.inr (he ▸ mem_own_treeDirection hyx)))
  have hone (y : X) (hy : y ∈ t) : μ (closedTreeBranch x y) = 1 := by
    apply le_antisymm (hcap y)
    apply le_of_not_gt
    intro hlt
    have hyx : y ≠ x := fun hyx => hto y hy (Or.inr (hyx.symm ▸ mem_closedTreeBranch x z))
    exact hto y hy (Or.inl (mem_sUnion_of_mem (mem_own_treeDirection hyx)
      ⟨mem_range_self y, hlt⟩))
  exact ⟨a, b, fun he => hab (htinj hat hbt he), hneq a hat, hneq b hbt, hone a hat, hone b hbt⟩

end Burning
