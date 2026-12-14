module

public import Burning.CompactTwoBalls
public import Burning.Explicit.ExteriorDirectionGroup
public import Burning.Explicit.LongCoreAverage
public import Burning.Explicit.TwoBallSortedMargin
public import Burning.TwoBallTree

public section

namespace Burning.ExteriorDirectionGroup

open Set Metric MeasureTheory BGW.ContinuumTrees PriceCalculus
open RealTree (segment)
open scoped ENNReal

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X]

private theorem exists_closedDirection_diameters (h : TreeMetric X) {v a : X} (ha : a ≠ v) :
    ∃ p ∈ insert v (openTreeDirection v a), ∃ q ∈ insert v (openTreeDirection v a),
      ∀ x ∈ insert v (openTreeDirection v a), ∀ y ∈ insert v (openTreeDirection v a),
        dist x y ≤ dist p q := by
  let D := insert v (openTreeDirection v a)
  have hD : IsCompact D := by
    rw [show D = closure (openTreeDirection v a) from (closure_treeDirection h ha).symm]
    exact isClosed_closure.isCompact
  have hne : D.Nonempty := ⟨v, mem_insert _ _⟩
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := (hD.prod hD).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨p, hpq.1, q, hpq.2, fun x hx y hy => isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩⟩

private theorem sorted_margin_tests (h : TreeMetric X) {v a b : X} {ξ : ℝ} (hξ : 0 < ξ)
    (ha : ξ < dist v a) (hb : ξ < dist v b)
    (hne : openTreeDirection v a ≠ openTreeDirection v b) :
    ∃ H₁ H₂ : ℝ, ∀ (c : Fin 2 → X) (r : Fin 2 → ℝ), r 1 ≤ r 0 →
      (∀ x, ∃ j, dist (c j) x ≤ r j) →
      r 0 ∉ Ico (H₁ - 2 * ξ) H₁ → r 1 ∉ Ico (H₂ - 2 * ξ) H₂ →
      r 0 ∉ Ico H₁ (H₁ + ξ) →
      ∃ c' : Fin 2 → X, (∀ x, ∃ j, dist (c' j) x ≤ r j) ∧
        ∃ j, dist (c' j) v + ξ ≤ r j := by
  have han : a ≠ v := by
    rintro rfl
    rw [dist_self] at ha
    linarith
  have hbn : b ≠ v := by
    rintro rfl
    rw [dist_self] at hb
    linarith
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_closedDirection_diameters h han
  obtain ⟨p', hp', q', hq', hpq'⟩ := exists_closedDirection_diameters h hbn
  by_cases horder : dist p' q' ≤ dist p q
  · refine ⟨dist p q / 2, dist p' q' / 2, fun c r hr hc h₁ h₂ h₃ => ?_⟩
    exact TwoBallMargin.two_ball_sorted_margin_of_outside_exceptional_intervals h hξ
      (by linarith) hne (mem_own_treeDirection han) ha (mem_own_treeDirection hbn) hb
      c r hr hc hp hq hp' hq' (by ring) (by ring) hpq hpq' h₁ h₂ h₃
  · refine ⟨dist p' q' / 2, dist p q / 2, fun c r hr hc h₁ h₂ h₃ => ?_⟩
    exact TwoBallMargin.two_ball_sorted_margin_of_outside_exceptional_intervals h hξ
      (by linarith) hne.symm (mem_own_treeDirection hbn) hb (mem_own_treeDirection han) ha
      c r hr hc hp' hq' hp hq (by ring) (by ring) hpq' hpq h₁ h₂ h₃

omit [CompactSpace X] in
private theorem subtype_directions_ne {S : Set X} {v a b : S} (h : TreeMetric X) (han : a ≠ v)
    (hne : openTreeDirection (v : X) (a : X) ≠ openTreeDirection (v : X) (b : X)) :
    openTreeDirection v a ≠ openTreeDirection v b := by
  intro he
  have ha : a ∈ openTreeDirection v b := he ▸ mem_own_treeDirection han
  have ha' : (a : X) ∈ openTreeDirection (v : X) (b : X) := by
    simpa only [openTreeDirection, Set.mem_ofPred_eq, Metric.gromovProduct_eq,
      Subtype.dist_eq] using ha
  exact hne (treeDirection_eq_of_mem h.1 ha').symm

variable [MeasurableSpace X] [BorelSpace X]

private theorem branch_dist_le (h : TreeMetric X) {S : Set X} {v a x y : X}
    (hSconv : ∀ p ∈ S, ∀ q ∈ S, segment p q ⊆ S) (hv : v ∈ S)
    (hx : x ∈ S ∩ insert v (openTreeDirection v a))
    (hy : y ∈ S ∩ insert v (openTreeDirection v a))
    (hfin : RealTree.lengthMeasure X S ≠ ∞) :
    dist x y ≤ (RealTree.lengthMeasure X (treeDirection S v a)).toReal := by
  let μ := RealTree.lengthMeasure X
  have heq : S ∩ insert v (openTreeDirection v a) = {v} ∪ treeDirection S v a := by
    ext p
    change (p ∈ S ∧ (p = v ∨ p ∈ openTreeDirection v a)) ↔
      p = v ∨ (p ∈ S ∧ p ∈ openTreeDirection v a)
    constructor
    · rintro ⟨hp, he | hd⟩
      · exact Or.inl he
      · exact Or.inr ⟨hp, hd⟩
    · rintro (rfl | ⟨hp, hd⟩)
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨hp, Or.inr hd⟩
  have hseg : segment x y ⊆ S ∩ insert v (openTreeDirection v a) :=
    subset_inter (hSconv x hx.1 y hy.1) (segment_subset_closedTreeDirection h.1 hx.2 hy.2)
  have hmono := measure_mono (μ := μ) hseg
  rw [RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x y).1, heq] at hmono
  have hunion := measure_union_le (μ := μ) ({v} : Set X) (treeDirection S v a)
  rw [skeletal_length_singleton h v, zero_add] at hunion
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))).mp (hmono.trans hunion)

private theorem exists_two_deep_points (h : TreeMetric X) {S : Set X} {v w : X}
    (hv : v ∈ S) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    (hSfin : RealTree.lengthMeasure X S ≠ ∞)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    {η δ : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : δ ≤ 3 * η ^ 2)
    (hupper : M (1 - 77 * η) ≤ 2 - 76 * η)
    (hshort : ∀ a ∈ S, a ≠ v → openTreeDirection v a ≠ openTreeDirection v w →
      (RealTree.lengthMeasure X (treeDirection S v a)).toReal < 2 - 160 * η)
    (G : ShortExteriorGroup S v w σ η δ) :
    ∃ a ∈ G.carrier, ∃ b ∈ G.carrier,
      6 * η < dist v a ∧ 6 * η < dist v b ∧
      openTreeDirection v a ≠ openTreeDirection v b := by
  have hvG : v ∈ G.carrier := by
    rw [G.carrier_eq]
    exact mem_rootedGroup_iff.mpr (Or.inl rfl)
  have hwidth (a : X) (ha : a ∈ G.carrier) (han : a ≠ v) :
      (RealTree.lengthMeasure X (treeDirection S v a)).toReal < 2 - 160 * η := by
    have haOut := G.carrier_exterior ha
    refine hshort a haOut.1 han fun he => haOut.2 ⟨haOut.1, ?_⟩
    change a ∈ openTreeDirection v w
    rw [← he]
    exact mem_own_treeDirection han
  have hav (a : X) (ha : a ∈ G.carrier) : dist v a ≤ 2 - 160 * η := by
    by_cases han : a = v
    · rw [han, dist_self]
      linarith
    · exact (branch_dist_le h hSconv hv ⟨hv, mem_insert _ _⟩
          ⟨(G.carrier_exterior ha).1, mem_insert_of_mem _ (mem_own_treeDirection han)⟩
          hSfin).trans (hwidth a ha han).le
  by_contra hdeep
  have hpairs (a : X) (ha : a ∈ G.carrier) (b : X) (hb : b ∈ G.carrier) :
      dist a b ≤ 2 * (1 - 77 * η) := by
    by_cases han : a = v
    · rw [han]
      linarith [hav b hb]
    by_cases hbn : b = v
    · rw [hbn, dist_comm a v]
      linarith [hav a ha]
    by_cases he : openTreeDirection v a = openTreeDirection v b
    · have hba : b ∈ openTreeDirection v a := he.symm ▸ mem_own_treeDirection hbn
      have h := branch_dist_le h hSconv hv
        ⟨(G.carrier_exterior ha).1, mem_insert_of_mem _ (mem_own_treeDirection han)⟩
        ⟨(G.carrier_exterior hb).1, mem_insert_of_mem _ hba⟩ hSfin
      linarith [hwidth a ha han]
    · by_cases haDepth : 6 * η < dist v a
      · have hbDepth : dist v b ≤ 6 * η :=
          le_of_not_gt fun h => hdeep ⟨a, ha, b, hb, haDepth, h, he⟩
        linarith [dist_triangle a v b, dist_comm a v, hav a ha]
      · linarith [dist_triangle a v b, dist_comm a v, hav b hb, le_of_not_gt haDepth]
  let : CompactSpace G.carrier := isCompact_iff_compactSpace.mp G.carrier_subtree.compact
  have htree := treeMetric_subtype h G.carrier_subtree.convex
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le htree
    (S := univ) (show (univ : Set G.carrier).Nonempty from ⟨⟨v, hvG⟩, mem_univ _⟩)
    (fun a _ b _ => hpairs a a.property b b.property)
  have hcov : G.carrier ⊆ closedBall (c : X) (1 - 77 * η) := by
    intro a ha
    have hh := Metric.mem_closedBall.mp (hc (show (⟨a, ha⟩ : G.carrier) ∈ univ from mem_univ _))
    apply Metric.mem_closedBall.mpr
    simpa only [Subtype.dist_eq, mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hh
  have hmass := (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hcov)).trans
    (hprice c (G.carrier_exterior c.property).1 _ ⟨by linarith, by linarith⟩)
  have hδlin : δ ≤ 3 / 100000 * η := by
    nlinarith only [hδ, mul_le_mul_of_nonneg_left hηsmall hη.le]
  linarith only [hmass, hupper, G.mass_lower, G.length_lower, hδlin, hη]

omit [CompactSpace X] [BorelSpace X] in
private theorem mass_le_of_two_ball_cover (σ : Measure X) [IsFiniteMeasure σ]
    {S T : Set X} {M : ℝ → ℝ}
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    {c d : X} (hc : c ∈ S) (hd : d ∈ S) {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hcover : T ⊆ closedBall c r ∪ closedBall d s) : (σ T).toReal ≤ M r + M s := by
  have hle := (measure_mono hcover).trans (measure_union_le (μ := σ) (closedBall c r) (closedBall d s))
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top σ _, measure_ne_top σ _⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at hreal
  exact hreal.trans (add_le_add (hprice c hc r hr) (hprice d hd s hs))

private theorem shortGroup_price_contradiction (h : TreeMetric X) {S : Set X} {v w : X}
    (hv : v ∈ S) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    (hSfin : RealTree.lengthMeasure X S ≠ ∞)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hmono : Monotone M)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (hbudget : primitive M 1 ≤ 1) {η δ z : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η ^ 2)
    (hupper : M (1 - 77 * η) ≤ 2 - 76 * η)
    (hshort : ∀ a ∈ S, a ≠ v → openTreeDirection v a ≠ openTreeDirection v w →
      (RealTree.lengthMeasure X (treeDirection S v a)).toReal < 2 - 160 * η)
    {E : Set X} (hE : MeasurableSet E) (hEin : E ⊆ treeDirection S v w)
    (hEnear : ∀ x ∈ E, dist v x ≤ 6 * η) (hEmeasure : 6 * η - 2 * z ≤ (σ E).toReal)
    (hEmargin : η ≤ 6 * η - 2 * z) (G : ShortExteriorGroup S v w σ η δ) : False := by
  let μ := RealTree.lengthMeasure X
  let ℓ := (μ G.carrier).toReal
  let m := (σ G.carrier).toReal
  let ε := 2 - 75 * η
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hℓ : 0 < ℓ := hε.trans_le G.length_lower
  have hvSides : v ∈ G.left ∩ G.right := by rw [G.split.inter_eq]; exact mem_singleton _
  have hleft : G.left ⊆ G.carrier := by rw [← G.split.union_eq]; exact subset_union_left
  have hright : G.right ⊆ G.carrier := by rw [← G.split.union_eq]; exact subset_union_right
  have hGS : G.carrier ⊆ S := G.carrier_exterior.trans sdiff_subset
  have hGfin : μ G.carrier ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono hGS)
  have hleftLen : μ G.left ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hGfin (measure_mono hleft))]
    exact ENNReal.ofReal_le_ofReal G.left_length.le
  have hrightLen : μ G.right ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hGfin (measure_mono hright))]
    exact ENNReal.ofReal_le_ofReal G.right_length.le
  have hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y], FiniteSpanTwoBallSplit Y := by
    intro Y _ _ _ _
    exact fun ht => finite_span_two_ball_of_split ht
  obtain ⟨A, B, hB, hBA, hsum, hA, hABℓ, ⟨center, hcG, hsingle⟩, hsplitCover⟩ :=
    CompactTwoBalls.compact_two_ball_of_split hfinite h G.carrier_subtree.compact
      G.split.left_subtree.compact G.split.right_subtree.compact G.split.union_eq.symm
      G.carrier_subtree.convex G.split.left_subtree.convex G.split.right_subtree.convex
      hvSides.1 hvSides.2 hℓ (ENNReal.ofReal_toReal hGfin).symm hε.le hleftLen hrightLen
  let q := min 1 (A + B)
  have hqsum : q ≤ A + B := min_le_right _ _
  have hq1 : q ≤ 1 := min_le_left _ _
  have hq : 0 < q := lt_min zero_lt_one (by linarith)
  have hqℓ : q ≤ ℓ := by linarith
  have hcoverq (s : ℝ) (hs : s ∈ Ioo q 1) : m ≤ M s := by
    have hsumle : A + B ≤ s := ((min_lt_iff.mp hs.1).resolve_left (not_lt_of_ge hs.2.le)).le
    have hcov := hsingle.trans (closedBall_subset_closedBall hsumle)
    exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hcov)).trans
      (hprice center (hGS hcG) s ⟨hq.trans hs.1, hs.2⟩)
  let : CompactSpace G.carrier := isCompact_iff_compactSpace.mp G.carrier_subtree.compact
  have htree := treeMetric_subtype h G.carrier_subtree.convex
  have hvG : v ∈ G.carrier := hleft hvSides.1
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hH (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) q) : 0 ≤ primitive M t - t ^ 2 * m / ℓ := by
    have hquad := mass_bound_subtree_of_finiteAtomic h G.carrier_subtree.compact
      ⟨v, hvG⟩ G.carrier_subtree.convex σ (fun c hc => hprice c (hGS hc)) hInt
      (finiteAtomicEstimate htree) hGfin ht.1 (ht.2.trans hq1) (by linarith [ht.2, hqsum, hABℓ])
    exact sub_nonneg.mpr ((div_le_iff₀ hℓ).mpr (by
      simpa only [mul_comm (t ^ 2) m, mul_comm (primitive M t) ℓ] using hquad))
  have hslack := PriceSlack.excess_le_of_monotone M hmono hℓ hq.le hq1 hqℓ hδ
    G.mass_lower hbudget hcoverq
  have hqnear := PriceSlack.one_sub_le_of_slack (le_max_right (2 - ℓ) 0) hη.le hδsmall
    ((hH q ⟨hq, le_rfl⟩).trans hslack)
  have hAη : A ≤ 1 - 75 * η / 2 := by dsimp [ε] at hA; linarith
  have hgap := PriceSlack.averagedRadii_gap hη (hηsmall.trans (by norm_num)) G.length_lower
    hsum hB hAη hqnear
  have hgapPos : 0 < (if 2 ≤ ℓ then 35 * η else 1 / 4) := by split <;> positivity
  have hAq := sub_pos.mp (hgapPos.trans_le hgap)
  have hBq := hBA.trans_lt hAq
  let R (y : ℝ) : Fin 2 → ℝ := ![A + y * (q - A), A - y * (q - B)]
  have hradii (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      R y 0 ∈ Ioo (0 : ℝ) 1 ∧ R y 1 ∈ Ioo (0 : ℝ) 1 ∧ R y 1 ≤ R y 0 := by
    have hA0 : 0 < A := by linarith
    have h1 := mul_pos hy.1 (sub_pos.mpr hAq)
    have h2 := mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hAq)
    have h3 := mul_pos hy.1 (sub_pos.mpr hBq)
    have h4 := mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hBq)
    change (A + y * (q - A)) ∈ Ioo (0 : ℝ) 1 ∧
      (A - y * (q - B)) ∈ Ioo (0 : ℝ) 1 ∧ A - y * (q - B) ≤ A + y * (q - A)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hcover (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ∃ c : Fin 2 → G.carrier, ∀ x : G.carrier, ∃ j, dist (c j) x ≤ R y j := by
    have ht : 0 ≤ y * (q - A) := mul_nonneg hy.1.le (sub_nonneg.mpr hAq.le)
    have htB : y * (q - A) ≤ B := by
      have h := mul_le_mul_of_nonneg_right hy.2.le (sub_nonneg.mpr hAq.le)
      rw [one_mul] at h
      linarith
    have hr₂ : B - y * (q - A) ≤ A - y * (q - B) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr hy.2.le)]
    obtain ⟨c, hc, d, hd, hcd⟩ := hsplitCover _ ht htB
    let cj : Fin 2 → G.carrier := ![⟨c, hc⟩, ⟨d, hd⟩]
    refine ⟨cj, fun x => ?_⟩
    rcases hcd x.property with hx | hx
    · refine ⟨0, ?_⟩
      change dist c (x : X) ≤ A + y * (q - A)
      simpa only [dist_comm c (x : X)] using mem_closedBall.mp hx
    · refine ⟨1, ?_⟩
      change dist d (x : X) ≤ A - y * (q - B)
      have hxd := mem_closedBall.mp hx
      rw [dist_comm (x : X) d] at hxd
      exact hxd.trans hr₂
  have hsub {T : Set X} (c : Fin 2 → G.carrier) {r : Fin 2 → ℝ}
      (hc : ∀ x : G.carrier, ∃ j, dist (c j) x ≤ r j)
      (hT : ∀ x ∈ T, ∃ j, dist (c j : X) x ≤ r j) :
      G.carrier ∪ T ⊆ closedBall (c 0 : X) (r 0) ∪ closedBall (c 1 : X) (r 1) := by
    intro x hx
    have hex : ∃ j, dist (c j : X) x ≤ r j := by
      rcases hx with hx | hx
      · exact hc ⟨x, hx⟩
      · exact hT x hx
    obtain ⟨j, hj⟩ := hex
    fin_cases j
    · exact Or.inl (mem_closedBall.mpr ((dist_comm x (c 0 : X)).trans_le hj))
    · exact Or.inr (mem_closedBall.mpr ((dist_comm x (c 1 : X)).trans_le hj))
  have hcost (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : m ≤ M (R y 0) + M (R y 1) := by
    obtain ⟨c, hc⟩ := hcover y hy
    have hu := hsub (T := ∅) c hc (by simp)
    rw [union_empty] at hu
    exact mass_le_of_two_ball_cover σ hprice (hGS (c 0).property) (hGS (c 1).property)
      (hradii y hy).1 (hradii y hy).2.1 hu
  obtain ⟨a, ha, b, hb, had, hbd, hab⟩ :=
    exists_two_deep_points h hv hSconv hSfin σ hprice hη hηsmall hδsmall hupper hshort G
  let v' : G.carrier := ⟨v, hvG⟩
  let a' : G.carrier := ⟨a, ha⟩
  let b' : G.carrier := ⟨b, hb⟩
  have han : a' ≠ v' := by
    intro he
    have he' : a = v := congrArg Subtype.val he
    rw [he', dist_self] at had
    linarith
  have hξ : 0 < 6 * η := by positivity
  obtain ⟨H₁, H₂, htests⟩ := sorted_margin_tests htree hξ
    (v := v') (a := a') (b := b') had hbd (subtype_directions_ne h han hab)
  have hdis : Disjoint G.carrier E := disjoint_left.mpr fun x hx hxE =>
    (G.carrier_exterior hx).2 (hEin hxE)
  have hgood (y : ℝ)
      (hy : y ∈ Ioo (0 : ℝ) 1 \ MarginAverage.exceptionalParameters A B q H₁ H₂ (6 * η)) :
      6 * η - 2 * z ≤ M (R y 0) + M (R y 1) - m := by
    obtain ⟨c, hc⟩ := hcover y hy.1
    have hexc : R y 0 ∉ Ico (H₁ - 2 * (6 * η)) H₁ ∧
        R y 1 ∉ Ico (H₂ - 2 * (6 * η)) H₂ ∧ R y 0 ∉ Ico H₁ (H₁ + 6 * η) :=
      ⟨fun h => hy.2 ⟨hy.1, Or.inl (Or.inl h)⟩,
        fun h => hy.2 ⟨hy.1, Or.inl (Or.inr h)⟩,
        fun h => hy.2 ⟨hy.1, Or.inr h⟩⟩
    obtain ⟨c', hc', j, hj⟩ :=
      htests c (R y) (hradii y hy.1).2.2 hc hexc.1 hexc.2.1 hexc.2.2
    have hEcover (x : X) (hx : x ∈ E) : ∃ j, dist (c' j : X) x ≤ R y j := by
      refine ⟨j, ?_⟩
      change dist (c' j : X) v + 6 * η ≤ R y j at hj
      linarith [dist_triangle (c' j : X) v x, hEnear x hx]
    have hmass := mass_le_of_two_ball_cover σ hprice (hGS (c' 0).property) (hGS (c' 1).property)
      (hradii y hy.1).1 (hradii y hy.1).2.1 (hsub c' hc' hEcover)
    rw [measure_union hdis hE, ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at hmass
    change m + (σ E).toReal ≤ _ at hmass
    linarith only [hmass, hEmeasure]
  exact PriceSlack.twoRadius_contradiction M hmono hη hηsmall hδ hδsmall hℓ G.length_lower
    G.mass_lower hsum hB hBA hAη hq hq1 hqℓ hqsum hbudget hcoverq hH hcost hEmargin hgood

/-- Appendix B.2's long exterior direction, provided a measurable set of
inward mass is within `6 * η` of the core endpoint. The mass is measured by the
same `σ` used to price the covering balls. -/
theorem exists_longExteriorDirection_of_nearMass (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) {S : Set X} (hSpan : S = span x) (hS : IsCompact S)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    {L : ℝ} (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (h8 : 8 < L)
    {v w : X} (hv : v ∈ lengthCore S L) (hw : w ∈ S)
    {η δ z : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 100000) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 3 * η ^ 2)
    (σ : Measure X) [IsFiniteMeasure σ] (hsat : L - δ ≤ (σ S).toReal)
    {M : ℝ → ℝ} (hmono : Monotone M) (hbudget : primitive M 1 ≤ 1)
    (hprice : ∀ c ∈ S, ∀ r ∈ Ioo (0 : ℝ) 1, (σ (closedBall c r)).toReal ≤ M r)
    (hupper : M (1 - 77 * η) ≤ 2 - 76 * η)
    {E : Set X} (hE : MeasurableSet E) (hEin : E ⊆ treeDirection S v w)
    (hEnear : ∀ a ∈ E, dist v a ≤ 6 * η) (hEmeasure : 6 * η - 2 * z ≤ (σ E).toReal)
    (hEmargin : η ≤ 6 * η - 2 * z) :
    ∃ a ∈ S, a ≠ v ∧ openTreeDirection v a ≠ openTreeDirection v w ∧
      2 - 160 * η ≤ (RealTree.lengthMeasure X (treeDirection S v a)).toReal := by
  by_contra! hshort
  have hSfin : RealTree.lengthMeasure X S ≠ ∞ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmono.intervalIntegrable
  have hbound := compactSubtreeMassBound_of_price h hSfin σ hprice hInt hbudget
  obtain ⟨G⟩ := exists_shortExteriorDirectionGroup h x hSpan hS hSconv hL h8 hv hw
    hη hηsmall σ hsat hbound hshort
  exact shortGroup_price_contradiction h hv.1 hSconv hSfin σ hmono hprice hbudget
    hη hηsmall hδ hδsmall hupper hshort hE hEin hEnear hEmeasure hEmargin G

end Burning.ExteriorDirectionGroup
