module

public import Burning.PackingBound
public import Burning.TripleSelection
public import Mathlib.Data.Finset.Powerset

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem max_separated_finset (site : Finset X) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t : Finset X, t ⊆ site ∧ (↑t : Set X).Pairwise (fun x y => a < dist x y) ∧
      ∀ x ∈ site, ∃ c ∈ t, dist c x ≤ a := by
  classical
  let admissible := site.powerset.filter fun (t : Finset X) => (↑t : Set X).Pairwise (fun x y => a < dist x y)
  have hne : admissible.Nonempty := ⟨∅, by simp [admissible]⟩
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image admissible Finset.card hne
  have ⟨hsub, hsep⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hsub
  refine ⟨t, hsub, hsep, ?_⟩
  intro x hx
  by_contra! hnone
  have hxt : x ∉ t := fun ht => (not_lt_of_ge (by simpa using ha)) (hnone x ht)
  have hbig : insert x t ∈ admissible := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx, hsub⟩), ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with hu' | hu' <;> rcases Finset.mem_insert.mp hv with hv' | hv'
    · exact (huv (hu'.trans hv'.symm)).elim
    · rw [hu', dist_comm]
      exact hnone v hv'
    · rw [hv']
      exact hnone u hu'
    · exact hsep hu' hv' huv
  have h := htmax _ hbig
  rw [Finset.card_insert_of_notMem hxt] at h
  omega

/-- A net for sites away from `Q`, with the packing paid for by length outside
`Q`. When `Q` is empty a single isolated site may have no length budget. -/
theorem exists_site_net_of_length_sdiff [CompactSpace X] (h : TreeMetric X) {S Q : Set X}
    (hQ : Q ⊆ S) (hS : ∀ x ∈ S, ∀ y ∈ S, RealTree.segment x y ⊆ S)
    (site : Finset X) (hsite : (site : Set X) ⊆ S) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hfar : ∀ x ∈ site, ∀ q ∈ Q, a < dist x q)
    (hlen : RealTree.lengthMeasure X (S \ Q) ≤ ENNReal.ofReal L) :
    ∃ t : Finset X, t ⊆ site ∧ (∀ x ∈ site, ∃ c ∈ t, dist c x ≤ a) ∧
      (t.card : ℝ) ≤ max 1 (2 * L / a) := by
  classical
  obtain ⟨t, hts, hsep, hnet⟩ := max_separated_finset site ha.le
  refine ⟨t, hts, hnet, ?_⟩
  by_cases hcard : t.card ≤ 1
  · have hsmall : (t.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact hsmall.trans (le_max_left _ _)
  have hother (x : X) (hx : x ∈ t) : ∃ y ∈ t, y ≠ x := by
    by_contra! hh
    exact hcard (Finset.card_le_one.mpr fun y hy z hz => (hh y hy).trans (hh z hz).symm)
  have hex (x : X) (hx : x ∈ t) : ∃ y ∈ S, a / 2 ≤ dist x y := by
    by_cases hq : Q.Nonempty
    · obtain ⟨q, hq⟩ := hq
      exact ⟨q, hQ hq, by linarith [hfar x (hts hx) q hq]⟩
    · obtain ⟨y, hy, hyx⟩ := hother x hx
      exact ⟨y, hsite (hts hy), by linarith [hsep hx hy hyx.symm]⟩
  have hpoint (x : X) (hx : x ∈ t) : ∃ y ∈ S, dist x y = a / 2 := by
    obtain ⟨y, hy, hxy⟩ := hex x hx
    obtain ⟨γ, hγ⟩ := (((treeMetric_iff X).mp h) x y).1
    have htime : a / 2 ∈ Icc 0 (dist x y) := ⟨by linarith, hxy⟩
    have hp : γ (a / 2) ∈ RealTree.segment x y := by
      rw [RealTree.segment_eq_image h.1 hγ]
      exact mem_image_of_mem _ htime
    exact ⟨γ (a / 2), hS x (hsite (hts hx)) y hy hp, hγ.dist_left htime⟩
  choose! arm hArmIn hArmDist using hpoint
  let segment (x : X) := RealTree.segment x (arm x)
  let μ := RealTree.lengthMeasure X
  have hseg (x : X) (hx : x ∈ t) : segment x ⊆ S \ Q := by
    intro z hz
    have hdist := RealTree.mem_segment_iff.mp hz
    rw [hArmDist x hx] at hdist
    exact ⟨hS x (hsite (hts hx)) (arm x) (hArmIn x hx) hz, fun hzq =>
      (not_lt_of_ge (show dist x z ≤ a by linarith [dist_nonneg (x := z) (y := arm x)]))
        (hfar x (hts hx) z hzq)⟩
  have hdis : (t : Set X).PairwiseDisjoint segment := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun w hxw hyw => ?_
    have hd₁ := RealTree.mem_segment_iff.mp hxw
    have hd₂ := RealTree.mem_segment_iff.mp hyw
    rw [hArmDist x hx] at hd₁
    rw [hArmDist y hy, dist_comm y w] at hd₂
    linarith [hsep hx hy hxy, dist_triangle x w y, dist_nonneg (x := w) (y := arm x),
      dist_nonneg (x := w) (y := arm y)]
  have hsum : (∑ x ∈ t, ENNReal.ofReal (a / 2)) ≤ ENNReal.ofReal L := by
    calc
      _ = ∑ x ∈ t, μ (segment x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) x (arm x)).1, hArmDist x hx]
      _ = μ (⋃ x ∈ t, segment x) := (measure_biUnion_finset hdis
        (fun x _ => RealTree.measurableSet_segment x (arm x))).symm
      _ ≤ μ (S \ Q) := measure_mono (iUnion₂_subset hseg)
      _ ≤ _ := hlen
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by linarith)] at hsum
  have hsum := (ENNReal.ofReal_le_ofReal_iff hL).mp hsum
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ ha]
  linarith

/-- If every triple of sites inside a radius-`a` ball would be admissible,
triple-freeness and the exposed-length budget bound the number of sites. -/
theorem residual_sites_card_le_of_no_compact_triple [CompactSpace X] {I : Type*}
    (h : TreeMetric X) {S Q : Set X} (hQ : Q ⊆ S)
    (hS : ∀ x ∈ S, ∀ y ∈ S, RealTree.segment x y ⊆ S)
    (residual : Finset I) (site tip : I → X) (hsite : ∀ i ∈ residual, site i ∈ S)
    {a L ρ : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hfar : ∀ i ∈ residual, ∀ q ∈ Q, a < dist (site i) q)
    (hlen : RealTree.lengthMeasure X (S \ Q) ≤ ENNReal.ofReal L)
    (hstem : ∀ i ∈ residual, dist (tip i) (site i) ≤ ρ)
    (hfree : ∀ g : Finset I, g ⊆ residual → g.card = 3 →
      ¬ (↑g : Set I).Pairwise fun i j => dist (tip i) (tip j) ≤ 2 * ρ + 2 * a) :
    (residual.card : ℝ) ≤ 2 + 4 * L / a := by
  classical
  let siteSet := residual.image site
  have hsub : (↑siteSet : Set X) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hsite i hi
  have hfar' : ∀ x ∈ siteSet, ∀ q ∈ Q, a < dist x q := by
    intro x hx q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hfar i hi q hq
  obtain ⟨t, hts, hnet, ht⟩ := exists_site_net_of_length_sdiff h hQ hS siteSet hsub ha hL hfar' hlen
  let block (c : X) := residual.filter fun i => dist c (site i) ≤ a
  let blocks := t.image block
  have hcover : residual ⊆ blocks.biUnion id := by
    intro i hi
    obtain ⟨c, hc, hci⟩ := hnet (site i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨block c, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
      Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsmall : ∀ b ∈ blocks, (residual ∩ b).card ≤ 2 := by
    intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    apply Burning.TripleSelection.card_inter_le_two_of_no_admissible_triple
      (admissible := fun g => (↑g : Set I).Pairwise fun i j =>
        dist (tip i) (tip j) ≤ 2 * ρ + 2 * a)
    · exact fun g hcard hsub => hfree g hsub hcard
    · intro g _ hgb i hi j hj _
      obtain ⟨hir, hic⟩ := Finset.mem_filter.mp (hgb hi)
      obtain ⟨hjr, hjc⟩ := Finset.mem_filter.mp (hgb hj)
      have hh := dist_triangle4 (tip i) (site i) c (site j)
      have ht' := dist_triangle (tip i) (site j) (tip j)
      linarith [hstem i hir, hstem j hjr, dist_comm (tip j) (site j), dist_comm c (site i)]
  have hc : residual.card ≤ 2 * t.card :=
    (Burning.TripleSelection.card_le_two_mul_card_of_cover hcover hsmall).trans
      (Nat.mul_le_mul_left 2 Finset.card_image_le)
  have hc' : (residual.card : ℝ) ≤ 2 * (t.card : ℝ) := by exact_mod_cast hc
  have hratio : 0 ≤ 2 * L / a := by positivity
  have hmax : max 1 (2 * L / a) ≤ 1 + 2 * L / a := max_le (by linarith) (by linarith)
  have hcard := ht.trans hmax
  rw [show 4 * L / a = 2 * (2 * L / a) by ring]
  linarith

end Burning
