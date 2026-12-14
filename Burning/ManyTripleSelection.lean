/-
The homogeneous disjoint-triple selection from §7.4.

Two greedy stages first look for pair groups and then for compact triples.
If both stages fall short, a maximal close-pair matching and the isolated-region
construction reduce the assertion to the residual length budget.
-/
module

public import Burning.LargeLabelGroups
public import Burning.TripleResidualBudget
public import Mathlib.Tactic.Linarith
public meta import Lean.Elab.Tactic.Omega

public section

namespace Burning.ManyTripleSelection

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open TripleSelectionGeometry
open scoped BigOperators

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype I] [DecidableEq I]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I] in
/-- At zero charge, separation of distinct tips rules out every pair group. -/
theorem not_pairGroup_of_beta_eq_zero {mark : I → X} {R ρ P beta : ℝ}
    (hrho : ρ = R + beta / 2) (hbeta : beta = 0)
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → 2 * R < dist (mark i) (mark j))
    (g : Finset I) : ¬ PairGroup mark R ρ P g := by
  rintro ⟨x, _hx, y, _hy, z, _hz, hxy, _hxz, _hyz, hclose, _hzx, _hzy⟩
  have h := hsep hxy
  rw [hrho, hbeta] at hclose
  norm_num at hclose
  linarith

/-- Select exactly `n + H` pairwise-disjoint triples of one kind, avoiding the
initial exclusions.  Here `n = 1000 * H`, as in the numerical allocation. -/
theorem exists_disjoint_homogeneous_triples_of_rank_bound (tree : TreeMetric X) (mark : I → X)
    {R ρ P k : ℝ} {n H : ℕ} (hn : n = 1000 * H)
    (hP : 0 < P) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (hRρ : ρ < 2 * R) (h7P : 7 * P ≤ R)
    (hk : 100 ≤ k) (hH : (H : ℝ) ≤ k / 10 ^ 12)
    (hcard : k - H ≤ (Fintype.card I : ℝ))
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hlen : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (Fintype.card I : ℝ) * ρ ≤ P * k / 100)
    (excluded : Finset I) (hexcluded : excluded.card ≤ 102 * H) :
    ∃ selected : Finset (Finset I),
      selected ⊆ (Finset.univ \ excluded).powersetCard 3 ∧
      (selected : Set (Finset I)).PairwiseDisjoint id ∧
      selected.card = n + H ∧
      ((∀ g ∈ selected, PairGroup mark R ρ P g) ∨
        (∀ g ∈ selected, CompactGroup mark ρ P g)) := by
  classical
  let N := n + H
  let original := Finset.univ \ excluded
  let pairCandidates := original.powersetCard 3 |>.filter (PairGroup mark R ρ P)
  obtain ⟨pairs, hpairsSub, hpairsDisj, _hpairsCard, hpairsMax⟩ :=
    TripleSelection.exists_maximal_disjoint_triples pairCandidates
      (fun g hg => (mem_powersetCard.mp (mem_filter.mp hg).1).2)
  by_cases hpairsEnough : N ≤ pairs.card
  · obtain ⟨chosen, hchosenSub, hchosenCard⟩ := exists_subset_card_eq hpairsEnough
    refine ⟨chosen, ?_, ?_, hchosenCard, Or.inl ?_⟩
    · exact hchosenSub.trans (fun g hg => (mem_filter.mp (hpairsSub hg)).1)
    · intro a ha b hb hab
      exact hpairsDisj (hchosenSub ha) (hchosenSub hb) hab
    · intro g hg
      exact (mem_filter.mp (hpairsSub (hchosenSub hg))).2
  have hpairsSmall : pairs.card < N := by omega
  let firstExcluded := excluded ∪ pairs.biUnion id
  let remaining := Finset.univ \ firstExcluded
  let compactCandidates := remaining.powersetCard 3 |>.filter (CompactGroup mark ρ P)
  obtain ⟨compacts, hcompactsSub, hcompactsDisj, _hcompactsCard, hcompactsMax⟩ :=
    TripleSelection.exists_maximal_disjoint_triples compactCandidates
      (fun g hg => (mem_powersetCard.mp (mem_filter.mp hg).1).2)
  by_cases hcompactsEnough : N ≤ compacts.card
  · obtain ⟨chosen, hchosenSub, hchosenCard⟩ := exists_subset_card_eq hcompactsEnough
    refine ⟨chosen, ?_, ?_, hchosenCard, Or.inr ?_⟩
    · intro g hg
      have hgmem := (mem_filter.mp (hcompactsSub (hchosenSub hg))).1
      refine mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp hgmem).2⟩
      intro x hx
      have hxrem := (mem_powersetCard.mp hgmem).1 hx
      have hxrem' := mem_sdiff.mp hxrem
      exact mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxe => hxrem'.2 (mem_union_left _ hxe)⟩
    · intro a ha b hb hab
      exact hcompactsDisj (hchosenSub ha) (hchosenSub hb) hab
    · intro g hg
      exact (mem_filter.mp (hcompactsSub (hchosenSub hg))).2
  have hcompactsSmall : compacts.card < N := by omega
  have hunionDisj : ((pairs ∪ compacts : Finset (Finset I)) : Set (Finset I)).PairwiseDisjoint id := by
    intro a ha b hb hab
    change a ∈ pairs ∪ compacts at ha
    change b ∈ pairs ∪ compacts at hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hpairsDisj ha hb hab
    · apply Finset.disjoint_left.mpr
      intro x hxa hxb
      have hbsub := (mem_powersetCard.mp (mem_filter.mp (hcompactsSub hb)).1).1
      have hxrem := mem_sdiff.mp (hbsub hxb)
      exact hxrem.2 (mem_union_right excluded (mem_biUnion.mpr ⟨a, ha, hxa⟩))
    · apply Finset.disjoint_left.mpr
      intro x hxa hxb
      have hasub := (mem_powersetCard.mp (mem_filter.mp (hcompactsSub ha)).1).1
      have hxrem := mem_sdiff.mp (hasub hxa)
      exact hxrem.2 (mem_union_right excluded (mem_biUnion.mpr ⟨b, hb, hxb⟩))
    · exact hcompactsDisj ha hb hab
  have hunionCards : ∀ g ∈ pairs ∪ compacts, g.card = 3 := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact (mem_powersetCard.mp (mem_filter.mp (hpairsSub hg)).1).2
    · exact (mem_powersetCard.mp (mem_filter.mp (hcompactsSub hg)).1).2
  let totalExcluded := excluded ∪ (pairs ∪ compacts).biUnion id
  let available := Finset.univ \ totalExcluded
  have havailableOriginal : available ⊆ original := by
    intro x hx
    have hx' := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxe => hx'.2 (mem_union_left _ hxe)⟩
  have havailableRemaining : available ⊆ remaining := by
    intro x hx
    have hx' := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hxe
    apply hx'.2
    rcases mem_union.mp hxe with hxe | hxp
    · exact mem_union_left _ hxe
    · obtain ⟨g, hg, hxg⟩ := mem_biUnion.mp hxp
      exact mem_union_right _ (mem_biUnion.mpr ⟨g, mem_union_left compacts hg, hxg⟩)
  have hnoPairGroup : ∀ g : Finset I, g.card = 3 → g ⊆ available →
      ¬ PairGroup mark R ρ P g := by
    intro g hgcard hgsub hg
    have hgmem : g ∈ pairCandidates := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hgsub.trans havailableOriginal, hgcard⟩, hg⟩
    apply hpairsMax g hgmem
    apply Finset.disjoint_left.mpr
    intro x hxg hxused
    have hxnot := (mem_sdiff.mp (hgsub hxg)).2
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxused
    exact hxnot (mem_union_right _
      (mem_biUnion.mpr ⟨j, mem_union_left compacts hj, hxj⟩))
  have hnoCompact : ∀ g : Finset I, g.card = 3 → g ⊆ available →
      ¬ CompactGroup mark ρ P g := by
    intro g hgcard hgsub hg
    have hgmem : g ∈ compactCandidates := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hgsub.trans havailableRemaining, hgcard⟩, hg⟩
    apply hcompactsMax g hgmem
    apply Finset.disjoint_left.mpr
    intro x hxg hxused
    have hxnot := (mem_sdiff.mp (hgsub hxg)).2
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxused
    exact hxnot (mem_union_right _
      (mem_biUnion.mpr ⟨j, mem_union_right pairs hj, hxj⟩))
  have htotalNat : totalExcluded.card < 7000 * H := by
    have ht := TripleSelection.excluded_card_lt_of_two_stage_bound
      (excluded := excluded) hunionDisj hunionCards hpairsSmall hcompactsSmall
    change totalExcluded.card < excluded.card + 6 * N at ht
    dsimp only [N] at ht
    omega
  have htotalReal : (totalExcluded.card : ℝ) < 7000 * (H : ℝ) := by
    exact_mod_cast htotalNat
  let close : I → I → Prop := fun i j => dist (mark i) (mark j) ≤ 2 * ρ
  let matching := (LargeLabelGroups.exists_maximal_closePairMatching available close).some
  let matchedSites := matching.pairs.biUnion id
  let unmatched := available \ matchedSites
  have hpartition : available.card + totalExcluded.card = Fintype.card I := by
    simpa only [available, card_univ] using
      (card_sdiff_add_card_eq_card (s := totalExcluded) (t := Finset.univ) (subset_univ _))
  have hthree : 3 ≤ available.card := by
    have hpReal : (available.card : ℝ) + totalExcluded.card = Fintype.card I := by
      exact_mod_cast hpartition
    have hsmall : (7001 : ℝ) * H ≤ 7001 * k / 10 ^ 12 := by
      simpa only [mul_div_assoc] using
        (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 7001))
    norm_num at hsmall
    have hr : (3 : ℝ) < available.card := by linarith
    exact_mod_cast (show (3 : ℝ) ≤ available.card by linarith)
  have havailableNonempty : available.Nonempty := card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := havailableNonempty
  choose p q hpq hpairEq using fun s : {s : Finset I // s ∈ matching.pairs} =>
    card_eq_two.mp (matching.pair_card s.val s.property)
  have hpSelf (s : {s : Finset I // s ∈ matching.pairs}) : p s ∈ s.val := by
    rw [hpairEq s]
    simp
  have hqSelf (s : {s : Finset I // s ∈ matching.pairs}) : q s ∈ s.val := by
    rw [hpairEq s]
    simp
  have hpAvailable (s : {s : Finset I // s ∈ matching.pairs}) : p s ∈ available :=
    matching.pairs_subset s.val s.property (hpSelf s)
  have hqAvailable (s : {s : Finset I // s ∈ matching.pairs}) : q s ∈ available :=
    matching.pairs_subset s.val s.property (hqSelf s)
  have hpMatched (s : {s : Finset I // s ∈ matching.pairs}) : p s ∈ matchedSites := by
    exact mem_biUnion.mpr ⟨s.val, s.property, hpSelf s⟩
  have hqMatched (s : {s : Finset I // s ∈ matching.pairs}) : q s ∈ matchedSites := by
    exact mem_biUnion.mpr ⟨s.val, s.property, hqSelf s⟩
  have hcross (s t : {s : Finset I // s ∈ matching.pairs}) (hst : s ≠ t)
      {x y : I} (hx : x ∈ s.val) (hy : y ∈ t.val) : x ≠ y := by
    intro hxy
    have hd : Disjoint s.val t.val := matching.pairwise_disjoint s.property t.property
      (fun h => hst (Subtype.ext h))
    exact disjoint_left.mp hd hx (by rwa [hxy])
  have hpairDistinct (s t : {s : Finset I // s ∈ matching.pairs}) (hst : s ≠ t) :
      p s ≠ p t ∧ p s ≠ q t ∧ q s ≠ p t ∧ q s ≠ q t :=
    ⟨hcross s t hst (hpSelf s) (hpSelf t), hcross s t hst (hpSelf s) (hqSelf t),
      hcross s t hst (hqSelf s) (hpSelf t), hcross s t hst (hqSelf s) (hqSelf t)⟩
  have hclose (s : {s : Finset I // s ∈ matching.pairs}) :
      dist (mark (p s)) (mark (q s)) ≤ 2 * ρ := by
    obtain ⟨x, hx, y, hy, hxy, hxyclose⟩ := matching.pair_close s.val s.property
    change dist (mark x) (mark y) ≤ 2 * ρ at hxyclose
    rw [hpairEq s] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hxyclose
    · simpa only [dist_comm] using hxyclose
    · exact (hxy rfl).elim
  have hnoPair (s : {s : Finset I // s ∈ matching.pairs}) (z : I)
      (hz : z ∈ available) (hzp : z ≠ p s) (hzq : z ≠ q s) :
      2 * R + 100 * P < dist (mark z) (mark (p s)) ∨
        2 * R + 100 * P < dist (mark z) (mark (q s)) := by
    by_contra! hfar
    have hgsub : ({p s, q s, z} : Finset I) ⊆ available := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpAvailable s
      · exact hqAvailable s
      · exact hz
    have hgcard : ({p s, q s, z} : Finset I).card = 3 :=
      card_eq_three.mpr ⟨p s, q s, z, hpq s, hzp.symm, hzq.symm, rfl⟩
    apply hnoPairGroup _ hgcard hgsub
    refine ⟨p s, by simp, q s, by simp, z, by simp, hpq s, hzp.symm, hzq.symm,
      hclose s, hfar.1, hfar.2⟩
  have hthirdCard : 3 ≤ Fintype.card {i : I // i ∈ available} := by
    simpa using hthree
  choose third hthirdp hthirdq using fun s : {s : Finset I // s ∈ matching.pairs} =>
    IsolatedMatchedRegions.exists_third_of_three_le_card hthirdCard
      ⟨p s, hpAvailable s⟩ ⟨q s, hqAvailable s⟩
  have hthirdAvailable (s : {s : Finset I // s ∈ matching.pairs}) :
      (third s : I) ∈ available := (third s).property
  have hthirdp' (s : {s : Finset I // s ∈ matching.pairs}) : (third s : I) ≠ p s :=
    fun h => hthirdp s (Subtype.ext h)
  have hthirdq' (s : {s : Finset I // s ∈ matching.pairs}) : (third s : I) ≠ q s :=
    fun h => hthirdq s (Subtype.ext h)
  have hunmatchedEligible (z : I)
      (hz : IsolatedMatchedRegions.IsUnmatched p q
        (fun e : {i : I // i ∈ totalExcluded} => e.val) z) : z ∈ available := by
    refine mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hzex
    exact hz.2 ⟨z, hzex⟩ rfl
  have hexcludedPair (e : {i : I // i ∈ totalExcluded})
      (s : {s : Finset I // s ∈ matching.pairs}) : e.val ≠ p s ∧ e.val ≠ q s := by
    constructor
    · intro h
      exact (mem_sdiff.mp (hpAvailable s)).2 (h ▸ e.property)
    · intro h
      exact (mem_sdiff.mp (hqAvailable s)).2 (h ▸ e.property)
  have hother (e : {i : I // i ∈ totalExcluded}) : e.val ≠ a0 := by
    intro h
    exact (mem_sdiff.mp ha0).2 (h ▸ e.property)
  have hR : 0 ≤ R := by linarith
  obtain ⟨M, E, hQsub, _hQdisj, hQfar, _hQlenEq, hQlen⟩ :=
    IsolatedMatchedRegions.exists_isolatedMatchedAndExcluded
      (mark := mark) (R := R) (ρ := ρ) (P := P)
      tree (indexedTreeSpan_convex tree mark)
      (indexedTreeSpan_lengthMeasure_ne_top tree mark) (indexedTreeSpan_mark_mem mark)
      hP hR hρ hρR h7P p q (fun s => (third s : I))
      (fun e : {i : I // i ∈ totalExcluded} => e.val) (fun _ => a0)
      (eligible := (↑available : Set I)) hpAvailable hqAvailable hthirdAvailable
      hunmatchedEligible hsep hclose hpq hthirdp' hthirdq' hpairDistinct hnoPair
      Subtype.val_injective hexcludedPair hother
  have hQmeas : MeasurableSet (IsolatedMatchedRegions.assemblyCarrier M E) := by
    apply MeasurableSet.iUnion
    intro j
    cases j with
    | inl s => exact (M s).measurableSet_carrier
    | inr e => exact (E e).measurableSet_carrier
  have hmatchedSubset : matchedSites ⊆ available := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_biUnion.mp hx
    exact matching.pairs_subset g hg hxg
  have hmatchedCard : matchedSites.card = 2 * matching.pairs.card := by
    change (matching.pairs.biUnion id).card = 2 * matching.pairs.card
    rw [card_biUnion matching.pairwise_disjoint]
    calc
      ∑ g ∈ matching.pairs, g.card = ∑ _g ∈ matching.pairs, 2 := by
        exact sum_congr rfl fun g hg => matching.pair_card g hg
      _ = 2 * matching.pairs.card := by simp [mul_comm]
  have hcount : Fintype.card I = 2 * matching.pairs.card + totalExcluded.card +
      unmatched.card := by
    have ha := card_sdiff_add_card_eq_card hmatchedSubset
    change unmatched.card + matchedSites.card = available.card at ha
    omega
  have hunmatchedSep : (↑unmatched : Set I).Pairwise
      (fun i j => 2 * ρ < dist (mark i) (mark j)) := by
    intro i hi j hj hij
    have hi' := mem_sdiff.mp hi
    have hj' := mem_sdiff.mp hj
    apply lt_of_not_ge
    intro hclose
    apply matching.maximal i hi'.1 j hj'.1 hij hclose
    apply Finset.disjoint_left.mpr
    intro z hz hzmatched
    change z ∈ matchedSites at hzmatched
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hi'.2 hzmatched
    · exact hj'.2 hzmatched
  have hisUnmatched (z : I) (hz : z ∈ unmatched) :
      IsolatedMatchedRegions.IsUnmatched p q
        (fun e : {i : I // i ∈ totalExcluded} => e.val) z := by
    have hzav : z ∈ available := (mem_sdiff.mp hz).1
    refine ⟨?_, ?_⟩
    · intro s
      constructor
      · intro h
        exact (mem_sdiff.mp hz).2 (h.symm ▸ hpMatched s)
      · intro h
        exact (mem_sdiff.mp hz).2 (h.symm ▸ hqMatched s)
    · intro e h
      exact (mem_sdiff.mp hzav).2 (h.symm ▸ e.property)
  have hQfar' : ∀ i ∈ unmatched,
      ∀ x ∈ IsolatedMatchedRegions.assemblyCarrier M E, R + 7 * P < dist (mark i) x := by
    intro i hi x hx
    exact hQfar x hx i (hisUnmatched i hi)
  have hfree : ∀ g : Finset I, g ⊆ unmatched → g.card = 3 →
      ¬ CompactGroup mark ρ P g := by
    intro g hgsub hgcard
    apply hnoCompact g hgcard
    intro x hx
    exact (mem_sdiff.mp (hgsub hx)).1
  have hPairsCard : Fintype.card {s : Finset I // s ∈ matching.pairs} = matching.pairs.card := by
    simp
  have hExcludedCard : Fintype.card {i : I // i ∈ totalExcluded} = totalExcluded.card := by
    simp
  have hQlen' : (2 * (matching.pairs.card : ℝ) + totalExcluded.card) * ρ +
      2 * P * matching.pairs.card - 9 * P * totalExcluded.card ≤
        (RealTree.lengthMeasure X (IsolatedMatchedRegions.assemblyCarrier M E)).toReal := by
    simpa only [hPairsCard, hExcludedCard] using hQlen
  exfalso
  exact TripleSelectionGeometry.false_of_isolated_regions_of_rank_bound tree hP hρ hρR hRρ hk hH hcard
    hsep hlen unmatched hcount htotalReal hunmatchedSep hQsub hQmeas hQfar' hQlen' hfree

/-- The original triple selection statement for the eventual covering proof. -/
theorem exists_disjoint_homogeneous_triples (tree : TreeMetric X) (mark : I → X)
    {R ρ P k : ℝ} {n H : ℕ} (hn : n = 1000 * H)
    (hP : 0 < P) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (hRρ : ρ < 2 * R) (h7P : 7 * P ≤ R)
    (hk : 100 ≤ k) (hH : (H : ℝ) ≤ k / 10 ^ 30)
    (hcard : k - H ≤ (Fintype.card I : ℝ))
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hlen : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (Fintype.card I : ℝ) * ρ ≤ P * k / 100)
    (excluded : Finset I) (hexcluded : excluded.card ≤ 101 * H) :
    ∃ selected : Finset (Finset I),
      selected ⊆ (Finset.univ \ excluded).powersetCard 3 ∧
      (selected : Set (Finset I)).PairwiseDisjoint id ∧
      selected.card = n + H ∧
      ((∀ g ∈ selected, PairGroup mark R ρ P g) ∨
        (∀ g ∈ selected, CompactGroup mark ρ P g)) := by
  have hscale : (H : ℝ) ≤ k / 10 ^ 12 := by
    refine hH.trans ?_
    norm_num
    linarith only [hk]
  exact exists_disjoint_homogeneous_triples_of_rank_bound tree mark hn hP hρ hρR
    hRρ h7P hk hscale hcard hsep hlen excluded (by omega)

end Burning.ManyTripleSelection
