module

public import Burning.Geometry.ManyCentralCover
public import Burning.Geometry.GreedyBallPacking
public import Burning.SeparationThresholds

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)

namespace SeparationThresholds.Input

/-- The slack reserved for the central sets and the subsequent triple covering. -/
@[expose] noncomputable def exceptionalSlack (s : Input) : ℝ := 2000 * (s.H : ℝ)

/-- The radius at the second packing threshold. -/
@[expose] noncomputable def deepestRadius (s : Input) : ℝ := (s.k : ℝ) - 1 / 2 - 6000 * (s.H : ℝ)

theorem deepestRadius_nonneg (s : Input) : 0 ≤ s.deepestRadius := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have ht := s.H_le_k_real
  norm_num at ht
  unfold deepestRadius
  linarith

theorem deepestRadius_add_one_le (s : Input) : s.deepestRadius + 1 ≤ s.RStar - 2 * s.exceptionalSlack := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  unfold deepestRadius RStar exceptionalSlack
  linarith

theorem half_k_le_adjusted_trace_radius (s : Input) :
    (s.k : ℝ) / 2 ≤ s.RStar - 4 * s.exceptionalSlack := by
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hM : (s.M : ℝ) ≤ s.H := by exact_mod_cast s.M_le_H
  have ht := s.H_le_k_real
  norm_num at ht
  unfold RStar exceptionalSlack
  linarith

end SeparationThresholds.Input

open GreedyBallPacking

/-- Reindex the 1-net greedy cover by the maximum packing at the second
threshold, then enlarge the balls to the central-cover radius. -/
theorem exists_deepest_centres_of_threshold_net {X ι : Type*} [MetricSpace X] [CompactSpace X]
    (s : SeparationThresholds.Input) (tree : TreeMetric X) {T : Set X}
    (hconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T) (hne : T.Nonempty)
    (net packing : Finset X) (hnetSub : (net : Set X) ⊆ T)
    (hnet : ∀ x ∈ T, ∃ z ∈ net, dist x z ≤ 1) (hpack : IsMaximumPacking net packing s.deepestRadius)
    (label : ι ≃ ↥packing) :
    ∃ c : ι → X, (∀ i, c i ∈ T) ∧
      (∀ i, (label i : X) ∈ closedBall (c i) (s.RStar - 2 * s.exceptionalSlack)) ∧
      ∀ z ∈ T, ∃ i, z ∈ closedBall (c i) (s.RStar - 2 * s.exceptionalSlack) := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨C, hcov⟩ := exists_deepestCover_cover_of_net tree hconv ho s.deepestRadius_nonneg net hnetSub hnet
  obtain ⟨_, ⟨e, he⟩, _⟩ := maximum_packing_reindexes C hpack
  let index := label.trans e
  let c (i : ι) := C.centres (index i)
  refine ⟨c, fun i ↦ C.centres_mem _ (index i).property, ?_, ?_⟩
  · intro i
    have h := he (label i)
    change dist (label i : X) (c i) ≤ s.deepestRadius at h
    exact mem_closedBall.mpr (h.trans ((le_add_of_nonneg_right zero_le_one).trans s.deepestRadius_add_one_le))
  · intro z hz
    obtain ⟨j, hj, hj'⟩ := hcov z hz
    refine ⟨index.symm ⟨j, hj⟩, mem_closedBall.mpr ?_⟩
    simpa only [c, Equiv.apply_symm_apply] using hj'.trans s.deepestRadius_add_one_le

namespace CappedTerminalSites

variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype ι] [DecidableEq ι] [Nontrivial ι] {mark : ι → X}

/-- With the two exact thresholds, the enlarged length bound supplies all the
budgets for the central exception set. -/
theorem exists_central_exceptional_assignment_of_thresholds (s : SeparationThresholds.Input)
    (d : CappedTerminalSites mark s.RStar) (tree : TreeMetric X) {T U : Set X}
    (hT : IsCompact T) (hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hTU : T ⊆ U) (hU : IsCompact U) (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤) (hF : indexedTreeSpan mark ⊆ U)
    (hlen : (RealTree.lengthMeasure X U).toReal ≤ (s.k : ℝ)^2 + s.slack)
    (hcard : Fintype.card ι = s.r) (sites : ∀ i, d.site i ∈ T)
    (hsep : ∀ i j, i ≠ j → 2 * s.RStar < dist (mark i) (mark j))
    (w : ι → X) (hw : ∀ i, w i ∈ d.privateTree tree T i)
    (hwCap : ∀ i, dist (d.site i) (w i) ≤ s.RStar)
    (hheight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (w i))
    (orig : ι → X) (horig : ∀ i, orig i ∈ T)
    (hwi : ∀ i, w i ∈ closedBall (orig i) (s.RStar - 2 * s.exceptionalSlack))
    (hcover : ∀ z ∈ T, ∃ i, z ∈ closedBall (orig i) (s.RStar - 2 * s.exceptionalSlack)) :
    ∃ (E : Finset ι) (assigned : ι → Set X), E.card ≤ 100 * s.H ∧
      (E.card : ℝ) ≤ 1 + 14 * s.delta / (s.k : ℝ) ∧
      (∀ i ∈ E, assigned i ⊆ T) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      (∀ i ∉ E, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i,
        dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      T ⊆ (⋃ i : ↥E, assigned i) ∪ ⋃ i : {i // i ∉ E}, d.privateTree tree T i.val := by
  let μ := RealTree.lengthMeasure X
  let F := indexedTreeSpan mark
  have hbudget : (μ U).toReal ≤ (Fintype.card ι : ℝ) * s.RStar + s.delta := by
    rw [hcard, SeparationThresholds.Input.delta]
    linarith
  obtain ⟨_, hdeficit, _, hmiddle⟩ := d.terminal_sites_length_budget tree hF hfin hsep hbudget
  have hdefNonneg : 0 ≤ ∑ i, (s.RStar - d.stemLength i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (d.stemLength_le i)
  have hFlen : (μ F).toReal ≤ (μ U).toReal := ENNReal.toReal_mono hfin (measure_mono hF)
  have hstrict : (s.r : ℝ) * s.RStar < (s.k : ℝ)^2 + s.slack := by
    rw [← hcard]
    linarith
  have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
  have hΔUpper : s.delta ≤ 3 * (s.H : ℝ) * (s.k : ℝ) := by
    refine (s.delta_upper hstrict).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    linarith [s.A_le_two_H]
  have hB := measureReal_diff_eq_sub_of_subset (μ := μ) hF
    (indexedTreeSpan_isCompact tree mark).isClosed.measurableSet hfin
  have hcentral : (μ d.connector).toReal + 2 * (μ (U \ F)).toReal ≤ 2 * s.delta := by
    rw [hB]
    exact hmiddle
  have hk : 0 < s.k := lt_of_lt_of_le Nat.zero_lt_one (s.one_le_H.trans s.H_le_k)
  exact d.exists_central_exceptional_assignment_of_length_budget tree hT hTconv hTU hU hUconv hfin hF sites
    hsep w hw hwCap hheight hk s.one_le_H (by unfold SeparationThresholds.Input.exceptionalSlack; positivity)
    s.half_k_le_adjusted_trace_radius hΔUpper hcentral orig horig hwi hcover

/-- The §7.3 cover at the second packing threshold, starting directly with a
finite 1-net and its indexed maximum packing. -/
theorem exists_central_exceptional_assignment_of_threshold_net (s : SeparationThresholds.Input)
    (d : CappedTerminalSites mark s.RStar) (tree : TreeMetric X) {T U : Set X}
    (hT : IsCompact T) (hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T)
    (hTU : T ⊆ U) (hU : IsCompact U) (hUconv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U)
    (hfin : RealTree.lengthMeasure X U ≠ ⊤) (hF : indexedTreeSpan mark ⊆ U)
    (hlen : (RealTree.lengthMeasure X U).toReal ≤ (s.k : ℝ)^2 + s.slack)
    (sites : ∀ i, d.site i ∈ T) (hsep : ∀ i j, i ≠ j → 2 * s.RStar < dist (mark i) (mark j))
    (net packing : Finset X) (hnetSub : (net : Set X) ⊆ T)
    (hnet : ∀ x ∈ T, ∃ z ∈ net, dist x z ≤ 1)
    (hpack : IsMaximumPacking net packing s.deepestRadius) (hcount : packing.card = s.r)
    (label : ι ≃ ↥packing) (hw : ∀ i, (label i : X) ∈ d.privateTree tree T i)
    (hwCap : ∀ i, dist (d.site i) (label i : X) ≤ s.RStar)
    (hheight : ∀ i z, z ∈ d.privateTree tree T i → dist (d.site i) z ≤ dist (d.site i) (label i : X)) :
    ∃ (E : Finset ι) (assigned : ι → Set X), E.card ≤ 100 * s.H ∧
      (E.card : ℝ) ≤ 1 + 14 * s.delta / (s.k : ℝ) ∧
      (∀ i ∈ E, assigned i ⊆ T) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      (∀ i ∉ E, ∀ a ∈ d.privateTree tree T i, ∀ b ∈ d.privateTree tree T i,
        dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      T ⊆ (⋃ i : ↥E, assigned i) ∪ ⋃ i : {i // i ∉ E}, d.privateTree tree T i.val := by
  have hcard : (Fintype.card ι : ℝ) = s.r := by
    have hcardNat : Fintype.card ι = packing.card := by simpa only [Fintype.card_coe] using Fintype.card_congr label
    rwa [hcardNat]
  have hne : T.Nonempty := by
    obtain ⟨i, _, _⟩ := exists_pair_ne ι
    exact ⟨d.site i, sites i⟩
  obtain ⟨orig, horig, hwi, hcov⟩ := exists_deepest_centres_of_threshold_net s tree hTconv hne
    net packing hnetSub hnet hpack label
  exact d.exists_central_exceptional_assignment_of_thresholds s tree hT hTconv hTU hU hUconv hfin hF hlen
    hcard sites hsep (fun i ↦ label i) hw hwCap hheight orig horig hwi hcov

end CappedTerminalSites

end Burning
