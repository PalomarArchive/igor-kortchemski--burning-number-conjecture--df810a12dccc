module

public import Burning.ManyExtremalMarks

public section

namespace Burning.ManyRankInput.ExtremalPackings

open Finset Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open scoped Classical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : ManyRankInput T k}
variable (P : I.ExtremalPackings)

/-- The append set includes the new marks and the old marks that are not
already leaves of the original tree. -/
@[expose] noncomputable def appendSet : Finset P.recent := by
  classical
  exact Finset.univ.filter fun i => (i : X) ∉ P.old ∨ (i : X) ∉ leaves T

theorem unappended_in_old_and_leaves {i : P.recent} (hi : i ∉ P.appendSet) :
    (i : X) ∈ P.old ∧ (i : X) ∈ leaves T := by
  classical
  have hh : ¬ ((i : X) ∉ P.old ∨ (i : X) ∉ leaves T) := fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact ⟨not_not.mp (not_or.mp hh).1, not_not.mp (not_or.mp hh).2⟩

/-- The actual append set is smaller than the allowed budget once the
cross-packing and internal-mark bounds have been established. -/
theorem appendSet_card_lt_of_counts
    (hnew : (P.recent \ P.old).card < 10 * I.thresholds.D0)
    (hOld : (P.old.filter fun x => x ∉ leaves T).card < 2 * I.thresholds.D0) :
    P.appendSet.card < 20 * I.thresholds.D0 := by
  classical
  let e : P.recent ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : P.appendSet.map e ⊆ (P.recent \ P.old) ∪ (P.old.filter fun x => x ∉ leaves T) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    by_cases hOld : (i : X) ∈ P.old
    · have hnot := (Finset.mem_filter.mp hi).2.resolve_left (not_not.mpr hOld)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hOld, hnot⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨i.property, hOld⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hc
  omega

variable [CompactSpace X]

/-- Every old packing point that is not an original leaf contributes its
full stem cap to the old terminal deficit. -/
theorem old_nonleaves_card_lt (h : TreeMetric X) (hT : Piece T k) :
    (P.old.filter fun x => x ∉ leaves T).card < 2 * I.thresholds.D0 := by
  classical
  let s := I.thresholds
  have hkBig : (1000 : ℝ) ≤ (s.k : ℝ) := by
    have hkHuge : 10 ^ 30 ≤ s.k := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (10 ^ 30) s.hd).trans s.hkd
    exact_mod_cast (show 1000 ≤ s.k from (by norm_num : 1000 ≤ 10 ^ 30).trans hkHuge)
  have hDpos : 0 < (s.D0 : ℝ) := by exact_mod_cast (s.hd.trans s.d_le_D0)
  have hR : (99 / 100 : ℝ) * s.k ≤ s.RStar := by
    have hM := s.M_le_k_real
    unfold SeparationThresholds.Input.RStar
    norm_num at hM ⊢
    linarith
  have hWsize : (1 : ℝ) < P.old.card := by
    rw [P.old_card]
    change (1 : ℝ) < (s.q s.M : ℝ)
    have hb := s.q_M_spec_real
    have hd := s.D0_le_k_real
    norm_num at hd
    linarith
  let : Nontrivial P.old := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact_mod_cast hWsize)
  let W := fun i : P.old => (i : X)
  have hsep (i j : P.old) (hne : i ≠ j) : 2 * s.RStar < dist (W i) (W j) :=
    P.old_packing.2.1 i.property j.property (fun e => hne (Subtype.ext e))
  obtain ⟨D⟩ := exists_cappedTerminalSites h W s.RStar_pos.le
  obtain ⟨n, sample, hs⟩ := exists_piece_span_succ hT
  have hSconv : ∀ a ∈ T, ∀ b ∈ T, RealTree.segment a b ⊆ T := by
    rw [hs]
    exact fun _ ha _ hb => RealTree.segment_subset_span h.1
      (fun p q => (((treeMetric_iff X).mp h) p q).1) sample ha hb
  have hcomp : IsCompact T := hs ▸ RealTree.isCompact_span h.1
    (fun p q => (((treeMetric_iff X).mp h) p q).1) sample
  have hWsub : indexedTreeSpan W ⊆ T := by
    intro x hx
    obtain ⟨i, j, hx⟩ := (mem_indexedTreeSpan_iff _ _).mp hx
    exact hSconv _ (I.net_subset (P.old_packing.1 i.property)) _
      (I.net_subset (P.old_packing.1 j.property)) hx
  have hfinite := lengthMeasure_ne_top_of_subset_span h sample hs.le
  have hlen : (RealTree.lengthMeasure X T).toReal ≤ (s.k : ℝ)^2 := by
    have hk : (s.k : ℝ) = k := by exact_mod_cast I.rank_eq
    have hL := (lengthLE_iff_lengthMeasure h hcomp hT.1 hSconv (by positivity)).mp hT.2.2
    rw [hk]
    simpa only [ENNReal.toReal_ofReal (sq_nonneg (k : ℝ))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  have hbudget : (RealTree.lengthMeasure X T).toReal ≤ (Fintype.card P.old : ℝ) * s.RStar + s.delta0 := by
    rw [Fintype.card_coe, P.old_card]
    change _ ≤ (s.q s.M : ℝ) * s.RStar + ((s.k : ℝ)^2 - (s.q s.M : ℝ) * s.RStar)
    linarith
  have hmax := D.privateTree_height_and_leaf_subset_of_maximal h hcomp hWsub I.net_contains_leaves
    s.RStar_pos.le hsep (fun i y hy hsep' => P.old_hull_update_le i hy hsep')
  have hδ := D.terminal_sites_length_budget h hWsub hfinite hsep hbudget
  dsimp only at hδ
  have hB : 0 ≤ (RealTree.lengthMeasure X T).toReal -
      (RealTree.lengthMeasure X (indexedTreeSpan W)).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hfinite (measure_mono hWsub))
  let bad : Finset P.old := Finset.univ.filter fun i => W i ∉ leaves T
  have hcap (i : P.old) (hi : i ∈ bad) : D.stemLength i = 0 := by
    apply (D.stem_zero_iff_internal h s.RStar_pos hsep i).mpr
    exact fun hleaf => (Finset.mem_filter.mp hi).2 (hmax.2 hleaf)
  have heq : ∑ i ∈ bad, (s.RStar - D.stemLength i) = (bad.card : ℝ) * s.RStar := by
    simp only [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by rw [hcap i hi, sub_zero]
  have hmass : (bad.card : ℝ) * s.RStar ≤ ∑ i, (s.RStar - D.stemLength i) := by
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sub_nonneg.mpr (D.stemLength_le i))
  have hbad : bad.card = (P.old.filter fun x => x ∉ leaves T).card := by
    have he : bad.map ⟨Subtype.val, Subtype.val_injective⟩ = (P.old.filter fun x => x ∉ leaves T) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hi).2⟩
      · intro hx
        obtain ⟨hx', hl⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_map.mpr ⟨⟨x, hx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
    rw [← he, Finset.card_map]
  rw [← hbad]
  by_contra! htoo
  have he : (2 : ℝ) * s.D0 ≤ bad.card := by exact_mod_cast htoo
  have hf := mul_le_mul_of_nonneg_right he s.RStar_pos.le
  have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ (2 : ℝ) * s.D0 by positivity)
  have hDk : 0 < (s.D0 : ℝ) * s.k := mul_pos hDpos (by linarith)
  have hbudget' := hδ.2.2.1
  have hD := s.delta0_le_rounded
  nlinarith

theorem appendSet_card_lt (h : TreeMetric X) (hT : Piece T k)
    (hnew : (P.recent \ P.old).card < 10 * I.thresholds.D0) :
    P.appendSet.card < 20 * I.thresholds.D0 :=
  P.appendSet_card_lt_of_counts hnew (P.old_nonleaves_card_lt h hT)

end Burning.ManyRankInput.ExtremalPackings
