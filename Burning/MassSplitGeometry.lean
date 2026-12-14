module

public import Burning.SplitMinimum
public import Burning.FiniteInwardSlide
public import Burning.OptimalSplit

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open OptimalSplit
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- A positive-length finite span has an optimal split with its longer side
listed first. Neither side is a singleton. -/
theorem exists_ordered_positive_optimal_split (h : TreeMetric X)
    {n : ℕ} (x : Fin (n + 1) → X) (hL : 0 < spanLength x) :
    ∃ p P Q, PointSplit (span x) p P Q ∧ IsOptimal (span x) P Q ∧
      RealTree.lengthMeasure X Q ≤ RealTree.lengthMeasure X P ∧
      0 < RealTree.lengthMeasure X Q := by
  let S := span x
  let μ := RealTree.lengthMeasure X
  let L := spanLength x
  have hμ : μ S = ENNReal.ofReal L := length_span h x
  have hSfinite : μ S ≠ ⊤ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  have subfinite {T : Set X} (hT : T ⊆ S) : μ T ≠ ⊤ :=
    ne_top_of_le_ne_top hSfinite (measure_mono hT)
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hcomp := RealTree.isCompact_span h.1 hseg x
  have hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S :=
    fun a ha b hb => RealTree.segment_subset_span h.1 hseg x ha hb
  obtain ⟨p, P, Q, hsplit, hmin⟩ := exists_minimum_span_split h x
  have hfinP := subfinite (OptimalSplit.left_subset hsplit)
  have hfinQ := subfinite (OptimalSplit.right_subset hsplit)
  have hopt : IsOptimal S P Q := by
    intro q U V hs
    have hfinU := subfinite (OptimalSplit.left_subset hs)
    have hfinV := subfinite (OptimalSplit.right_subset hs)
    have maxFin {A B : Set X} (hA : A ⊆ S) (hB : B ⊆ S) :
        max (μ A) (μ B) ≠ ⊤ :=
      ne_top_of_le_ne_top hSfinite (max_le (measure_mono hA) (measure_mono hB))
    have maxReal (A B : Set X) (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤) :
        (max (μ A) (μ B)).toReal = max (μ A).toReal (μ B).toReal := by
      rcases le_total (μ A) (μ B) with he | he
      · rw [max_eq_right he, max_eq_right (ENNReal.toReal_mono hB he)]
      · rw [max_eq_left he, max_eq_left (ENNReal.toReal_mono hA he)]
    change max (μ P) (μ Q) ≤ max (μ U) (μ V)
    apply (ENNReal.toReal_le_toReal
      (maxFin (OptimalSplit.left_subset hsplit) (OptimalSplit.right_subset hsplit))
      (maxFin (OptimalSplit.left_subset hs) (OptimalSplit.right_subset hs))).mp
    rw [maxReal P Q hfinP hfinQ, maxReal U V hfinU hfinV]
    exact hmin q U V hs
  have hcutB : ENNReal.ofReal (L / 3) ≤ μ S := by
    rw [hμ]
    exact ENNReal.ofReal_le_ofReal (by dsimp [L]; linarith)
  obtain ⟨q, U, V, _, hqU, hqV, hUV, hi, hUcomp, hVcomp, hUconv, hVconv,
    hlo, hhi, hadd⟩ := exists_subtree_cut h μ hcomp hSfinite hconv
      (RealTree.sample_mem_span x 0) (skeletal_length_singleton h) hcutB
  have hsplitUV : PointSplit S q U V := ⟨hUV, hi, ⟨hUcomp, hUconv⟩, ⟨hVcomp, hVconv⟩⟩
  have hfinU := subfinite (OptimalSplit.left_subset hsplitUV)
  have hfinV := subfinite (OptimalSplit.right_subset hsplitUV)
  have hUlo := ENNReal.toReal_mono hfinU hlo
  rw [ENNReal.toReal_ofReal (by dsimp [L]; linarith : 0 ≤ L / 3)] at hUlo
  have hUhi : (μ U).toReal ≤ 2 * L / 3 := by
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hhi
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by dsimp [L]; linarith : 0 ≤ L / 3)] at hh
    linarith
  have hVhi : (μ V).toReal ≤ 2 * L / 3 := by
    change μ S = μ U + μ V at hadd
    have h := congrArg ENNReal.toReal hadd
    rw [hμ, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_add hfinU hfinV] at h
    linarith
  have hlarge : max (μ P).toReal (μ Q).toReal ≤ 2 * L / 3 :=
    (hmin q U V hsplitUV).trans (max_le hUhi hVhi)
  have hsum : (μ P).toReal + (μ Q).toReal = L := by
    have h := congrArg ENNReal.toReal (length_add_of_pointSplit h hsplit)
    rwa [ENNReal.toReal_add hfinP hfinQ, hμ, ENNReal.toReal_ofReal hL.le] at h
  have hPpos : 0 < μ P := by
    apply (ENNReal.toReal_pos_iff).mp ?_ |>.1
    have hp := (le_max_left (μ P).toReal (μ Q).toReal).trans hlarge
    have hq := (le_max_right (μ P).toReal (μ Q).toReal).trans hlarge
    dsimp [L] at hsum hq
    linarith
  have hQpos : 0 < μ Q := by
    apply (ENNReal.toReal_pos_iff).mp ?_ |>.1
    have hp := (le_max_left (μ P).toReal (μ Q).toReal).trans hlarge
    dsimp [L] at hsum hp
    linarith
  rcases le_total (μ Q) (μ P) with hQP | hPQ
  · exact ⟨p, P, Q, hsplit, hopt, hQP, hQpos⟩
  · refine ⟨p, Q, P, hsplit.swap, ?_, hPQ, hPpos⟩
    intro q U V hs
    change max (μ Q) (μ P) ≤ max (μ U) (μ V)
    rw [max_comm (μ Q) (μ P)]
    exact hopt q U V hs

/-- The unequal finite optimum splits into three genuine directions. The
pairwise unions omit original leaves and the old junction is not a new leaf. -/
theorem exists_threeSplit_for_finite_optimum (h : TreeMetric X)
    {n : ℕ} (x : Fin (n + 1) → X) {o : X} {P Q : Set X}
    (hs : PointSplit (span x) o P Q) (hopt : IsOptimal (span x) P Q)
    (hlt : RealTree.lengthMeasure X Q < RealTree.lengthMeasure X P) :
    ∃ B C : Set X, ThreeSplit (span x) o Q B C ∧ B ∪ C = P ∧
      RealTree.lengthMeasure X B ≤ RealTree.lengthMeasure X Q ∧
      RealTree.lengthMeasure X C ≤ RealTree.lengthMeasure X Q := by
  let μ := RealTree.lengthMeasure X
  have hfin : μ (span x) ≠ ⊤ := by rw [length_span h x]; exact ENNReal.ofReal_ne_top
  have hPfin : μ P ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (OptimalSplit.left_subset hs))
  have hQfin : μ Q ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (OptimalSplit.right_subset hs))
  have hoP := cut_mem_left hs
  obtain ⟨y, hy⟩ := exists_span_eq_of_compact_convex_subset_span h hs.left_subtree.compact
    ⟨o, hoP⟩ hs.left_subtree.convex x (OptimalSplit.left_subset hs)
  have hgap : 0 < (μ P).toReal - (μ Q).toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal hQfin hPfin).mpr hlt)
  obtain ⟨B, C, t, hB, hC⟩ := exists_threeSplit_of_optimal h hs hopt hPfin hlt (by
    intro a ha hao hone
    have hsame (b : X) (hb : b ∈ P) (hbo : b ≠ o) : 0 < gromovProduct o a b := by
      have he := mem_own_treeDirection hbo
      rwa [hone b hb hbo] at he
    obtain ⟨p, hp, hpos, hsmall, hcover⟩ := exists_finite_inward_slide h y
      (hy ▸ hoP) (hy ▸ ha) hao (by simpa only [hy] using hsame) hgap
    rw [← hy] at hcover
    have hpne : p ≠ o := fun he => by simp [he] at hpos
    refine ⟨p, ⟨hp, hpne, ?_, hcover⟩, ?_⟩
    · exact (segment_closed_under_segments h.1 (RealTree.left_mem_segment o a) hp).trans
        (hs.left_subtree.convex o hoP a ha)
    · apply (ENNReal.toReal_lt_toReal
        (ENNReal.add_ne_top.mpr ⟨hQfin, ENNReal.ofReal_ne_top⟩) hPfin).mp
      rw [ENNReal.toReal_add hQfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg]
      linarith)
  have hBmem : o ∈ B := cut_mem_left t.pointSplit_bc
  have hPmem : o ∈ P := hoP
  refine ⟨B, C, t, ?_, hB, hC⟩
  ext z
  constructor
  · intro hz
    have hzS : z ∈ span x := t.cover ▸ (Or.elim hz
      (fun hb => Or.inl (Or.inr hb)) (fun hc => Or.inr hc))
    rw [← hs.union_eq] at hzS
    rcases hzS with hzP | hzQ
    · exact hzP
    · rcases hz with hzB | hzC
      · have hz' : z ∈ Q ∩ B := ⟨hzQ, hzB⟩
        rw [t.inter_ab] at hz'
        exact (mem_singleton_iff.mp hz').symm ▸ hPmem
      · have hz' : z ∈ C ∩ Q := ⟨hzC, hzQ⟩
        rw [t.inter_ca] at hz'
        exact (mem_singleton_iff.mp hz').symm ▸ hPmem
  · intro hzP
    have hzS : z ∈ span x := OptimalSplit.left_subset hs hzP
    rw [← t.cover] at hzS
    rcases hzS with (hzQ | hzB) | hzC
    · have hzo : z ∈ P ∩ Q := ⟨hzP, hzQ⟩
      rw [hs.inter_eq] at hzo
      exact Or.inl ((mem_singleton_iff.mp hzo).symm ▸ hBmem)
    · exact Or.inl hzB
    · exact Or.inr hzC

omit [MeasurableSpace X] [BorelSpace X] in
/-- The junction of two nontrivial sides is an interior point of a segment
in the joined tree. -/
theorem PointSplit.cut_not_leaf (h : TreeMetric X) {S P Q : Set X} {o : X}
    (t : PointSplit S o P Q) (hP : ∃ a ∈ P, a ≠ o) (hQ : ∃ b ∈ Q, b ≠ o) :
    o ∉ leaves S := by
  obtain ⟨a, ha, hao⟩ := hP
  obtain ⟨b, hb, hbo⟩ := hQ
  have hoP := cut_mem_left t
  have hoQ := cut_mem_right t
  let g := treeProjection h t.left_subtree.compact ⟨o, hoP⟩ t.left_subtree.convex b
  have hgP : g ∈ P := treeProjection_mem h t.left_subtree.compact ⟨o, hoP⟩ t.left_subtree.convex b
  have hgseg : g ∈ segment b o := (dist_eq_dist_treeProjection_add_dist h
    t.left_subtree.compact ⟨o, hoP⟩ t.left_subtree.convex hoP).symm
  have hgo : g = o := by
    have hg : g ∈ P ∩ Q := ⟨hgP, t.right_subtree.convex b hb o hoQ hgseg⟩
    rwa [t.inter_eq] at hg
  have hdist : dist b a = dist b g + dist g a :=
    dist_eq_dist_treeProjection_add_dist h t.left_subtree.compact
      ⟨o, hoP⟩ t.left_subtree.convex ha
  rw [hgo] at hdist
  intro hleaf
  have hba := hleaf.2 b (OptimalSplit.right_subset t hb) a (OptimalSplit.left_subset t ha) hdist.symm
  exact hba.elim (fun h => hbo h.symm) (fun h => hao h.symm)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem pair_leaf_count_lt (h : TreeMetric X) {S A B C : Set X} {o : X}
    (t : ThreeSplit S o A B C) (hA : ∃ z ∈ A, z ≠ o)
    (hB : ∃ z ∈ B, z ≠ o) (hC : ∃ z ∈ C, z ≠ o) (hfin : (leaves S).Finite) :
    (leaves (A ∪ C)).ncard < (leaves S).ncard :=
  ((t.pointSplit_middle h.1).swap.left_leaf_counts h.1 hB hfin).2
    (by simpa only [union_comm C A] using t.pointSplit_ca.cut_not_leaf h hC hA)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Taking any two of three nontrivial parts strictly reduces the number of
leaves of the whole span. -/
theorem pairwise_unions_leaf_count_lt (h : TreeMetric X) {S A B C : Set X} {o : X}
    (t : ThreeSplit S o A B C) (hA : ∃ z ∈ A, z ≠ o)
    (hB : ∃ z ∈ B, z ≠ o) (hC : ∃ z ∈ C, z ≠ o) (hfin : (leaves S).Finite) :
    (leaves (A ∪ B)).ncard < (leaves S).ncard ∧
      (leaves (A ∪ C)).ncard < (leaves S).ncard ∧
      (leaves (B ∪ C)).ncard < (leaves S).ncard := by
  have rotate : ThreeSplit S o B A C := by
    refine ⟨?_, by simpa only [inter_comm] using t.inter_ab,
      by simpa only [inter_comm] using t.inter_ca,
      by simpa only [inter_comm] using t.inter_bc, t.middle, t.left, t.right⟩
    simpa only [union_comm B A] using t.cover
  exact ⟨pair_leaf_count_lt h t.flip hA hC hB hfin, pair_leaf_count_lt h t hA hB hC hfin,
    pair_leaf_count_lt h rotate hB hA hC hfin⟩

end Burning
