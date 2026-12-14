module

public import Burning.Geometry.PendantLeaves
public import Burning.Geometry.PendantLength
public import Burning.Explicit.PackingAppendTransfer
public import Burning.Geometry.PendantFourPoint
public import Burning.Geometry.PendantGeodesics
public import Burning.Geometry.FewCertificate
public import Burning.Geometry.ManyCentralSeparation

public section

namespace Burning.PackingRaised

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped Classical

attribute [local instance] PendantExtension.metricSpace

variable {X : Type*} [MetricSpace X]
variable (s : PackingThresholds.Input) (W : Finset X) (append : Finset ↥W)

/-- The pendant intervals are attached at exactly the selected marks. -/
@[expose] noncomputable def extensionHeight (i : ↥W) : ℝ :=
  if i ∈ append then 12000 * (s.H : ℝ) else 0

abbrev Space := PendantExtension.Carrier (Subtype.val : ↥W → X) (extensionHeight s W append)

@[expose] noncomputable def embed : X → Space s W append :=
  PendantExtension.old (Subtype.val : ↥W → X) (extensionHeight s W append)

@[expose] def original (T : Set X) : Set (Space s W append) := embed s W append '' T

@[expose] def enlarged (T : Set X) : Set (Space s W append) :=
  original s W append T ∪ ⋃ i, PendantExtension.arm (Subtype.val : ↥W → X) (extensionHeight s W append) i

@[expose] noncomputable def marks : ↥W → Space s W append :=
  PendantExtension.grownMark (Subtype.val : ↥W → X) (extensionHeight s W append)

omit [MetricSpace X] in
theorem extensionHeight_nonneg (i : ↥W) : 0 ≤ extensionHeight s W append i := by
  unfold extensionHeight
  split <;> positivity

omit [MetricSpace X] in
theorem extensionHeight_le_RStar (i : ↥W) : extensionHeight s W append i ≤ s.RStar := by
  unfold extensionHeight
  split
  · have hH := s.H_le_k_real
    norm_num at hH
    have h := s.half_k_le_RStar
    have hk : 0 ≤ (s.k : ℝ) := Nat.cast_nonneg _
    linarith
  · exact s.RStar_pos.le

omit [MetricSpace X] in
theorem sum_extensionHeight : (∑ i, extensionHeight s W append i) = (append.card : ℝ) * (12000 * (s.H : ℝ)) := by
  unfold extensionHeight
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem isometry_embed : Isometry (embed s W append) :=
  PendantExtension.isometry_old _ _

theorem dist_marks_of_ne {i j : ↥W} (hij : i ≠ j) :
    dist (marks s W append i) (marks s W append j) =
      dist (i : X) (j : X) + extensionHeight s W append i + extensionHeight s W append j :=
  PendantExtension.dist_grownMark_ne _ _ (extensionHeight_nonneg s W append) hij

section AbstractSetup

variable [CompactSpace (Space s W append)] [MeasurableSpace (Space s W append)] [BorelSpace (Space s W append)]

/-- The §7.2 enlarged tree, its raised terminal sites, and the original
portions of the terminal pieces. -/
structure Setup [Nonempty ↥W] (T : Set X) where
  tree : TreeMetric (Space s W append)
  original_compact : IsCompact (original s W append T)
  original_convex : ∀ a ∈ original s W append T, ∀ b ∈ original s W append T,
    segment a b ⊆ original s W append T
  enlarged_compact : IsCompact (enlarged s W append T)
  enlarged_convex : ∀ a ∈ enlarged s W append T, ∀ b ∈ enlarged s W append T,
    segment a b ⊆ enlarged s W append T
  length_ne_top : RealTree.lengthMeasure (Space s W append) (enlarged s W append T) ≠ ⊤
  length_bound : (RealTree.lengthMeasure (Space s W append) (enlarged s W append T)).toReal ≤
    (s.k : ℝ)^2 + s.slack
  mark_subset : indexedTreeSpan (marks s W append) ⊆ enlarged s W append T
  mark_separated : ∀ i j, i ≠ j → 2 * s.RStar < dist (marks s W append i) (marks s W append j)
  mark_leaves : ∀ i, marks s W append i ∈ leaves (enlarged s W append T)
  sites : CappedTerminalSites (marks s W append) s.RStar
  original_sites : ∀ i, sites.site i ∈ original s W append T
  original_marks : ∀ i, embed s W append (i : X) ∈ sites.privateTree tree (original s W append T) i
  original_stem : ∀ i, dist (sites.site i) (embed s W append (i : X)) +
    extensionHeight s W append i = sites.stemLength i
  original_height : ∀ i z, z ∈ sites.privateTree tree (original s W append T) i →
    dist (sites.site i) z ≤ dist (sites.site i) (embed s W append (i : X))
  raised_height : ∀ i z, z ∈ sites.privateTree tree (enlarged s W append T) i →
    dist (sites.site i) z ≤ sites.stemLength i

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The concrete enlarged tree uses at most the length budget of the original
piece together with the total extension height. -/
theorem enlarged_length_le_of_piece (tree : TreeMetric X) (raised : TreeMetric (Space s W append))
    {T : Set X} (hT : Piece T s.k) : RealTree.lengthMeasure (Space s W append) (enlarged s W append T) ≤
      ENNReal.ofReal ((s.k : ℝ)^2 + ∑ i, extensionHeight s W append i) := by
  obtain ⟨n, x, hx⟩ := exists_piece_span_succ hT
  have hl : spanLength x ≤ (s.k : ℝ)^2 := hT.2.2 n x (fun i ↦ hx.symm ▸ RealTree.sample_mem_span x i)
  have h := PendantExtension.embedded_span_arm_length_le (Subtype.val : ↥W → X) (extensionHeight s W append)
    tree raised x (extensionHeight_nonneg s W append)
  have hs : RealTree.lengthMeasure (Space s W append) (enlarged s W append (span x)) ≤
      ENNReal.ofReal (spanLength x + ∑ i, extensionHeight s W append i) := h
  rw [hx]
  exact hs.trans (ENNReal.ofReal_le_ofReal (add_le_add hl le_rfl))

/-- Construct the terminal geometry from the append-set certificate. The
ambient pendant tree and its skeletal-length estimate are supplied by the
metric and length constructions. -/
theorem exists_setup [Nonempty ↥W] (tree : TreeMetric X) (raised : TreeMetric (Space s W append))
    {T candidates : Set X} (hT : Piece T s.k) (hW : (W : Set X) ⊆ T)
    (hcandidates : leaves T ⊆ candidates) (hcard : 3 ≤ W.card)
    (hsep : ∀ i j : ↥W, i ≠ j → 2 * s.RPrime < dist (i : X) (j : X))
    (hmax : ∀ (i : ↥W) y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * s.RPrime < dist (Function.update Subtype.val i y j) (Function.update Subtype.val i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update Subtype.val i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan (Subtype.val : ↥W → X))).toReal)
    (hcount : (append.card : ℝ) < (31 / 10 : ℝ) * s.D0)
    (hkeptSep : ∀ i j : ↥W, i ≠ j → i ∉ append → j ∉ append → 2 * s.RStar < dist (i : X) (j : X))
    (hkeptLeaf : ∀ i : ↥W, i ∉ append → (i : X) ∈ leaves T)
    (hLength : RealTree.lengthMeasure (Space s W append) (enlarged s W append T) ≤
      ENNReal.ofReal ((s.k : ℝ)^2 + ∑ i, extensionHeight s W append i)) :
    Nonempty (Setup s W append T) := by
  classical
  let base : ↥W → X := Subtype.val
  let ell : ↥W → ℝ := extensionHeight s W append
  let T₀ := original s W append T
  let U := enlarged s W append T
  let tipMark := marks s W append
  let arm (i : ↥W) := PendantExtension.arm base ell i
  have hEll (i : ↥W) : 0 ≤ ell i := extensionHeight_nonneg s W append i
  have hbase (i : ↥W) : base i ∈ T := hW i.property
  have hntr : 1 < Fintype.card ↥W := by rw [Fintype.card_coe]; omega
  let : Nontrivial ↥W := ⟨Fintype.one_lt_card_iff.mp hntr⟩
  obtain ⟨n, x, hx⟩ := exists_piece_span_succ hT
  have hTc : IsCompact T := hx.symm ▸ RealTree.isCompact_span tree.1
    (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) x
  have hTv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T := by
    rw [hx]
    exact fun _ ha _ hb ↦ RealTree.segment_subset_span tree.1
      (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) x ha hb
  have hT₀c : IsCompact T₀ := hTc.image (isometry_embed s W append).continuous
  have hT₀v : ∀ a ∈ T₀, ∀ b ∈ T₀, segment a b ⊆ T₀ :=
    PendantExtension.image_old_segment_closed base ell tree raised hTv
  let generators : (Fin (n + 1) ⊕ ↥W) → Space s W append := Sum.elim (embed s W append ∘ x) tipMark
  have hUspan : U = indexedTreeSpan generators := by
    change enlarged s W append T = indexedTreeSpan generators
    rw [hx]
    exact PendantExtension.enlarged_eq_indexedTreeSpan base ell tree raised x (fun i ↦ hx ▸ hbase i) hEll
  have hUc : IsCompact U := hUspan.symm ▸ indexedTreeSpan_isCompact raised generators
  have hUv : ∀ a ∈ U, ∀ b ∈ U, segment a b ⊆ U := hUspan.symm ▸ indexedTreeSpan_convex raised generators
  have hTips (i : ↥W) : tipMark i ∈ U := hUspan.symm ▸ indexedTreeSpan_mark_mem generators (.inr i)
  have hF : indexedTreeSpan tipMark ⊆ U := by
    intro z hz
    obtain ⟨i, j, hj⟩ := (mem_indexedTreeSpan_iff tipMark z).mp hz
    exact hUv _ (hTips i) _ (hTips j) hj
  have hSep (i j : ↥W) (hne : i ≠ j) : 2 * s.RStar < dist (tipMark i) (tipMark j) := by
    change 2 * s.RStar < dist (marks s W append i) (marks s W append j)
    rw [dist_marks_of_ne s W append hne]
    by_cases h : i ∈ append ∨ j ∈ append
    · have hAdd : 12000 * (s.H : ℝ) ≤ ell i + ell j := by
        rcases h with hi | hj
        · have he : ell i = 12000 * (s.H : ℝ) := by simp [ell, extensionHeight, hi]
          linarith [hEll j]
        · have he : ell j = 12000 * (s.H : ℝ) := by simp [ell, extensionHeight, hj]
          linarith [hEll i]
      have hOld := hsep i j hne
      unfold PackingThresholds.Input.RPrime at hOld
      unfold PackingThresholds.Input.RStar
      change 2 * (s.R - (s.M : ℝ)) < dist (i : X) (j : X) + ell i + ell j
      linarith [Nat.cast_nonneg (α := ℝ) s.M]
    · have hi : i ∉ append := fun he ↦ h (Or.inl he)
      have hj : j ∉ append := fun he ↦ h (Or.inr he)
      simpa [extensionHeight, hi, hj] using hkeptSep i j hne hi hj
  have hLeaf (i : ↥W) : tipMark i ∈ leaves U := by
    refine PendantExtension.grownMark_mem_leaves base ell tree raised hTc hTv hbase Subtype.val_injective
      (show U ⊆ (PendantExtension.old base ell '' T) ∪ ⋃ j, arm j from Subset.rfl) i (hTips i) ?_
    intro hi
    apply hkeptLeaf i
    intro ha
    apply hi
    have hH : (0 : ℝ) < s.H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one s.one_le_H)
    change 0 < extensionHeight s W append i
    rw [extensionHeight, ite_eq_left ha]
    positivity
  obtain ⟨d⟩ := exists_cappedTerminalSites raised tipMark s.RStar_pos.le
  have hcard' : 3 ≤ Fintype.card ↥W := by simpa only [Fintype.card_coe] using hcard
  have hprivate := PendantExtension.original_privateTrees_height base ell tree raised hEll hcard'
    d (extensionHeight_le_RStar s W append) hTc hTv hbase hcandidates hsep hmax
  have hRaised := PendantExtension.enlarged_privateTrees_height base ell raised hEll d
    (show U ⊆ (PendantExtension.old base ell '' T) ∪ ⋃ j, arm j from Subset.rfl) hF
    (fun i ↦ (hprivate i).2.2.1) (fun i ↦ (hprivate i).2.2.2)
  have hneTop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLength
  have hLen := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLength
  have hNonneg : 0 ≤ (s.k : ℝ)^2 + ∑ i, extensionHeight s W append i :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ extensionHeight_nonneg s W append i)
  rw [ENNReal.toReal_ofReal hNonneg, sum_extensionHeight] at hLen
  have hBound := s.enlarged_length_bound hLen hcount
  exact ⟨⟨raised, hT₀c, hT₀v, hUc, hUv, hneTop, hBound, hF, hSep, hLeaf, d,
    (fun i ↦ (hprivate i).1), (fun i ↦ (hprivate i).2.1), (fun i ↦ (hprivate i).2.2.1),
    (fun i ↦ (hprivate i).2.2.2), (fun i ↦ (hRaised i).2)⟩⟩

end AbstractSetup

section Concrete

variable [CompactSpace X]

/-- Compactness uses the attached finite family of compact intervals. -/
theorem space_compact : CompactSpace (Space s W append) :=
  PendantExtension.compactSpace (Subtype.val : ↥W → X) (extensionHeight s W append)

attribute [local instance] space_compact

/-- The pendant space has the concrete real-tree metric. -/
theorem space_treeMetric (tree : TreeMetric X) : TreeMetric (Space s W append) :=
  ⟨PendantExtension.fourPoint tree.1 _ _,
    PendantExtension.hasMidpoints (Subtype.val : ↥W → X) (extensionHeight s W append)
      (fun a b ↦ ((treeMetric_iff X).mp tree a b).1)⟩

variable [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : PackingExtremal.Input T k} (P : I.ExtremalPackings)

omit [CompactSpace X] in
theorem recent_card_at_least_three : 3 ≤ P.recent.card := by
  have hr := I.thresholds.q_H_spec_real
  have hkH := I.thresholds.H_le_k_real
  have hk : (10 ^ 12 : ℝ) ≤ I.thresholds.k := by exact_mod_cast I.thresholds.large_k
  norm_num at hkH
  have h3 : 3 ≤ (P.recent.card : ℝ) := by rw [P.recent_card]; linarith
  exact_mod_cast h3

omit [CompactSpace X] in
theorem recent_nonempty : Nonempty ↥P.recent :=
  (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3) (recent_card_at_least_three P))).to_subtype

omit [CompactSpace X] in
theorem recent_nontrivial : Nontrivial ↥P.recent := by
  have hcard : 1 < Fintype.card ↥P.recent := by
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by norm_num : 1 < 3) (recent_card_at_least_three P)
  exact ⟨Fintype.one_lt_card_iff.mp hcard⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem relaxedRadius_eq_RPrime : I.relaxedRadius = I.thresholds.RPrime := by
  rw [PackingExtremal.Input.relaxedRadius, PackingThresholds.Input.RPrime,
    PackingThresholds.Input.R, I.rank_eq]
  norm_num

/-- The extremal packings and the certified append set determine the augmented
terminal geometry within the explicit V3 length budget. -/
theorem exists_augmented_setup [Nonempty ↥P.recent]
    [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
    [BorelSpace (Space I.thresholds P.recent P.appendSet)]
    (tree : TreeMetric X) (hT : Piece T k) :
    Nonempty (Setup I.thresholds P.recent P.appendSet T) := by
  let t := I.thresholds
  have hRadius := relaxedRadius_eq_RPrime (I := I)
  have raised := space_treeMetric t P.recent P.appendSet tree
  have hT' : Piece T t.k := I.rank_eq.symm ▸ hT
  refine exists_setup t P.recent P.appendSet tree raised hT'
    (fun _ hx ↦ I.net_subset (P.recent_packing.1 hx)) I.net_contains_leaves
    (recent_card_at_least_three P) ?_ ?_
    (PackingAppendTransfer.appendSet_card_lt_three_point_one_D0 P tree hT) ?_ ?_
    (enlarged_length_le_of_piece t P.recent P.appendSet tree raised hT')
  · intro i j hne
    have h := P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
    simpa only [hRadius] using h
  · intro i y hy hsep
    have hpos : 0 ≤ I.relaxedRadius := hRadius.symm ▸ t.RPrime_pos.le
    exact P.recent_hull_update_le hpos i hy (by simpa only [hRadius] using hsep)
  · intro i j hne hi hj
    exact P.old_packing.2.1 (P.unappended_in_old_and_leaves hi).1
      (P.unappended_in_old_and_leaves hj).1 (fun e ↦ hne (Subtype.ext e))
  · exact fun i hi ↦ (P.unappended_in_old_and_leaves hi).2

end Concrete

/-- The §7.3 reserve for the central demands and the subsequent triple stage. -/
@[expose] noncomputable def exceptionalSlack (s : PackingThresholds.Input) : ℝ :=
  2000 * (s.H : ℝ)

namespace Setup

open GreedyBallPacking

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

attribute [local instance] space_compact

variable {T : Set X} {k : ℕ} {I : PackingExtremal.Input T k} (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent]
variable [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- Reindex the 1-net cover at the second threshold and assign the central
demands to a small set of terminal sites. The private demands throughout
are restricted to the original tree. -/
theorem exists_central_assignment
    (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) :
    let s := I.thresholds
    let T₀ := original s P.recent P.appendSet T
    ∃ (E : Finset ↥P.recent) (assigned : ↥P.recent → Set (Space s P.recent P.appendSet)),
      E.card ≤ 100 * s.H ∧
      (E.card : ℝ) ≤ 1 + 14 * s.delta / (s.k : ℝ) ∧
      (∀ i ∈ E, assigned i ⊆ T₀) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i,
        dist a b ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      (∀ i ∉ E, ∀ a ∈ A.sites.privateTree A.tree T₀ i,
        ∀ b ∈ A.sites.privateTree A.tree T₀ i, dist a b ≤ 2 * (s.RStar - exceptionalSlack s)) ∧
      T₀ ⊆ (⋃ i : ↥E, assigned i) ∪
        ⋃ i : {i // i ∉ E}, A.sites.privateTree A.tree T₀ i.val := by
  classical
  let t := I.thresholds
  let T₀ := original t P.recent P.appendSet T
  let U := enlarged t P.recent P.appendSet T
  let Y := Space t P.recent P.appendSet
  let e := embed t P.recent P.appendSet
  let F := indexedTreeSpan (marks t P.recent P.appendSet)
  let μ := RealTree.lengthMeasure Y
  let : Nontrivial ↥P.recent := recent_nontrivial P
  have he : Isometry e := isometry_embed t P.recent P.appendSet
  have hcard : (Fintype.card ↥P.recent : ℝ) = t.r := by
    change (Fintype.card ↥P.recent : ℝ) = (I.thresholds.q (6000 * I.thresholds.H) : ℝ)
    have hcardNat : Fintype.card ↥P.recent = I.thresholds.q (6000 * I.thresholds.H) := by
      simpa only [Fintype.card_coe] using P.recent_card
    exact_mod_cast hcardNat
  have hbudget : (μ U).toReal ≤ (Fintype.card ↥P.recent : ℝ) * t.RStar + t.delta := by
    rw [hcard, PackingThresholds.Input.delta]
    linarith only [A.length_bound]
  obtain ⟨_, hdeficit, _, hmiddle⟩ := A.sites.terminal_sites_length_budget A.tree
    A.mark_subset A.length_ne_top A.mark_separated hbudget
  have hdefNonneg : 0 ≤ ∑ i, (t.RStar - A.sites.stemLength i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (A.sites.stemLength_le i)
  have hFlen : (μ F).toReal ≤ (μ U).toReal :=
    ENNReal.toReal_mono A.length_ne_top (measure_mono A.mark_subset)
  have hstrict : t.r * t.RStar < (t.k : ℝ)^2 + t.slack := by
    rw [← hcard]
    linarith only [hdeficit, hdefNonneg, hFlen, A.length_bound]
  have hB : (μ (U \ F)).toReal = (μ U).toReal - (μ F).toReal :=
    CappedTerminalSites.measureReal_diff_eq_sub_of_subset (μ := μ) A.mark_subset
      (indexedTreeSpan_isCompact A.tree (marks t P.recent P.appendSet)).isClosed.measurableSet
      A.length_ne_top
  have hcentral : (μ A.sites.connector).toReal + 2 * (μ (U \ F)).toReal ≤ 2 * t.delta := by
    rw [hB]
    exact hmiddle
  have hH : (1 : ℝ) ≤ t.H := by exact_mod_cast t.one_le_H
  have hM : (t.M : ℝ) ≤ t.H := by exact_mod_cast t.M_le_H
  have hHk := t.H_le_k_real
  norm_num at hHk
  have hΔUpper : t.delta ≤ 3 * (t.H : ℝ) * (t.k : ℝ) := by
    refine (t.delta_upper hstrict).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    linarith only [t.A_le_two_H, hH]
  have hCap : (t.k : ℝ) / 2 ≤ t.RStar - 4 * exceptionalSlack t := by
    unfold PackingThresholds.Input.RStar PackingThresholds.Input.R exceptionalSlack
    linarith only [hH, hM, hHk]
  have hcoverRadius : t.RPrime + 1 ≤ t.RStar - 2 * exceptionalSlack t := by
    unfold PackingThresholds.Input.RPrime PackingThresholds.Input.RStar exceptionalSlack
    linarith only [hH, hM]
  have hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T := by
    obtain ⟨n, x, rfl⟩ := exists_piece_span_succ hT
    exact fun _ ha _ hb ↦ RealTree.segment_subset_span tree.1
      (fun a b ↦ ((treeMetric_iff X).mp tree a b).1) x ha hb
  have horigin (x : X) (hx : x ∈ T) : ∃ z ∈ I.net, dist x z ≤ (1 : ℝ) := by
    obtain ⟨z, hz, hzx⟩ := I.net_covers x hx
    exact ⟨z, hz, by simpa only [dist_comm] using hzx⟩
  obtain ⟨o, ho⟩ := hT.1
  obtain ⟨C, hcov⟩ := exists_deepestCover_cover_of_net tree hTconv ho t.RPrime_pos.le
    I.net I.net_subset horigin
  have hpack : IsMaximumPacking I.net P.recent t.RPrime := by
    simpa only [relaxedRadius_eq_RPrime] using P.recent_packing
  obtain ⟨_, ⟨index, hindex⟩, _⟩ := maximum_packing_reindexes C hpack
  let orig (i : ↥P.recent) : Y := e (C.centres (index i))
  have horig (i : ↥P.recent) : orig i ∈ T₀ :=
    mem_image_of_mem e (C.centres_mem _ (index i).property)
  have hwi (i : ↥P.recent) : e i ∈ closedBall (orig i) (t.RStar - 2 * exceptionalSlack t) := by
    change dist (e i) (e (C.centres (index i))) ≤ _
    rw [he.dist_eq]
    exact (hindex i).trans ((le_add_of_nonneg_right zero_le_one).trans hcoverRadius)
  have hcover (z : Y) (hz : z ∈ T₀) :
      ∃ i, z ∈ closedBall (orig i) (t.RStar - 2 * exceptionalSlack t) := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨j, hj, hj'⟩ := hcov x hx
    refine ⟨index.symm ⟨j, hj⟩, ?_⟩
    change dist (e x) (e (C.centres (index (index.symm ⟨j, hj⟩)))) ≤ _
    rw [he.dist_eq, Equiv.apply_symm_apply]
    exact hj'.trans hcoverRadius
  have hwCap (i : ↥P.recent) : dist (A.sites.site i) (e i) ≤ t.RStar := by
    linarith [A.original_stem i, A.sites.stemLength_le i, extensionHeight_nonneg t P.recent P.appendSet i]
  have hk : 0 < t.k := t.one_le_k
  exact A.sites.exists_central_exceptional_assignment_of_length_budget A.tree
    A.original_compact A.original_convex (show T₀ ⊆ U from fun _ hz ↦ Or.inl hz)
    A.enlarged_compact A.enlarged_convex A.length_ne_top A.mark_subset A.original_sites A.mark_separated
    (fun i ↦ e i) A.original_marks hwCap A.original_height hk t.one_le_H
    (by unfold exceptionalSlack; positivity) hCap hΔUpper hcentral orig horig hwi hcover

end Setup

end Burning.PackingRaised
