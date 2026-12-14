module

public import Burning.Geometry.PendantLeaves
public import Burning.Geometry.PendantLength
public import Burning.Geometry.ManyCentralSeparation
public import Burning.Geometry.FewCertificate

public section

namespace Burning.ManyAugmentation

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm)
open scoped Classical

attribute [local instance] PendantExtension.metricSpace

variable {X : Type*} [MetricSpace X]
variable (s : SeparationThresholds.Input) (W : Finset X) (append : Finset ↥W)

/-- The extension is attached at exactly the selected old marks. -/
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
    (hsep : ∀ i j : ↥W, i ≠ j → 2 * s.deepestRadius < dist (i : X) (j : X))
    (hmax : ∀ (i : ↥W) y, y ∈ candidates →
      (∀ j k, j ≠ k → 2 * s.deepestRadius < dist (Function.update Subtype.val i y j) (Function.update Subtype.val i y k)) →
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update Subtype.val i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan (Subtype.val : ↥W → X))).toReal)
    (hcount : append.card < 20 * s.D0)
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
      unfold SeparationThresholds.Input.deepestRadius at hOld
      unfold SeparationThresholds.Input.RStar
      change 2 * ((s.k : ℝ) - 1 / 2 - s.M) < dist (i : X) (j : X) + ell i + ell j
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

namespace Setup

open GreedyBallPacking

omit [MeasurableSpace X] [BorelSpace X] in
/-- Use the 1-net on the original metric tree, then embed its greedy centres
to obtain the exceptional demands in the concrete enlarged tree. -/
theorem exists_central_assignment [Nonempty ↥W] {T : Set X} (A : Setup s W append T)
    (tree : TreeMetric X) (net : Finset X) (hnetSub : (net : Set X) ⊆ T)
    (hnet : ∀ x ∈ T, ∃ z ∈ net, dist x z ≤ 1) (hpack : IsMaximumPacking net W s.deepestRadius)
    (hWcard : (W.card : ℝ) = s.r) :
    ∃ (E : Finset ↥W) (assigned : ↥W → Set (Space s W append)), E.card ≤ 100 * s.H ∧
      (E.card : ℝ) ≤ 1 + 14 * s.delta / (s.k : ℝ) ∧
      (∀ i ∈ E, assigned i ⊆ original s W append T) ∧
      (∀ i ∈ E, ∀ a ∈ assigned i, ∀ b ∈ assigned i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      (∀ i ∉ E, ∀ a ∈ A.sites.privateTree A.tree (original s W append T) i,
        ∀ b ∈ A.sites.privateTree A.tree (original s W append T) i, dist a b ≤ 2 * (s.RStar - s.exceptionalSlack)) ∧
      original s W append T ⊆ (⋃ i : ↥E, assigned i) ∪
        ⋃ i : {i // i ∉ E}, A.sites.privateTree A.tree (original s W append T) i.val := by
  let e := embed s W append
  have he : Isometry e := isometry_embed s W append
  have hcard : (Fintype.card ↥W : ℝ) = s.r := by rwa [Fintype.card_coe]
  have hcardLarge : 3 ≤ W.card := by
    have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
    have hr := s.q_H_spec_real
    have hkH := s.H_le_k_real
    norm_num at hkH
    have h3 : 3 ≤ (W.card : ℝ) := by
      rw [hWcard, SeparationThresholds.Input.r]
      linarith
    exact_mod_cast h3
  have hntr : 1 < Fintype.card ↥W := by rw [Fintype.card_coe]; omega
  let : Nontrivial ↥W := ⟨Fintype.one_lt_card_iff.mp hntr⟩
  have hTconv : ∀ a ∈ T, ∀ b ∈ T, segment a b ⊆ T := by
    intro a ha b hb z hz
    have hz' : e z ∈ segment (e a) (e b) := by
      simpa only [RealTree.mem_segment_iff, he.dist_eq] using hz
    obtain ⟨y, hy, hv⟩ := A.original_convex _ (mem_image_of_mem e ha) _ (mem_image_of_mem e hb) hz'
    exact he.injective hv ▸ hy
  have hne : T.Nonempty := Nonempty.elim ‹Nonempty ↥W› (fun i ↦ ⟨i.val, hnetSub (hpack.1 i.property)⟩)
  obtain ⟨orig, horig, hwi, hcov⟩ := exists_deepest_centres_of_threshold_net s tree hTconv hne
    net W hnetSub hnet hpack (Equiv.refl ↥W)
  have hwi' (i : ↥W) : e i ∈ closedBall (e (orig i)) (s.RStar - 2 * s.exceptionalSlack) := by
    simpa only [mem_closedBall, he.dist_eq, Equiv.refl_apply] using hwi i
  have hc' (z : Space s W append) (hz : z ∈ original s W append T) :
      ∃ i, z ∈ closedBall (e (orig i)) (s.RStar - 2 * s.exceptionalSlack) := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨i, hi⟩ := hcov x hx
    refine ⟨i, ?_⟩
    change e x ∈ closedBall (e (orig i)) (s.RStar - 2 * s.exceptionalSlack)
    simpa only [mem_closedBall, he.dist_eq] using hi
  have hwCap (i : ↥W) : dist (A.sites.site i) (e i) ≤ s.RStar := by
    linarith [A.original_stem i, A.sites.stemLength_le i, extensionHeight_nonneg s W append i]
  exact A.sites.exists_central_exceptional_assignment_of_thresholds s A.tree
    A.original_compact A.original_convex (fun _ hz ↦ Or.inl hz) A.enlarged_compact A.enlarged_convex
    A.length_ne_top A.mark_subset A.length_bound hcard A.original_sites A.mark_separated
    (fun i ↦ e i) A.original_marks hwCap A.original_height
    (fun i ↦ e (orig i)) (fun i ↦ mem_image_of_mem e (horig i)) hwi' hc'

end Setup

end Burning.ManyAugmentation
