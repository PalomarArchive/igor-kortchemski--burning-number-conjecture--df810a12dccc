module

public import Burning.SplitLeaves

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees BGW.MetricMeasure
open RealTree (segment segment_comm)

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private noncomputable def splitSample {n : ℕ} (x : Fin n → X) (A : Finset (Fin n)) :
    Fin A.card → X := fun j => x (A.equivFin.symm j).val

private noncomputable def splitPart {n : ℕ} (x : Fin n → X) (A : Finset (Fin n)) (p : X) : Set X :=
    span (Fin.cons p (splitSample x A))

private noncomputable def splitPartLength {n : ℕ} (x : Fin n → X)
    (A : Finset (Fin n)) (p : X) : ℝ :=
    spanLength (Fin.cons p (splitSample x A))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_splitPartLength (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (A : Finset (Fin n)) :
    Continuous (splitPartLength x A) := by
  change Continuous (fun p : X => spanLength (Fin.cons p (splitSample x A)))
  simp_rw [spanLength_matrix h]
  refine continuous_finsetSum _ fun i _ => (RealTree.continuous_stickLength i).comp ?_
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  let y (p : X) : Fin (A.card + 1) → X := Fin.cons p (splitSample x A)
  change Continuous (fun p : X => dist (y p j) (y p k))
  have hc (j : Fin (A.card + 1)) : Continuous (fun p : X => y p j) := by
    refine Fin.cases ?_ (fun _ => ?_) j
    · change Continuous (id : X → X)
      exact continuous_id
    · simpa only [y, Fin.cons_succ] using continuous_const
  exact (hc j).dist (hc k)


omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem anchor_mem_splitPart {n : ℕ} (x : Fin n → X) (A : Finset (Fin n)) (p : X) :
    p ∈ splitPart x A p := by
  change p ∈ RealTree.span (Fin.cons p (splitSample x A))
  simpa only [Fin.cons_zero] using
    RealTree.sample_mem_span (Fin.cons p (splitSample x A)) 0

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem sample_mem_splitPart {n : ℕ} (x : Fin n → X) (A : Finset (Fin n)) (p : X)
    {i : Fin n} (hi : i ∈ A) : x i ∈ splitPart x A p := by
  let j := A.equivFin ⟨i, hi⟩
  have heq : splitSample x A j = x i := by simp [splitSample, j]
  change x i ∈ RealTree.span (Fin.cons p (splitSample x A))
  simpa only [Fin.cons_succ, heq] using
    RealTree.sample_mem_span (Fin.cons p (splitSample x A)) j.succ

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem splitPart_subset {n : ℕ} (x : Fin n → X)
    {A : Finset (Fin n)} {p : X} {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hp : p ∈ S) (hx : ∀ i ∈ A, x i ∈ S) : splitPart x A p ⊆ S := by
  let y : Fin (A.card + 1) → X := Fin.cons p (splitSample x A)
  have hy (i : Fin (A.card + 1)) : y i ∈ S := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [y, Fin.cons_zero] using hp
    · simpa only [y, Fin.cons_succ, splitSample] using hx _ (A.equivFin.symm j).property
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  exact hconv _ (hy i) _ (hy j) hj

omit [MeasurableSpace X] [BorelSpace X] in
private theorem splitParts_union {n : ℕ} (h : TreeMetric X) (x : Fin n → X)
    (A : Finset (Fin n)) {p : X} (hp : p ∈ span x) :
    splitPart x A p ∪ splitPart x (Finset.univ \ A) p = span x := by
  classical
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hconv : ∀ a ∈ span x, ∀ b ∈ span x, segment a b ⊆ span x :=
    fun a ha b hb => RealTree.segment_subset_span h.1 hseg x ha hb
  have hleft := splitPart_subset x (A := A) hconv hp (fun i _ => RealTree.sample_mem_span x i)
  have hright := splitPart_subset x (A := Finset.univ \ A) hconv hp
    (fun i _ => RealTree.sample_mem_span x i)
  refine Subset.antisymm (union_subset hleft hright) ?_
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  have wing (i : Fin n) : segment p (x i) ⊆ splitPart x A p ∪
      splitPart x (Finset.univ \ A) p := by
    by_cases hA : i ∈ A
    · exact (RealTree.segment_subset_span h.1 hseg _
        (anchor_mem_splitPart x A p) (sample_mem_splitPart x A p hA)).trans subset_union_left
    · have hB := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩
      exact (RealTree.segment_subset_span h.1 hseg _
        (anchor_mem_splitPart x _ p) (sample_mem_splitPart x _ p hB)).trans subset_union_right
  rcases segment_subset_union_segments h.1 (x i) (x j) p hj with hz | hz
  · exact wing i (segment_comm (x i) p ▸ hz)
  · exact wing j hz

omit [MeasurableSpace X] [BorelSpace X] in
private theorem splitParts_represent {n : ℕ} (h : TreeMetric X) (x : Fin n → X)
    {p : X} {P Q : Set X} (hs : PointSplit (span x) p P Q) :
    ∃ A : Finset (Fin n), p ∈ span x ∧
      splitPart x A p = P ∧ splitPart x (Finset.univ \ A) p = Q := by
  classical
  let A := Finset.univ.filter fun i => x i ∈ P
  have hp : p ∈ P ∩ Q := by rw [hs.inter_eq]; exact mem_singleton _
  have hpS : p ∈ span x := hs.union_eq ▸ Or.inl hp.1
  have hleft : splitPart x A p ⊆ P := splitPart_subset x hs.left_subtree.convex hp.1
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hright : splitPart x (Finset.univ \ A) p ⊆ Q := by
    refine splitPart_subset x hs.right_subtree.convex hp.2 (fun i hi => ?_)
    have hxi : x i ∈ P ∪ Q := hs.union_eq.symm ▸ RealTree.sample_mem_span x i
    exact hxi.resolve_left (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩))
  have hu := splitParts_union h x A hpS
  refine ⟨A, hpS, Subset.antisymm hleft ?_, Subset.antisymm hright ?_⟩
  · intro z hz
    have hz' : z ∈ splitPart x A p ∪ splitPart x (Finset.univ \ A) p :=
      hu.symm ▸ (hs.union_eq ▸ Or.inl hz)
    rcases hz' with hz' | hz'
    · exact hz'
    · have hzp : z ∈ P ∩ Q := ⟨hz, hright hz'⟩
      rw [hs.inter_eq] at hzp
      exact hzp.symm ▸ anchor_mem_splitPart x A p
  · intro z hz
    have hz' : z ∈ splitPart x A p ∪ splitPart x (Finset.univ \ A) p :=
      hu.symm ▸ (hs.union_eq ▸ Or.inr hz)
    rcases hz' with hz' | hz'
    · have hzp : z ∈ P ∩ Q := ⟨hleft hz', hz⟩
      rw [hs.inter_eq] at hzp
      exact hzp.symm ▸ anchor_mem_splitPart x _ p
    · exact hz'

private theorem splitParts_eligible {n : ℕ} (h : TreeMetric X) (x : Fin (n + 1) → X)
    (A : Finset (Fin (n + 1))) {p : X} (hp : p ∈ span x) :
    (splitPartLength x A p + splitPartLength x (Finset.univ \ A) p = spanLength x) ↔
      PointSplit (span x) p (splitPart x A p) (splitPart x (Finset.univ \ A) p) := by
  classical
  let B := Finset.univ \ A
  let P := splitPart x A p
  let Q := splitPart x B p
  let μ := RealTree.lengthMeasure X
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hs (T : Finset (Fin (n + 1))) : CompactSubtree (splitPart x T p) :=
    ⟨RealTree.isCompact_span h.1 hseg _, fun _ ha _ hb => RealTree.segment_subset_span h.1 hseg _ ha hb⟩
  have hsum := measure_union_add_inter (μ := μ) P (hs B).compact.isClosed.measurableSet
  rw [show P ∪ Q = span x from splitParts_union h x A hp] at hsum
  have hP : μ P = ENNReal.ofReal (splitPartLength x A p) := length_span h _
  have hQ : μ Q = ENNReal.ofReal (splitPartLength x B p) := length_span h _
  have hL : μ (span x) = ENNReal.ofReal (spanLength x) := length_span h x
  have hnonneg {m : ℕ} (z : Fin (m + 1) → X) : 0 ≤ spanLength z :=
    Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  have hnnA : 0 ≤ splitPartLength x A p := hnonneg (Fin.cons p (splitSample x A))
  have hnnB : 0 ≤ splitPartLength x B p := hnonneg (Fin.cons p (splitSample x B))
  have hfin : μ (P ∩ Q) ≠ ⊤ := ne_top_of_le_ne_top
    (hP.symm ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have hm := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (hL.symm ▸ ENNReal.ofReal_ne_top) hfin,
    ENNReal.toReal_add (hP.symm ▸ ENNReal.ofReal_ne_top) (hQ.symm ▸ ENNReal.ofReal_ne_top),
    hP, hQ, hL, ENNReal.toReal_ofReal (hnonneg x), ENNReal.toReal_ofReal hnnA,
    ENNReal.toReal_ofReal hnnB] at hm
  change splitPartLength x A p + splitPartLength x B p = spanLength x ↔ PointSplit (span x) p P Q
  constructor
  · intro ht
    have hzero : (μ (P ∩ Q)).toReal = 0 := by linarith
    have hμzero : μ (P ∩ Q) = 0 := by
      rw [← ENNReal.ofReal_toReal hfin, hzero, ENNReal.ofReal_zero]
    have hpP : p ∈ P := anchor_mem_splitPart x A p
    have hpQ : p ∈ Q := anchor_mem_splitPart x B p
    refine ⟨splitParts_union h x A hp, ?_, hs A, hs B⟩
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hpP, hpQ⟩)
    rintro z ⟨hzP, hzQ⟩
    have hmono := measure_mono (μ := μ) (subset_inter ((hs A).convex p hpP z hzP)
      ((hs B).convex p hpQ z hzQ))
    rw [hμzero, RealTree.lengthMeasure_segment h.1 (hseg p z)] at hmono
    have hz := ENNReal.ofReal_eq_zero.mp (le_antisymm hmono bot_le)
    exact (dist_eq_zero.mp (le_antisymm hz dist_nonneg)).symm
  · intro hsplit
    rw [hsplit.inter_eq, skeletal_length_singleton h p, ENNReal.toReal_zero, add_zero] at hm
    exact hm.symm

/-- The larger side length has a minimum over all one-point splits of a
finite span. A split is determined by the cut point and a division of
the finitely many generating marks. For each fixed division, the range
of admissible length pairs is compact. -/
theorem exists_minimum_span_split (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) :
    ∃ (p : X) (P Q : Set X), PointSplit (span x) p P Q ∧
      ∀ (q : X) (U V : Set X), PointSplit (span x) q U V →
        max (RealTree.lengthMeasure X P).toReal (RealTree.lengthMeasure X Q).toReal ≤
          max (RealTree.lengthMeasure X U).toReal (RealTree.lengthMeasure X V).toReal := by
  classical
  let decisions := Finset (Fin (n + 1))
  let cost (A : decisions) (p : X) :=
    max (splitPartLength x A p) (splitPartLength x (Finset.univ \ A) p)
  let good (A : decisions) : Set X :=
    span x ∩ {p | splitPartLength x A p + splitPartLength x (Finset.univ \ A) p = spanLength x}
  let costs : Set ℝ := ⋃ A : decisions, cost A '' good A
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hS : CompactSubtree (span x) := ⟨RealTree.isCompact_span h.1 hseg x,
    fun _ ha _ hb => RealTree.segment_subset_span h.1 hseg x ha hb⟩
  have hcompact : IsCompact costs := by
    change IsCompact (⋃ A : decisions, cost A '' good A)
    refine isCompact_iUnion fun A => ?_
    exact (hS.compact.inter_right
      (isClosed_eq ((continuous_splitPartLength h x A).add
        (continuous_splitPartLength h x (Finset.univ \ A))) continuous_const)).image
      ((continuous_splitPartLength h x A).max (continuous_splitPartLength h x (Finset.univ \ A)))
  let p₀ := x 0
  have hp₀ : p₀ ∈ span x := RealTree.sample_mem_span x 0
  have hsingle : CompactSubtree ({p₀} : Set X) := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro a (rfl : a = p₀) b (rfl : b = p₀) z hz
    have hd := RealTree.mem_segment_iff.mp hz
    rw [dist_self] at hd
    change z = p₀
    apply dist_eq_zero.mp
    linarith [dist_nonneg (x := p₀) (y := z), dist_nonneg (x := z) (y := p₀)]
  have htrivial : PointSplit (span x) p₀ (span x) {p₀} :=
    ⟨union_eq_left.mpr (singleton_subset_iff.mpr hp₀),
      inter_eq_right.mpr (singleton_subset_iff.mpr hp₀), hS, hsingle⟩
  have hnonempty : costs.Nonempty := by
    obtain ⟨A, hp, hA, hB⟩ := splitParts_represent h x htrivial
    have hsplit : PointSplit (span x) p₀ (splitPart x A p₀)
        (splitPart x (Finset.univ \ A) p₀) := by simpa only [hA, hB] using htrivial
    exact ⟨cost A p₀, mem_iUnion.mpr ⟨A, ⟨p₀, ⟨hp, (splitParts_eligible h x A hp).mpr hsplit⟩, rfl⟩⟩⟩
  obtain ⟨v, hv, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_id.continuousOn
  obtain ⟨A, p, hp, rfl⟩ := mem_iUnion.mp hv
  have cost_eq (A : decisions) (p : X) :
      cost A p = max (RealTree.lengthMeasure X (splitPart x A p)).toReal
        (RealTree.lengthMeasure X (splitPart x (Finset.univ \ A) p)).toReal := by
    have hlen (D : decisions) :
        (RealTree.lengthMeasure X (splitPart x D p)).toReal = splitPartLength x D p := by
      rw [show RealTree.lengthMeasure X (splitPart x D p) =
        ENNReal.ofReal (splitPartLength x D p) from length_span h _]
      apply ENNReal.toReal_ofReal
      unfold splitPartLength spanLength
      exact Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
    rw [hlen, hlen]
  refine ⟨p, splitPart x A p, splitPart x (Finset.univ \ A) p,
    (splitParts_eligible h x A hp.1).mp hp.2, ?_⟩
  intro q U V hq
  obtain ⟨B, hqS, hU, hV⟩ := splitParts_represent h x hq
  have hsplit : PointSplit (span x) q (splitPart x B q)
      (splitPart x (Finset.univ \ B) q) := by simpa only [hU, hV] using hq
  have hcost : cost B q ∈ costs :=
    mem_iUnion.mpr ⟨B, ⟨q, ⟨hqS, (splitParts_eligible h x B hqS).mpr hsplit⟩, rfl⟩⟩
  have hle : cost A p ≤ cost B q := hmin hcost
  rw [cost_eq, cost_eq, hU, hV] at hle
  exact hle

end Burning
