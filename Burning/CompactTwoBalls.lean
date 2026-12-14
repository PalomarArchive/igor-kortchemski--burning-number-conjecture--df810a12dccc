module

public import Burning.Geometry.SubtreeLength
public import Burning.Geometry.BallTraces

public section

namespace Burning

open Set Filter MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal Topology

/-- The finite-span form of the two-ball split theorem.  Keeping this as an explicit
interface makes the compact extension independent of the finite geometric proof. -/
@[expose] def FiniteSpanTwoBallSplit (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∀ (_ : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X) {P Q : Set X},
    span x = P ∪ Q →
    (∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P) →
    (∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q) →
    ∀ {splitLength : ℝ}, 0 ≤ splitLength →
    RealTree.lengthMeasure X P ≤ ENNReal.ofReal splitLength →
    RealTree.lengthMeasure X Q ≤ ENNReal.ofReal splitLength →
    ∃ A B : ℝ, 0 ≤ B ∧ B ≤ A ∧ 3 * A + B = spanLength x ∧ A ≤ splitLength / 2 ∧
      A + B ≤ spanLength x / 2 ∧
      (∃ o ∈ span x, span x ⊆ Metric.closedBall o (A + B)) ∧
      ∀ t, 0 ≤ t → t ≤ B → ∃ c ∈ span x, ∃ d ∈ span x,
        span x ⊆ Metric.closedBall c (A + t) ∪ Metric.closedBall d (B - t)

namespace CompactTwoBalls

private theorem span_mono_of_mem {X : Type*} [MetricSpace X] [CompactSpace X]
    (h : TreeMetric X)
    {m n : ℕ} {x : Fin m → X} {y : Fin n → X} (hxy : ∀ i, x i ∈ span y) :
    span x ⊆ span y := by
  intro z hz
  simp only [span, mem_iUnion] at hz
  obtain ⟨i, j, hz⟩ := hz
  exact RealTree.segment_subset_span h.1 (fun a b => ((treeMetric_iff X).mp h a b).1)
    y (hxy i) (hxy j) hz

private theorem span_convex {X : Type*} [MetricSpace X] [CompactSpace X]
    (h : TreeMetric X)
    {n : ℕ} (x : Fin n → X) (a : X) (ha : a ∈ span x) (b : X) (hb : b ∈ span x) :
    segment a b ⊆ span x :=
  RealTree.segment_subset_span h.1 (fun a b => ((treeMetric_iff X).mp h a b).1) x ha hb

private theorem convex_union_of_mem {X : Type*} [MetricSpace X] (h : TreeMetric X)
    {P Q : Set X} (hP : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q) {x : X} (hxP : x ∈ P) (hxQ : x ∈ Q) :
    ∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, segment a b ⊆ P ∪ Q := by
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hP a ha b hb).trans subset_union_left
  · exact (segment_subset_union_segments h.1 a b x).trans
      (union_subset_union (hP a ha x hxP) (hQ x hxQ b hb))
  · exact (segment_subset_union_segments h.1 a b x).trans
      (union_subset ((hQ a ha x hxQ).trans subset_union_right)
        ((hP x hxP b hb).trans subset_union_left))
  · exact (hQ a ha b hb).trans subset_union_right

private theorem tendsto_spanLength_of_dense {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (h : TreeMetric X) {N : ℕ → ℕ}
    (x : ∀ n, Fin (N n + 1) → X) (hmono : Monotone (fun n => span (x n)))
    (hskeleton : RealTree.skeleton X ⊆ ⋃ n, span (x n)) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : RealTree.lengthMeasure X univ = ENNReal.ofReal L) :
    Tendsto (fun n => spanLength (x n)) atTop (𝓝 L) := by
  have hmeas (n : ℕ) : MeasurableSet (span (x n)) :=
    (RealTree.isCompact_span h.1 (fun a b => ((treeMetric_iff X).mp h a b).1)
      (x n)).isClosed.measurableSet
  have hmass : RealTree.lengthMeasure X univ =
      RealTree.lengthMeasure X (⋃ n, span (x n)) := by
    have hset : (⋃ n, span (x n)) ∩ RealTree.skeleton X = RealTree.skeleton X :=
      inter_eq_right.mpr hskeleton
    rw [RealTree.lengthMeasure_apply MeasurableSet.univ,
      RealTree.lengthMeasure_apply (MeasurableSet.iUnion hmeas), univ_inter, hset]
  have hsup : (⨆ n, RealTree.lengthMeasure X (span (x n))) =
      RealTree.lengthMeasure X univ := by
    rw [← hmono.measure_iUnion, ← hmass]
  have ht : Tendsto (fun n => RealTree.lengthMeasure X (span (x n))) atTop
      (𝓝 (RealTree.lengthMeasure X univ)) := by
    rw [← hsup]
    exact tendsto_atTop_iSup (fun _ _ hmn => measure_mono (hmono hmn))
  have ht' := (ENNReal.tendsto_toReal (hL.symm ▸ ENNReal.ofReal_ne_top)).comp ht
  have hnonneg (n : ℕ) : 0 ≤ spanLength (x n) := by
    unfold spanLength
    exact Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  simpa only [Function.comp_def, length_span h, ENNReal.toReal_ofReal (hnonneg _), hL,
    ENNReal.toReal_ofReal hL0] using ht'



private theorem mem_closedBall_of_tendsto {X : Type*} [MetricSpace X] {z C : X}
    {c : ℕ → X} {r : ℕ → ℝ} {R : ℝ} (hc : Tendsto c atTop (𝓝 C))
    (hr : Tendsto r atTop (𝓝 R)) (h : ∀ᶠ n in atTop, dist z (c n) ≤ r n) :
    dist z C ≤ R := by
  have hdist : Tendsto (fun n => dist z (c n)) atTop (𝓝 (dist z C)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).dist hc
  have ht := hr.sub hdist
  have hnonneg : 0 ≤ R - dist z C := ge_of_tendsto ht (h.mono fun n hn => by linarith)
  linarith

private theorem mem_union_closedBall_of_tendsto {X : Type*} [MetricSpace X] {z C D : X}
    {c d : ℕ → X} {r s : ℕ → ℝ} {R U : ℝ} (hc : Tendsto c atTop (𝓝 C))
    (hd : Tendsto d atTop (𝓝 D)) (hr : Tendsto r atTop (𝓝 R))
    (hs : Tendsto s atTop (𝓝 U))
    (h : ∀ᶠ n in atTop, z ∈ Metric.closedBall (c n) (r n) ∪
      Metric.closedBall (d n) (s n)) :
    z ∈ Metric.closedBall C R ∪ Metric.closedBall D U := by
  by_contra hz
  simp only [mem_union, Metric.mem_closedBall, not_or, not_le] at hz
  have hdistC : Tendsto (fun n => dist z (c n)) atTop (𝓝 (dist z C)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).dist hc
  have hdistD : Tendsto (fun n => dist z (d n)) atTop (𝓝 (dist z D)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).dist hd
  have htC := hdistC.sub hr
  have htD := hdistD.sub hs
  have hevC : ∀ᶠ n in atTop, 0 < dist z (c n) - r n :=
    (tendsto_order.1 htC).1 0 (sub_pos.mpr hz.1)
  have hevD : ∀ᶠ n in atTop, 0 < dist z (d n) - s n :=
    (tendsto_order.1 htD).1 0 (sub_pos.mpr hz.2)
  obtain ⟨n, hn, hnC, hnD⟩ := (h.and (hevC.and hevD)).exists
  rcases hn with hn | hn <;> simp only [Metric.mem_closedBall] at hn <;> linarith

universe u

/-- Compact two-piece split form of the finite-span two-ball theorem. -/
theorem compact_two_ball_of_split {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (hfinite : ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y], FiniteSpanTwoBallSplit Y)
    (h : TreeMetric X) {S P Q : Set X} (hS : IsCompact S) (hP : IsCompact P)
    (hQ : IsCompact Q) (hunion : S = P ∪ Q)
    (hSconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hPconv : ∀ a ∈ P, ∀ b ∈ P, segment a b ⊆ P)
    (hQconv : ∀ a ∈ Q, ∀ b ∈ Q, segment a b ⊆ Q)
    {s : X} (hsP : s ∈ P) (hsQ : s ∈ Q) {L splitLength : ℝ} (hL0 : 0 < L)
    (hL : RealTree.lengthMeasure X S = ENNReal.ofReal L) (hsplit0 : 0 ≤ splitLength)
    (hPlen : RealTree.lengthMeasure X P ≤ ENNReal.ofReal splitLength)
    (hQlen : RealTree.lengthMeasure X Q ≤ ENNReal.ofReal splitLength) :
    ∃ A B : ℝ, 0 ≤ B ∧ B ≤ A ∧ 3 * A + B = L ∧ A ≤ splitLength / 2 ∧
      A + B ≤ L / 2 ∧ (∃ o ∈ S, S ⊆ Metric.closedBall o (A + B)) ∧
      ∀ t, 0 ≤ t → t ≤ B → ∃ c ∈ S, ∃ d ∈ S,
        S ⊆ Metric.closedBall c (A + t) ∪ Metric.closedBall d (B - t) := by
  classical
  have hPS : P ⊆ S := by intro z hz; rw [hunion]; exact Or.inl hz
  have hQS : Q ⊆ S := by intro z hz; rw [hunion]; exact Or.inr hz
  have hsS : s ∈ S := hPS hsP
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP
  let : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hQ
  let : Nonempty ↥S := ⟨⟨s, hsS⟩⟩
  let : Nonempty ↥P := ⟨⟨s, hsP⟩⟩
  let : Nonempty ↥Q := ⟨⟨s, hsQ⟩⟩
  have htree : TreeMetric ↥S := treeMetric_subtype h hSconv
  let o : ↥S := ⟨s, hsS⟩
  let a (i : ℕ) : ↥S := ⟨TopologicalSpace.denseSeq ↥P i,
    hPS (TopologicalSpace.denseSeq ↥P i).property⟩
  let b (i : ℕ) : ↥S := ⟨TopologicalSpace.denseSeq ↥Q i,
    hQS (TopologicalSpace.denseSeq ↥Q i).property⟩
  let p (n : ℕ) : Fin (n + 1 + 1) → ↥S :=
    Fin.cons o (fun i : Fin (n + 1) => a i)
  let q (n : ℕ) : Fin (n + 1 + 1) → ↥S :=
    Fin.cons o (fun i : Fin (n + 1) => b i)
  let x (n : ℕ) : Fin ((n + 1) + (n + 1) + 1) → ↥S :=
    Fin.cons o (Fin.append (fun i : Fin (n + 1) => a i) (fun i : Fin (n + 1) => b i))
  have ha_p (n : ℕ) (i : Fin (n + 1)) : a i ∈ span (p n) := by
    change a i ∈ RealTree.span (p n)
    have hi := RealTree.sample_mem_span (p n) i.succ
    simpa only [p, Fin.cons_succ] using hi
  have hb_q (n : ℕ) (i : Fin (n + 1)) : b i ∈ span (q n) := by
    change b i ∈ RealTree.span (q n)
    have hi := RealTree.sample_mem_span (q n) i.succ
    simpa only [q, Fin.cons_succ] using hi
  have ho_p (n : ℕ) : o ∈ span (p n) := by
    change o ∈ RealTree.span (p n)
    have hi := RealTree.sample_mem_span (p n) 0
    simpa only [p, Fin.cons_zero] using hi
  have ho_q (n : ℕ) : o ∈ span (q n) := by
    change o ∈ RealTree.span (q n)
    have hi := RealTree.sample_mem_span (q n) 0
    simpa only [q, Fin.cons_zero] using hi
  have ho_x (n : ℕ) : o ∈ span (x n) := by
    change o ∈ RealTree.span (x n)
    have hi := RealTree.sample_mem_span (x n) 0
    simpa only [x, Fin.cons_zero] using hi
  have ha_x (n : ℕ) (i : Fin (n + 1)) : a i ∈ span (x n) := by
    change a i ∈ RealTree.span (x n)
    let k : Fin ((n + 1) + (n + 1) + 1) := (Fin.castAdd (n + 1) i).succ
    have hi := RealTree.sample_mem_span (x n) k
    simpa only [x, k, Fin.cons_succ, Fin.append_left] using hi
  have hb_x (n : ℕ) (i : Fin (n + 1)) : b i ∈ span (x n) := by
    change b i ∈ RealTree.span (x n)
    let k : Fin ((n + 1) + (n + 1) + 1) := (Fin.natAdd (n + 1) i).succ
    have hi := RealTree.sample_mem_span (x n) k
    simpa only [x, k, Fin.cons_succ, Fin.append_right] using hi
  have hp_x (n : ℕ) : span (p n) ⊆ span (x n) := by
    apply span_mono_of_mem htree
    intro i
    refine Fin.cases (ho_x n) (fun j => ha_x n j) i
  have hq_x (n : ℕ) : span (q n) ⊆ span (x n) := by
    apply span_mono_of_mem htree
    intro i
    refine Fin.cases (ho_x n) (fun j => hb_x n j) i
  have hx_union (n : ℕ) : span (x n) = span (p n) ∪ span (q n) := by
    apply Subset.antisymm
    · intro z hz
      simp only [span, mem_iUnion] at hz
      obtain ⟨i, j, hz⟩ := hz
      have hxmem (k : Fin ((n + 1) + (n + 1) + 1)) :
          x n k ∈ span (p n) ∪ span (q n) := by
        refine Fin.cases (Or.inl (ho_p n)) (fun k => ?_) k
        cases k using Fin.addCases with
        | left l => exact Or.inl (by simpa only [x, Fin.cons_succ, Fin.append_left] using ha_p n l)
        | right r => exact Or.inr (by simpa only [x, Fin.cons_succ, Fin.append_right] using hb_q n r)
      exact convex_union_of_mem htree (span_convex htree (p n)) (span_convex htree (q n))
        (ho_p n) (ho_q n) _ (hxmem i) _ (hxmem j) hz
    · exact union_subset (hp_x n) (hq_x n)
  have hp_mono : Monotone (fun n => span (p n)) := by
    intro m n hmn
    apply span_mono_of_mem htree
    intro i
    refine Fin.cases (ho_p n) (fun j => ?_) i
    let j' : Fin (n + 1) := Fin.castLE (Nat.add_le_add_right hmn 1) j
    change a j ∈ span (p n)
    rw [show a j = a j' by congr 1]
    exact ha_p n j'
  have hq_mono : Monotone (fun n => span (q n)) := by
    intro m n hmn
    apply span_mono_of_mem htree
    intro i
    refine Fin.cases (ho_q n) (fun j => ?_) i
    let j' : Fin (n + 1) := Fin.castLE (Nat.add_le_add_right hmn 1) j
    change b j ∈ span (q n)
    rw [show b j = b j' by congr 1]
    exact hb_q n j'
  have hx_mono : Monotone (fun n => span (x n)) := by
    intro m n hmn
    change span (x m) ⊆ span (x n)
    rw [hx_union m, hx_union n]
    exact union_subset_union (hp_mono hmn) (hq_mono hmn)
  let dense : ℕ ⊕ ℕ → ↥S := Sum.elim a b
  have hdense : DenseRange dense := by
    refine Metric.denseRange_iff.mpr fun z ε hε => ?_
    have hz : z.val ∈ P ∪ Q := by rw [← hunion]; exact z.property
    rcases hz with hzP | hzQ
    · obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp
        (TopologicalSpace.denseRange_denseSeq ↥P) ⟨z.val, hzP⟩ ε hε
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp
        (TopologicalSpace.denseRange_denseSeq ↥Q) ⟨z.val, hzQ⟩ ε hε
      exact ⟨Sum.inr i, hi⟩
  have hdense_mem (i : ℕ ⊕ ℕ) : dense i ∈ span (x (Sum.elim id id i)) := by
    cases i with
    | inl i =>
      change a i ∈ span (x i)
      simpa using ha_x i (Fin.last i)
    | inr i =>
      change b i ∈ span (x i)
      simpa using hb_x i (Fin.last i)
  have hskeleton : RealTree.skeleton ↥S ⊆ ⋃ n, span (x n) := by
    intro z hz
    rw [RealTree.skeleton_eq_iUnion_openSegment htree.1 hdense] at hz
    simp only [mem_iUnion, mem_range] at hz
    obtain ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, huv⟩ := hz
    let N := max (Sum.elim id id i) (Sum.elim id id j)
    refine mem_iUnion.mpr ⟨N, span_convex htree (x N) _
      (hx_mono (le_max_left _ _) (hdense_mem i)) _
      (hx_mono (le_max_right _ _) (hdense_mem j)) huv.1⟩
  have hdenseUnion : Dense (⋃ n, span (x n)) := by
    refine hdense.mono (range_subset_iff.mpr fun i => ?_)
    exact mem_iUnion.mpr ⟨Sum.elim id id i, hdense_mem i⟩
  have hLrel : RealTree.lengthMeasure ↥S univ = ENNReal.ofReal L :=
    (lengthMeasure_subtype_univ_eq h hS ⟨s, hsS⟩ hSconv).trans hL
  have hlength : Tendsto (fun n => spanLength (x n)) atTop (𝓝 L) :=
    tendsto_spanLength_of_dense htree x hx_mono hskeleton hL0.le hLrel
  have hpP (n : ℕ) : span (p n) ⊆ Subtype.val ⁻¹' P := by
    intro z hz
    simp only [span, mem_iUnion] at hz
    obtain ⟨i, j, hz⟩ := hz
    have hmem (k : Fin (n + 1 + 1)) : (p n k).val ∈ P := by
      refine Fin.cases hsP (fun l => ?_) k
      exact (TopologicalSpace.denseSeq ↥P l).property
    exact hPconv _ (hmem i) _ (hmem j) hz
  have hqQ (n : ℕ) : span (q n) ⊆ Subtype.val ⁻¹' Q := by
    intro z hz
    simp only [span, mem_iUnion] at hz
    obtain ⟨i, j, hz⟩ := hz
    have hmem (k : Fin (n + 1 + 1)) : (q n k).val ∈ Q := by
      refine Fin.cases hsQ (fun l => ?_) k
      exact (TopologicalSpace.denseSeq ↥Q l).property
    exact hQconv _ (hmem i) _ (hmem j) hz
  have hp_len (n : ℕ) : RealTree.lengthMeasure ↥S (span (p n)) ≤ ENNReal.ofReal splitLength :=
    calc
      _ ≤ RealTree.lengthMeasure ↥S (Subtype.val ⁻¹' P) := measure_mono (hpP n)
      _ = RealTree.lengthMeasure X P := lengthMeasure_subtype_preimage_eq h hS hP
        ⟨s, hsP⟩ hPS hSconv hPconv
      _ ≤ _ := hPlen
  have hq_len (n : ℕ) : RealTree.lengthMeasure ↥S (span (q n)) ≤ ENNReal.ofReal splitLength :=
    calc
      _ ≤ RealTree.lengthMeasure ↥S (Subtype.val ⁻¹' Q) := measure_mono (hqQ n)
      _ = RealTree.lengthMeasure X Q := lengthMeasure_subtype_preimage_eq h hS hQ
        ⟨s, hsQ⟩ hQS hSconv hQconv
      _ ≤ _ := hQlen
  have hdata (n : ℕ) := hfinite htree (x n) (hx_union n)
    (span_convex htree (p n)) (span_convex htree (q n)) hsplit0 (hp_len n) (hq_len n)
  choose A B hB0 hBA heq hA_split hradius hsingle htwo using hdata
  choose center hcenter_mem hcenter_cover using hsingle
  have hx_len_le (n : ℕ) : spanLength (x n) ≤ L := by
    have hm := measure_mono (μ := RealTree.lengthMeasure ↥S) (subset_univ (span (x n)))
    rw [length_span htree, hLrel] at hm
    exact (ENNReal.ofReal_le_ofReal_iff hL0.le).mp hm
  have hA_mem (n : ℕ) : A n ∈ Icc (0 : ℝ) L := by
    have h0 : 0 ≤ A n := (hB0 n).trans (hBA n)
    exact ⟨h0, by linarith [heq n, hB0 n, hx_len_le n]⟩
  have hB_mem (n : ℕ) : B n ∈ Icc (0 : ℝ) L :=
    ⟨hB0 n, (hBA n).trans (hA_mem n).2⟩
  have hpair_mem (n : ℕ) : (A n, B n) ∈ Icc (0, 0) (L, L) :=
    ⟨Prod.mk_le_mk.mpr ⟨(hA_mem n).1, (hB_mem n).1⟩,
      Prod.mk_le_mk.mpr ⟨(hA_mem n).2, (hB_mem n).2⟩⟩
  obtain ⟨⟨A₀, B₀⟩, _hlim_mem, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq hpair_mem
  have hAlim : Tendsto (fun n => A (φ n)) atTop (𝓝 A₀) := by
    have ht := (continuous_fst.tendsto (A₀, B₀)).comp hφlim
    simpa only [Function.comp_def] using ht
  have hBlim : Tendsto (fun n => B (φ n)) atTop (𝓝 B₀) := by
    have ht := (continuous_snd.tendsto (A₀, B₀)).comp hφlim
    simpa only [Function.comp_def] using ht
  have hLφ := hlength.comp hφ.tendsto_atTop
  have hB0lim : 0 ≤ B₀ := ge_of_tendsto hBlim (Eventually.of_forall fun n => hB0 (φ n))
  have hBAlim : B₀ ≤ A₀ := by
    have ht := hAlim.sub hBlim
    have ht0 : 0 ≤ A₀ - B₀ := ge_of_tendsto ht
      (Eventually.of_forall fun n => sub_nonneg.mpr (hBA (φ n)))
    linarith
  have heq_lim : 3 * A₀ + B₀ = L := by
    have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3)).mul
      hAlim).add hBlim
    simp only [heq] at ht
    exact tendsto_nhds_unique ht hLφ
  have hA_split_lim : A₀ ≤ splitLength / 2 :=
    le_of_tendsto hAlim (Eventually.of_forall fun n => hA_split (φ n))
  have hradius_lim : A₀ + B₀ ≤ L / 2 := by
    have ht := (hLφ.div_const 2).sub (hAlim.add hBlim)
    have ht0 : 0 ≤ L / 2 - (A₀ + B₀) := ge_of_tendsto ht
      (Eventually.of_forall fun n => sub_nonneg.mpr (hradius (φ n)))
    linarith
  refine ⟨A₀, B₀, hB0lim, hBAlim, heq_lim, hA_split_lim, hradius_lim, ?_, ?_⟩
  · obtain ⟨single, ψ, hψ, hsingle⟩ :=
      CompactSpace.tendsto_subseq (fun n => center (φ n))
    let ρ := φ ∘ ψ
    have hAlimρ := hAlim.comp hψ.tendsto_atTop
    have hBlimρ := hBlim.comp hψ.tendsto_atTop
    have hsub : (⋃ n, span (x n)) ⊆ Metric.closedBall single (A₀ + B₀) := by
      intro z hz
      obtain ⟨n₀, hz⟩ := mem_iUnion.mp hz
      apply mem_closedBall_of_tendsto hsingle (hAlimρ.add hBlimρ)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hnρ : n₀ ≤ ρ n := hn.trans ((hψ.id_le n).trans (hφ.id_le (ψ n)))
      exact Metric.mem_closedBall.mp (hcenter_cover (ρ n) (hx_mono hnρ hz))
    have hcover : (univ : Set ↥S) ⊆ Metric.closedBall single (A₀ + B₀) := by
      rw [← hdenseUnion.closure_eq]
      exact closure_minimal hsub Metric.isClosed_closedBall
    refine ⟨single.val, single.property, fun z hz => ?_⟩
    exact hcover (show (⟨z, hz⟩ : ↥S) ∈ univ from mem_univ _)
  · intro t ht0 htB
    have htlim : Tendsto (fun n => min t (B (φ n))) atTop (𝓝 t) := by
      have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).min hBlim
      simpa only [min_eq_left htB] using ht
    have htdata (n : ℕ) := htwo (φ n) (min t (B (φ n)))
      (le_min ht0 (hB0 (φ n))) (min_le_right _ _)
    choose left hleft_mem right hright_mem hLRcover using htdata
    obtain ⟨C, χ, hχ, hC⟩ := CompactSpace.tendsto_subseq left
    obtain ⟨D, θ, hθ, hD⟩ := CompactSpace.tendsto_subseq (fun n => right (χ n))
    have hη : StrictMono (χ ∘ θ) := hχ.comp hθ
    have hC' : Tendsto (fun n => left (χ (θ n))) atTop (𝓝 C) := by
      simpa only [Function.comp_def] using hC.comp hθ.tendsto_atTop
    have hD' : Tendsto (fun n => right (χ (θ n))) atTop (𝓝 D) := by
      simpa only [Function.comp_def] using hD
    have hA' := hAlim.comp hη.tendsto_atTop
    have hB' := hBlim.comp hη.tendsto_atTop
    have ht' := htlim.comp hη.tendsto_atTop
    have hsub : (⋃ n, span (x n)) ⊆
        Metric.closedBall C (A₀ + t) ∪ Metric.closedBall D (B₀ - t) := by
      intro z hz
      obtain ⟨n₀, hz⟩ := mem_iUnion.mp hz
      apply mem_union_closedBall_of_tendsto hC' hD' (hA'.add ht') (hB'.sub ht')
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hnρ : n₀ ≤ φ (χ (θ n)) := hn.trans ((hη.id_le n).trans (hφ.id_le (χ (θ n))))
      exact hLRcover (χ (θ n)) (hx_mono hnρ hz)
    have hcover : (univ : Set ↥S) ⊆
        Metric.closedBall C (A₀ + t) ∪ Metric.closedBall D (B₀ - t) := by
      rw [← hdenseUnion.closure_eq]
      exact closure_minimal hsub (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
    refine ⟨C.val, C.property, D.val, D.property, fun z hz => ?_⟩
    exact hcover (show (⟨z, hz⟩ : ↥S) ∈ univ from mem_univ _)

end CompactTwoBalls
end Burning
