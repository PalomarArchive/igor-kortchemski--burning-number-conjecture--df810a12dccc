module

public import Burning.FiniteGeometry
import Mathlib.Tactic.FinCases

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment mem_segment_iff segment_comm)
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

theorem segment_self_eq_singleton (a : X) : segment a a = {a} := by
  ext z
  simp only [mem_segment_iff, mem_singleton_iff, dist_self]
  constructor
  · intro h
    exact dist_eq_zero.mp (by linarith [dist_comm a z])
  · rintro rfl
    simp

private theorem span_two_eq_segment (a b : X) : span ![a, b] = segment a b := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨i, j, hz⟩ := mem_iUnion₂.mp hz
    change z ∈ segment (![a, b] i) (![a, b] j) at hz
    fin_cases i <;> fin_cases j
    · have he : z = a := by
        simpa [segment_self_eq_singleton] using hz
      exact he.symm ▸ RealTree.left_mem_segment a b
    · simpa using hz
    · simpa [segment_comm b a] using hz
    · have he : z = b := by
        simpa [segment_self_eq_singleton] using hz
      exact he.symm ▸ RealTree.right_mem_segment a b
  · intro z hz
    exact mem_iUnion₂.mpr ⟨0, 1, hz⟩

variable [CompactSpace X]

theorem compact_metricSegment (h : TreeMetric X) (a b : X) : IsCompact (segment a b) := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h a b).1
  rw [RealTree.segment_eq_image h.1 hγ]
  exact isCompact_Icc.image_of_continuousOn hγ.continuousOn

theorem segment_subset_of_endpoints_in_segment (h : TreeMetric X) {a b p q : X}
    (hp : p ∈ segment a b) (hq : q ∈ segment a b) : segment p q ⊆ segment a b := by
  rw [← span_two_eq_segment a b] at hp hq ⊢
  exact RealTree.segment_subset_span h.1 (fun s t => ((treeMetric_iff X).mp h s t).1)
    ![a, b] hp hq

variable [MeasurableSpace X] [BorelSpace X]

theorem skeletal_length_singleton (h : TreeMetric X) (x : X) : RealTree.lengthMeasure X {x} = 0 := by
  rw [← segment_self_eq_singleton, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff X).mp h x x).1,
    dist_self, ENNReal.ofReal_zero]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- If a total mass equals an atomless comparison measure and each side of a one-point split
has mass at most its comparison measure, both sides attain equality and the split point is null. -/
theorem tight_measure_of_split (μ σ : Measure X) {S P Q : Set X} {x : X}
    (hμ : μ S ≠ ∞) (htight : σ S = μ S) (hx : μ {x} = 0)
    (hunion : P ∪ Q = S) (hinter : P ∩ Q = {x}) (hQmeas : MeasurableSet Q)
    (hP : σ P ≤ μ P) (hQ : σ Q ≤ μ Q) : σ P = μ P ∧ σ Q = μ Q ∧ σ {x} = 0 := by
  have hμadd := measure_union_add_inter (μ := μ) P hQmeas
  have hσadd := measure_union_add_inter (μ := σ) P hQmeas
  rw [hunion, hinter, hx, add_zero] at hμadd
  rw [hunion, hinter, htight] at hσadd
  have hle : μ S + σ {x} ≤ μ S + 0 := by
    rw [hσadd, add_zero, hμadd]
    exact add_le_add hP hQ
  have hxσ : σ {x} = 0 := nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hμ).mp hle)
  rw [hxσ, add_zero, hμadd] at hσadd
  have hPfinite : μ P ≠ ∞ :=
    ((measure_mono (hunion ▸ subset_union_left : P ⊆ S)).trans_lt hμ.lt_top).ne
  have hQfinite : σ Q ≠ ∞ :=
    (hQ.trans_lt ((measure_mono (hunion ▸ subset_union_right : Q ⊆ S)).trans_lt hμ.lt_top)).ne
  have hPeq : σ P = μ P := by
    apply le_antisymm hP
    by_contra! hlt
    exact (ENNReal.add_lt_add_of_lt_of_le hQfinite hlt hQ).ne hσadd.symm
  rw [hPeq] at hσadd
  exact ⟨hPeq, (ENNReal.add_right_inj hPfinite).mp hσadd.symm, hxσ⟩

/-- A convex subtree whose length equals the distance of two of its points is
exactly their metric segment. -/
theorem eq_segment_of_length_eq_dist (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (hℓ : RealTree.lengthMeasure X S = ENNReal.ofReal (dist a b)) : S = segment a b := by
  let μ := RealTree.lengthMeasure X
  have htree := (treeMetric_iff X).mp h
  have hsegS : segment a b ⊆ S := hconv a ha b hb
  have hsegμ : μ (segment a b) = ENNReal.ofReal (dist a b) :=
    RealTree.lengthMeasure_segment h.1 (htree a b).1
  apply Subset.antisymm ?_ hsegS
  intro z hz
  obtain ⟨p, ⟨hp, hgate⟩, _⟩ := exists_unique_gate h (compact_metricSegment h a b)
    ⟨a, RealTree.left_mem_segment a b⟩
    (fun p hp q hq => segment_subset_of_endpoints_in_segment h hp hq) z
  have hpt : segment p z ⊆ S := hconv p (hsegS hp) z hz
  have hmeet : segment a b ∩ segment p z = {p} := by
    ext w
    constructor
    · rintro ⟨hw, hwp⟩
      change w = p
      have hh := hgate w hw
      have hh' := mem_segment_iff.mp hwp
      exact (dist_eq_zero.mp (by linarith [dist_comm z w, dist_comm z p])).symm
    · intro hw
      have he : w = p := hw
      subst w
      exact ⟨hp, RealTree.left_mem_segment p z⟩
  have hμsum := measure_union_add_inter (μ := μ) (segment a b)
    (RealTree.measurableSet_segment p z)
  rw [hmeet, skeletal_length_singleton h, add_zero, hsegμ,
    RealTree.lengthMeasure_segment h.1 (htree p z).1] at hμsum
  have hμle := (measure_mono (μ := μ) (union_subset hsegS hpt))
  rw [hμsum, hℓ] at hμle
  have hz0 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (by simpa only [add_zero] using hμle : ENNReal.ofReal (dist a b) +
      ENNReal.ofReal (dist p z) ≤ ENNReal.ofReal (dist a b) + 0)
  have he : p = z := dist_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp
    (nonpos_iff_eq_zero.mp hz0)) dist_nonneg)
  exact he ▸ hp

/-- A compact subtree of tight length two is a segment when every ball of radius
`0 < r < 1` has mass at most `1+r`. -/
theorem tight_length_two_is_segment (h : TreeMetric X) (σ : Measure X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hℓ : RealTree.lengthMeasure X S = ENNReal.ofReal 2)
    (hσ : σ S = ENNReal.ofReal 2)
    (hprice : ∀ c : X, ∀ r : ℝ, 0 < r → r < 1 → σ (closedBall c r) ≤ ENNReal.ofReal (1 + r)) :
    ∃ a b : X, S = segment a b ∧ dist a b = 2 := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  have hdiam : 2 ≤ dist a b := by
    apply le_of_not_gt
    intro hlt
    let r := (dist a b / 2 + 1) / 2
    have hr : 0 < r := by dsimp [r]; linarith [dist_nonneg (x := a) (y := b)]
    have hr' : r < 1 := by dsimp [r]; linarith
    have hpair (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : dist x y ≤ 2 * r := by
      exact (hmax (show (x,y) ∈ S ×ˢ S from ⟨hx, hy⟩)).trans (by dsimp [r]; linarith)
    obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h hne hpair
    have hc' : S ⊆ closedBall c r := by simpa only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hc
    have hrσ := (measure_mono hc').trans (hprice c r hr hr')
    rw [hσ] at hrσ
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ 1 + r)).mp hrσ]
  let μ := RealTree.lengthMeasure X
  have htree := (treeMetric_iff X).mp h
  have hsegS : segment a b ⊆ S := hconv a ha b hb
  have hsegμ : μ (segment a b) = ENNReal.ofReal (dist a b) :=
    RealTree.lengthMeasure_segment h.1 (htree a b).1
  have hdist : dist a b = 2 := by
    have hle := (measure_mono (μ := μ) hsegS)
    rw [hsegμ, hℓ] at hle
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp hle) hdiam
  exact ⟨a, b, eq_segment_of_length_eq_dist h hconv ha hb (by rwa [hdist]), hdist⟩

end Burning
