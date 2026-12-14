module

public import Burning.Roadmap
import Mathlib.Basic.Real.Pointwise

@[expose] public section

namespace Burning

open Set

variable {X : Type*} [MetricSpace X]

/-- Multiply every distance by a positive constant, keeping the original topology. -/
@[instance_reducible]
noncomputable def scaledMetric (a : ℝ) (ha : 0 < a) : MetricSpace X := by
  refine MetricSpace.ofDistTopology (fun x y => a * dist x y) ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [dist_self, mul_zero]
  · intro x y
    rw [dist_comm x y]
  · intro x y z
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) ha.le
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨r, hr, hball⟩ := h x hx
      refine ⟨a * r, mul_pos ha hr, ?_⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_comm y x]
      exact (mul_lt_mul_iff_right₀ ha).mp hy
    · intro h x hx
      obtain ⟨r, hr, hball⟩ := h x hx
      refine ⟨r / a, div_pos hr ha, ?_⟩
      intro y hy
      apply hball y
      rw [dist_comm x y, mul_comm a]
      exact (lt_div_iff₀ ha).mp (Metric.mem_ball.mp hy)
  · intro x y h
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne')

@[simp]
theorem dist_scaled (a : ℝ) (ha : 0 < a) (x y : X) :
    @dist X (scaledMetric a ha).toDist x y = a * dist x y := rfl

theorem isCompact_scaled (a : ℝ) (ha : 0 < a) (S : Set X) :
    @IsCompact X (scaledMetric a ha).toUniformSpace.toTopologicalSpace S ↔ IsCompact S := Iff.rfl

theorem compactSpace_scaled (a : ℝ) (ha : 0 < a) [CompactSpace X] :
    @CompactSpace X (scaledMetric (X := X) a ha).toUniformSpace.toTopologicalSpace :=
  ⟨(isCompact_scaled a ha univ).mpr isCompact_univ⟩

theorem treeMetric_scaled_iff (a : ℝ) (ha : 0 < a) :
    @TreeMetric X (scaledMetric a ha) ↔ TreeMetric X := by
  simp only [TreeMetric, dist_scaled, ← mul_add, ← mul_max_of_nonneg _ _ ha.le,
    mul_div_assoc, mul_right_inj' ha.ne', mul_le_mul_iff_right₀ ha]

theorem span_scaled (a : ℝ) (ha : 0 < a) {n : ℕ} (x : Fin n → X) :
    @span X (scaledMetric a ha) n x = span x := by
  ext z
  simp only [span, mem_iUnion, mem_ofPred_eq, dist_scaled, ← mul_add, mul_right_inj' ha.ne']

theorem infDist_scaled (a : ℝ) (ha : 0 < a) (x : X) (S : Set X) :
    @Metric.infDist X (scaledMetric a ha).toPseudoMetricSpace x S = a * Metric.infDist x S := by
  simp only [Metric.infDist_eq_iInf, dist_scaled, Real.mul_iInf_of_nonneg ha.le]

theorem spanLength_scaled (a : ℝ) (ha : 0 < a) {n : ℕ} (x : Fin (n + 1) → X) :
    @spanLength X (scaledMetric a ha) n x = a * spanLength x := by
  simp only [spanLength, span_scaled, infDist_scaled, Finset.mul_sum]

theorem lengthLE_scaled_iff (a : ℝ) (ha : 0 < a) (S : Set X) (L : ℝ) :
    @LengthLE X (scaledMetric a ha) S (a * L) ↔ LengthLE S L := by
  simp only [LengthLE, spanLength_scaled, mul_le_mul_iff_right₀ ha]

/-- A cover of `S` by closed balls with the prescribed radii. -/
def CoversWith {I : Type*} (S : Set X) (r : I → ℝ) : Prop :=
  ∃ c : I → X, (∀ j, c j ∈ S) ∧ ∀ x ∈ S, ∃ j, dist (c j) x ≤ r j

theorem coversWith_scaled_iff (a : ℝ) (ha : 0 < a) {I : Type*} (S : Set X) (r : I → ℝ) :
    @CoversWith X (scaledMetric a ha) I S (fun j => a * r j) ↔ CoversWith S r := by
  simp only [CoversWith, dist_scaled, mul_le_mul_iff_right₀ ha]

/-- Rescaling a burning cover multiplies each authorized radius by the same factor. -/
theorem covers_iff_scaled (a : ℝ) (ha : 0 < a) (S : Set X) (k : ℕ) :
    Covers S k ↔
      @CoversWith X (scaledMetric a ha) (Fin k) S (fun j => a * ((j.val : ℝ) + 1 / 2)) :=
  (coversWith_scaled_iff a ha S _).symm

end Burning
