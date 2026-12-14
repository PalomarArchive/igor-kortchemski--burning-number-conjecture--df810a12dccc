module

public import Mathlib

public section

namespace Burning

open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- At a two-piece split, apply the mass estimate to both pieces and use
additivity of their specified lengths. Their atom masses may overlap. -/
theorem mass_bound_of_two_pieces (ν : Measure X) [IsFiniteMeasure ν] (P Q : Set X)
    {r L A B F : ℝ} (hlen : A + B = L)
    (hP : (ν P).toReal * r^2 ≤ A * F) (hQ : (ν Q).toReal * r^2 ≤ B * F) :
    (ν (P ∪ Q)).toReal * r^2 ≤ L * F := by
  have hm := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν P, measure_ne_top ν Q⟩) (measure_union_le P Q)
  rw [ENNReal.toReal_add (measure_ne_top ν P) (measure_ne_top ν Q)] at hm
  calc
    _ ≤ ((ν P).toReal + (ν Q).toReal) * r^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg r)
    _ ≤ (A + B) * F := by rw [add_mul, add_mul]; exact add_le_add hP hQ
    _ = _ := by rw [hlen]

/-- The three pairwise unions cover every point at least twice, with the
inequality valid even for atoms at the common junction. -/
theorem measureReal_three_cover (ν : Measure X) [IsFiniteMeasure ν] {P Q R : Set X}
    (hP : MeasurableSet P) (hR : MeasurableSet R) :
    2 * (ν (P ∪ Q ∪ R)).toReal ≤
      (ν (P ∪ Q)).toReal + (ν (P ∪ R)).toReal + (ν (Q ∪ R)).toReal := by
  have h₁ := congrArg ENNReal.toReal (measure_union_add_inter (μ := ν) (P ∪ Q) (hP.union hR))
  have hunion : (P ∪ Q) ∪ (P ∪ R) = P ∪ Q ∪ R := by
    ext x; simp only [mem_union]; tauto
  rw [hunion] at h₁
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₁
  have hin : P ⊆ (P ∪ Q) ∩ (P ∪ R) := fun _ hx => ⟨Or.inl hx, Or.inl hx⟩
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := ν) hin)
  have h₂ := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν P, measure_ne_top ν (Q ∪ R)⟩)
    (measure_union_le P (Q ∪ R))
  rw [← union_assoc, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₂
  linarith

/-- Apply the mass estimate to the three pairwise unions with weights one
half. The three prescribed union lengths sum to twice the parent length. -/
theorem mass_bound_of_three_piece_cover (ν : Measure X) [IsFiniteMeasure ν] {P Q R : Set X}
    (hP : MeasurableSet P) (hR : MeasurableSet R) {r L A B C F : ℝ} (hlen : A + B + C = 2 * L)
    (hPQ : (ν (P ∪ Q)).toReal * r^2 ≤ A * F)
    (hPR : (ν (P ∪ R)).toReal * r^2 ≤ B * F)
    (hQR : (ν (Q ∪ R)).toReal * r^2 ≤ C * F) :
    (ν (P ∪ Q ∪ R)).toReal * r^2 ≤ L * F := by
  have hm := mul_le_mul_of_nonneg_right (measureReal_three_cover (Q := Q) ν hP hR) (sq_nonneg r)
  calc
    _ = (2 * (ν (P ∪ Q ∪ R)).toReal * r^2) / 2 := by ring
    _ ≤ (((ν (P ∪ Q)).toReal + (ν (P ∪ R)).toReal + (ν (Q ∪ R)).toReal) * r^2) / 2 :=
      div_le_div_of_nonneg_right hm (by norm_num)
    _ ≤ ((A + B + C) * F) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [add_mul, add_mul, add_mul, add_mul]
      exact add_le_add (add_le_add hPQ hPR) hQR
    _ = _ := by rw [hlen]; ring

end Burning
