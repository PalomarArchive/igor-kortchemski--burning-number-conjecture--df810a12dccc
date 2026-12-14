module

public import Mathlib.Tactic

public section

namespace Burning.TwoBallGrafts

open Finset
open scoped BigOperators

/-- The finite numerical data carried by the grafts on a diameter of length `D`.
The height bounds say that a graft at `x` has height at most `min x (D - x)`. -/
structure GraftFamily (ι : Type*) [Fintype ι] where
  diameter : ℝ
  offDiameter : ℝ
  position : ι → ℝ
  height : ι → ℝ
  diameter_nonneg : 0 ≤ diameter
  height_nonneg : ∀ i, 0 ≤ height i
  height_le_position : ∀ i, height i ≤ position i
  height_le_diameter_sub : ∀ i, height i ≤ diameter - position i
  sum_height_le : ∑ i, height i ≤ offDiameter

namespace GraftFamily

variable {ι : Type*} [Fintype ι]

/-- The obstruction correction contributed by a single graft. -/
noncomputable def obstruction (F : GraftFamily ι) (i : ι) : ℝ :=
  2 * F.height i - F.offDiameter - 2 * |F.position i - F.diameter / 2|

/-- The maximum obstruction correction, with value zero if every correction is negative.
In particular, this also handles an empty finite family of grafts. -/
noncomputable def correction (F : GraftFamily ι) : ℝ := by
  classical
  exact (insert 0 (univ.image F.obstruction)).max' (insert_nonempty _ _)

/-- The residual off-diameter length after subtracting the obstruction correction. -/
noncomputable def residual (F : GraftFamily ι) : ℝ := F.offDiameter - F.correction

/-- The larger radius in Lemma 3.3. -/
noncomputable def radiusA (F : GraftFamily ι) : ℝ :=
  (F.diameter + F.offDiameter + F.correction) / 4

/-- The smaller radius in Lemma 3.3. -/
noncomputable def radiusB (F : GraftFamily ι) : ℝ :=
  (F.diameter + F.offDiameter - 3 * F.correction) / 4

/-- A left interval of width `w` and a right interval of width `w'` cover every graft.
The two inequalities are exactly the numerical forms of the two metric-ball inclusions. -/
@[expose] def Covers (F : GraftFamily ι) (w w' : ℝ) : Prop :=
  ∀ i, F.position i + F.height i ≤ w ∨
    F.diameter - F.position i + F.height i ≤ w'

theorem offDiameter_nonneg (F : GraftFamily ι) : 0 ≤ F.offDiameter :=
  (Finset.sum_nonneg fun i _ => F.height_nonneg i).trans F.sum_height_le

theorem height_le_offDiameter (F : GraftFamily ι) (i : ι) : F.height i ≤ F.offDiameter :=
  (Finset.single_le_sum (fun j _ => F.height_nonneg j) (mem_univ i)).trans F.sum_height_le

theorem two_height_le_diameter (F : GraftFamily ι) (i : ι) : 2 * F.height i ≤ F.diameter := by
  have hi := F.height_le_position i
  have hi' := F.height_le_diameter_sub i
  linarith

theorem zero_le_correction (F : GraftFamily ι) : 0 ≤ F.correction := by
  classical
  unfold correction
  exact Finset.le_max' _ _ (mem_insert_self _ _)

theorem obstruction_le_correction (F : GraftFamily ι) (i : ι) :
    F.obstruction i ≤ F.correction := by
  classical
  unfold correction
  apply Finset.le_max'
  simp

theorem correction_eq_zero_or_exists (F : GraftFamily ι) :
    F.correction = 0 ∨ ∃ i, F.obstruction i = F.correction := by
  classical
  have hmem : F.correction ∈ insert 0 (univ.image F.obstruction) := by
    exact Finset.max'_mem _ _
  simp only [mem_insert, mem_image, mem_univ, true_and] at hmem
  rcases hmem with hzero | ⟨i, hi⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨i, hi⟩

/-- Any nonnegative common upper bound for the individual obstructions bounds their maximum. -/
theorem correction_le_of_obstruction_le (F : GraftFamily ι) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ i, F.obstruction i ≤ K) : F.correction ≤ K := by
  classical
  unfold correction
  apply Finset.max'_le
  intro y hy
  simp only [mem_insert, mem_image, mem_univ, true_and] at hy
  rcases hy with rfl | ⟨i, rfl⟩
  · exact hK
  · exact h i

theorem correction_le_offDiameter (F : GraftFamily ι) : F.correction ≤ F.offDiameter := by
  apply F.correction_le_of_obstruction_le F.offDiameter_nonneg
  intro i
  have hi := F.height_le_offDiameter i
  have ha := abs_nonneg (F.position i - F.diameter / 2)
  unfold obstruction
  linarith

theorem three_correction_le_length (F : GraftFamily ι) :
    3 * F.correction ≤ F.diameter + F.offDiameter := by
  have hc : F.correction ≤ (F.diameter + F.offDiameter) / 3 := by
    apply F.correction_le_of_obstruction_le
    · have hD := F.diameter_nonneg
      have hE := F.offDiameter_nonneg
      linarith
    · intro i
      have hD := F.two_height_le_diameter i
      have hE := F.height_le_offDiameter i
      have ha := abs_nonneg (F.position i - F.diameter / 2)
      unfold obstruction
      linarith
  linarith

theorem residual_nonneg (F : GraftFamily ι) : 0 ≤ F.residual :=
  sub_nonneg.mpr F.correction_le_offDiameter

/-- The supplied split inequality gives the correction bound used to estimate `A`.
The hypothesis is the per-graft lower bound on the length of a part of the split. -/
theorem correction_le_two_mul_sub_length (F : GraftFamily ι) {split : ℝ}
    (hlength : F.diameter + F.offDiameter ≤ 2 * split)
    (hsplit : ∀ i, F.height i + min (F.position i) (F.diameter - F.position i) ≤ split) :
    F.correction ≤ 2 * split - (F.diameter + F.offDiameter) := by
  apply F.correction_le_of_obstruction_le
  · linarith
  · intro i
    have hi := hsplit i
    have habs : F.diameter - 2 * min (F.position i) (F.diameter - F.position i) =
        2 * |F.position i - F.diameter / 2| := by
      have hx0 : 0 ≤ F.position i := (F.height_nonneg i).trans (F.height_le_position i)
      have hxD : F.position i ≤ F.diameter := by
        have h := F.height_nonneg i
        have h' := F.height_le_diameter_sub i
        linarith
      rcases le_total (F.position i) (F.diameter / 2) with hx | hx
      · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
    unfold obstruction
    linarith

/-- The five numerical conditions on the radii in Lemma 3.3. -/
theorem radius_conditions (F : GraftFamily ι) {split : ℝ}
    (hlength : F.diameter + F.offDiameter ≤ 2 * split)
    (hsplit : ∀ i, F.height i + min (F.position i) (F.diameter - F.position i) ≤ split) :
    0 ≤ F.radiusB ∧ F.radiusB ≤ F.radiusA ∧
      3 * F.radiusA + F.radiusB = F.diameter + F.offDiameter ∧
      F.radiusA ≤ split / 2 ∧
      F.radiusA + F.radiusB ≤ (F.diameter + F.offDiameter) / 2 := by
  have hc0 := F.zero_le_correction
  have hc3 := F.three_correction_le_length
  have hcs := F.correction_le_two_mul_sub_length hlength hsplit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold radiusB
    linarith
  · unfold radiusA radiusB
    linarith
  · unfold radiusA radiusB
    ring
  · unfold radiusA
    linarith
  · unfold radiusA radiusB
    linarith

/-- Two distinct graft heights are bounded by the total height sum. -/
private theorem two_height_le_offDiameter_of_ne (F : GraftFamily ι) {i j : ι}
    (hij : i ≠ j) : F.height i + F.height j ≤ F.offDiameter := by
  classical
  calc
    F.height i + F.height j = ∑ k ∈ {i, j}, F.height k := (Finset.sum_pair hij).symm
    _ ≤ ∑ k, F.height k := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => F.height_nonneg k)
    _ ≤ F.offDiameter := F.sum_height_le

/-- At most one graft is taller than half the residual off-diameter length. -/
private theorem eq_of_residual_lt_two_height (F : GraftFamily ι) {i j : ι}
    (hi : F.residual / 2 < F.height i) (hj : F.residual / 2 < F.height j) : i = j := by
  classical
  rcases F.correction_eq_zero_or_exists with hc | ⟨k, hk⟩
  · by_contra hij
    have hsum := F.two_height_le_offDiameter_of_ne hij
    unfold residual at hi hj
    rw [hc] at hi hj
    linarith
  · have hik : i = k := by
      by_contra hik
      have hsum := F.two_height_le_offDiameter_of_ne hik
      have ha := abs_nonneg (F.position k - F.diameter / 2)
      unfold residual at hi
      unfold obstruction at hk
      linarith
    have hjk : j = k := by
      by_contra hjk
      have hsum := F.two_height_le_offDiameter_of_ne hjk
      have ha := abs_nonneg (F.position k - F.diameter / 2)
      unfold residual at hj
      unfold obstruction at hk
      linarith
    exact hik.trans hjk.symm

/-- For every admissible shift, at least one of the two orientations of the two widths
covers every graft.  This is the complete finite placement inequality in Lemma 3.3. -/
theorem two_oriented_placements (F : GraftFamily ι) {t : ℝ}
    (ht0 : 0 ≤ t) (_htB : t ≤ F.radiusB) :
    F.Covers (2 * (F.radiusA + t)) (2 * (F.radiusB - t)) ∨
      F.Covers (2 * (F.radiusB - t)) (2 * (F.radiusA + t)) := by
  classical
  let w := 2 * (F.radiusA + t)
  let w' := 2 * (F.radiusB - t)
  have hsum : w + w' = F.diameter + F.residual := by
    dsimp only [w, w', radiusA, radiusB, residual]
    ring
  have hsum' : w + w' = F.diameter + F.offDiameter - F.correction := by
    rw [hsum]
    unfold residual
    ring
  have hdelta : F.correction ≤ (w - w') / 2 := by
    dsimp only [w, w', radiusA, radiusB]
    linarith
  by_cases hstandard : F.Covers w w'
  · exact Or.inl hstandard
  · right
    change F.Covers w' w
    by_contra hswapped
    simp only [Covers, not_forall, not_or, not_le] at hstandard hswapped
    obtain ⟨i, hwi, hwi'⟩ := hstandard
    obtain ⟨j, hwj', hwj⟩ := hswapped
    have hi : F.residual / 2 < F.height i := by linarith
    have hj : F.residual / 2 < F.height j := by linarith
    have hij : i = j := F.eq_of_residual_lt_two_height hi hj
    subst j
    have ho := F.obstruction_le_correction i
    unfold obstruction at ho
    rcases le_total (F.position i) (F.diameter / 2) with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at ho
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at ho
      linarith

/-- The central radius covers the diameter: `D ≤ 2(A + B)`. -/
theorem diameter_le_two_mul_radius_add (F : GraftFamily ι) :
    F.diameter ≤ 2 * (F.radiusA + F.radiusB) := by
  have hc := F.correction_le_offDiameter
  unfold radiusA radiusB
  linarith

end GraftFamily

variable {ι : Type*} [Fintype ι]

/-- An abstract diameter-with-projection representation of finite grafts.
A point of graft `i` is within its height of the attachment.  Distances from the
attachment to the two candidate centers are determined by its diameter coordinate. -/
structure DiameterProjection (F : GraftFamily ι) (τ : Type*) [PseudoMetricSpace τ] where
  graft : ι → Set τ
  attachment : ι → τ
  leftCenter : ℝ → τ
  rightCenter : ℝ → τ
  dist_graft : ∀ {i y}, y ∈ graft i → dist y (attachment i) ≤ F.height i
  dist_left : ∀ i w, dist (attachment i) (leftCenter w) = |F.position i - w / 2|
  dist_right : ∀ i w,
    dist (attachment i) (rightCenter w) = |F.position i - (F.diameter - w / 2)|

namespace DiameterProjection

private theorem dist_leftCenter_le {τ : Type*} [PseudoMetricSpace τ]
    {a c y : τ} {x d w : ℝ} (hy : dist y a ≤ d)
    (ha : dist a c = |x - w / 2|) (hd : d ≤ x) (h : x + d ≤ w) :
    dist y c ≤ w / 2 := by
  have habs : |x - w / 2| ≤ w / 2 - d := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    dist y c ≤ dist y a + dist a c := dist_triangle _ _ _
    _ ≤ w / 2 := by rw [ha]; linarith

private theorem dist_rightCenter_le {τ : Type*} [PseudoMetricSpace τ]
    {a c y : τ} {D x d w : ℝ} (hy : dist y a ≤ d)
    (ha : dist a c = |x - (D - w / 2)|) (hd : d ≤ D - x) (h : D - x + d ≤ w) :
    dist y c ≤ w / 2 := by
  have habs : |x - (D - w / 2)| ≤ w / 2 - d := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    dist y c ≤ dist y a + dist a c := dist_triangle _ _ _
    _ ≤ w / 2 := by rw [ha]; linarith

/-- Numerical graft coverage implies coverage by the corresponding closed metric balls. -/
theorem covers_closedBalls {τ : Type*} [PseudoMetricSpace τ]
    (F : GraftFamily ι) (R : DiameterProjection F τ) {w w' : ℝ} (h : F.Covers w w') :
    ∀ i, R.graft i ⊆ Metric.closedBall (R.leftCenter w) (w / 2) ∨
      R.graft i ⊆ Metric.closedBall (R.rightCenter w') (w' / 2) := by
  intro i
  rcases h i with hi | hi
  · left
    intro y hy
    rw [Metric.mem_closedBall]
    exact dist_leftCenter_le (R.dist_graft hy) (R.dist_left i w)
      (F.height_le_position i) hi
  · right
    intro y hy
    rw [Metric.mem_closedBall]
    exact dist_rightCenter_le (R.dist_graft hy) (R.dist_right i w')
      (F.height_le_diameter_sub i) hi

/-- The oriented finite placement inequality lifted to closed balls in any diameter projection. -/
theorem two_oriented_closedBall_placements {τ : Type*} [PseudoMetricSpace τ]
    (F : GraftFamily ι) (R : DiameterProjection F τ) {t : ℝ} (ht0 : 0 ≤ t) (_htB : t ≤ F.radiusB) :
    (∀ i, R.graft i ⊆ Metric.closedBall (R.leftCenter (2 * (F.radiusA + t)))
        ((2 * (F.radiusA + t)) / 2) ∨
      R.graft i ⊆ Metric.closedBall (R.rightCenter (2 * (F.radiusB - t)))
        ((2 * (F.radiusB - t)) / 2)) ∨
    (∀ i, R.graft i ⊆ Metric.closedBall (R.leftCenter (2 * (F.radiusB - t)))
        ((2 * (F.radiusB - t)) / 2) ∨
      R.graft i ⊆ Metric.closedBall (R.rightCenter (2 * (F.radiusA + t)))
        ((2 * (F.radiusA + t)) / 2)) := by
  rcases F.two_oriented_placements ht0 _htB with h | h
  · exact Or.inl (covers_closedBalls F R h)
  · exact Or.inr (covers_closedBalls F R h)

end DiameterProjection

end Burning.TwoBallGrafts
