/-
The finite-span geometry of a deep set in Appendix B.3.  A depth-first
tour from one diameter endpoint to the other accounts for the attachment,
a deep point, and the return to the initial endpoint.
-/
module

public import Burning.Geometry.Tour

@[expose] public section

namespace Burning

open Set Metric BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- If every point of `Y` has depth at least `D` from `o`, then a tour
between two points `x, y ∈ Y` pays for the diameter, two depths, and the
nearer return from any `q ∈ Y` to an endpoint. -/
theorem deepSet_tour_bound {n : ℕ} (tree : TreeMetric X) (sample : Fin (n + 1) → X)
    {Y : Set X} {o x y q : X} {D : ℝ}
    (ho : o ∈ span sample) (hYsub : Y ⊆ span sample)
    (hx : x ∈ Y) (hy : y ∈ Y) (hq : q ∈ Y)
    (hdeep : ∀ z ∈ Y, D ≤ dist o z) :
    dist x y + 2 * D + min (dist q x) (dist q y) ≤ 2 * spanLength sample := by
  obtain ⟨w, hxy, htail⟩ := span_timedTreeTour_via tree sample (hYsub hx) (hYsub hy)
  obtain ⟨s, hs, hso⟩ : o ∈ w.walk '' Icc (dist x y) (2 * spanLength sample) := by
    rw [htail]
    exact ho
  obtain ⟨t, ht, htq⟩ : q ∈ w.walk '' Icc (dist x y) (2 * spanLength sample) := by
    rw [htail]
    exact hYsub hq
  have hytime : w.walk (dist x y) = y := hxy.2.1
  rcases le_total s t with hst | hts
  · have hyo := w.dist_le_elapsed hs.1
    have hoq := w.dist_le_elapsed hst
    have hqx := w.dist_le_elapsed ht.2
    rw [hytime, hso, dist_comm y o] at hyo
    rw [hso, htq] at hoq
    rw [htq, w.finish] at hqx
    have hdy := hdeep y hy
    have hdq := hdeep q hq
    have hmin := min_le_left (dist q x) (dist q y)
    linarith
  · have hyq := w.dist_le_elapsed ht.1
    have hqo := w.dist_le_elapsed hts
    have hox := w.dist_le_elapsed hs.2
    rw [hytime, htq, dist_comm y q] at hyq
    rw [htq, hso, dist_comm q o] at hqo
    rw [hso, w.finish] at hox
    have hdx := hdeep x hx
    have hdq := hdeep q hq
    have hmin := min_le_right (dist q x) (dist q y)
    linarith

/-- The depth and the radius `J = dist x y / 2` fit in the length of any
finite component containing the deep set and its attachment. -/
theorem deepSet_depth_add_radius_le_spanLength {n : ℕ} (tree : TreeMetric X)
    (sample : Fin (n + 1) → X) {Y : Set X} {o x y : X} {D J : ℝ}
    (ho : o ∈ span sample) (hYsub : Y ⊆ span sample)
    (hx : x ∈ Y) (hy : y ∈ Y) (hJ : dist x y = 2 * J)
    (hdeep : ∀ z ∈ Y, D ≤ dist o z) :
    D + J ≤ spanLength sample := by
  have h := deepSet_tour_bound tree sample ho hYsub hx hy hx hdeep
  simp only [dist_self, min_eq_left dist_nonneg, add_zero] at h
  linarith

/-- In the normalization of Appendix B.3, the component length satisfies
`1 + J - τ ≤ a`. -/
theorem deepSet_one_add_radius_sub_le_spanLength {n : ℕ} (tree : TreeMetric X)
    (sample : Fin (n + 1) → X) {Y : Set X} {o x y : X} {J τ : ℝ}
    (ho : o ∈ span sample) (hYsub : Y ⊆ span sample)
    (hx : x ∈ Y) (hy : y ∈ Y) (hJ : dist x y = 2 * J)
    (hdeep : ∀ z ∈ Y, 1 - τ ≤ dist o z) :
    1 + J - τ ≤ spanLength sample := by
  have h := deepSet_depth_add_radius_le_spanLength tree sample ho hYsub hx hy hJ hdeep
  linarith

/-- Under the component-length slack `a - D - J ≤ 4τ`, every deep point
lies in one of the two closed balls of radius `8τ` about the endpoints. -/
theorem deepSet_subset_two_closedBalls {n : ℕ} (tree : TreeMetric X)
    (sample : Fin (n + 1) → X) {Y : Set X} {o x y : X} {D J τ : ℝ}
    (ho : o ∈ span sample) (hYsub : Y ⊆ span sample)
    (hx : x ∈ Y) (hy : y ∈ Y) (hJ : dist x y = 2 * J)
    (hdeep : ∀ z ∈ Y, D ≤ dist o z)
    (hslack : spanLength sample - D - J ≤ 4 * τ) :
    Y ⊆ closedBall x (8 * τ) ∪ closedBall y (8 * τ) := by
  intro q hq
  have h := deepSet_tour_bound tree sample ho hYsub hx hy hq hdeep
  have hmin : min (dist q x) (dist q y) ≤ 8 * τ := by
    rw [hJ] at h
    linarith
  exact min_le_iff.mp hmin

end Burning
