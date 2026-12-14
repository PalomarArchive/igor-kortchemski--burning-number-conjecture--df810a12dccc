module

public import Burning.TreeBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Burning.PendantExtension

open Set BGW.ContinuumTrees
open scoped Classical

universe u v

variable {X : Type u} {ι : Type v} [MetricSpace X]
variable (base : ι → X) (ell : ι → ℝ)

/-- A strictly positive height in the pendant interval indexed by `i`. -/
abbrev Height (ell : ι → ℝ) (i : ι) := {s : ℝ // 0 < s ∧ s ≤ ell i}

/-- The old tree together with disjoint open-at-attachment pendant intervals. -/
def Carrier (_base : ι → X) (ell : ι → ℝ) := X ⊕ Σ i, Height ell i

/-- Inclusion of the original tree. -/
def old (x : X) : Carrier base ell := Sum.inl x

/-- A point at positive height on a pendant interval. -/
def newPoint (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) : Carrier base ell :=
  Sum.inr ⟨i, s, hs, hsell⟩

/-- The new tip, for a pendant of positive length. -/
def tip (i : ι) (hi : 0 < ell i) : Carrier base ell := newPoint base ell i (ell i) hi le_rfl

/-- Attachment-inclusive pendant interval. -/
def arm (i : ι) : Set (Carrier base ell) :=
  {old base ell (base i)} ∪ {z | ∃ s hs hsell, z = newPoint base ell i s hs hsell}

/-- Distance before installing the metric-space structure. -/
noncomputable def rawDist : Carrier base ell → Carrier base ell → ℝ
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inl x, Sum.inr ⟨i, s⟩ => dist x (base i) + s.1
  | Sum.inr ⟨i, s⟩, Sum.inl x => dist (base i) x + s.1
  | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, t⟩ =>
      if i = j then |s.1 - t.1| else dist (base i) (base j) + s.1 + t.1

theorem rawDist_self (z : Carrier base ell) : rawDist base ell z z = 0 := by
  rcases z with x | ⟨i, s⟩
  · exact dist_self x
  · simp [rawDist]

theorem rawDist_comm (z w : Carrier base ell) :
    rawDist base ell z w = rawDist base ell w z := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩
  · exact dist_comm x y
  · rw [rawDist, rawDist, dist_comm]
  · rw [rawDist, rawDist, dist_comm]
  · by_cases h : i = j
    · subst j
      simp [rawDist, abs_sub_comm]
    · have h' : j ≠ i := Ne.symm h
      simp [rawDist, h, h', dist_comm, add_comm, add_left_comm]

theorem rawDist_eq_zero {z w : Carrier base ell}
    (h : rawDist base ell z w = 0) : z = w := by
  rcases z with x | ⟨i, s⟩ <;> rcases w with y | ⟨j, t⟩
  · exact congrArg Sum.inl (dist_eq_zero.mp h)
  · have ht : (0 : ℝ) < t.1 := t.2.1
    simp [rawDist] at h
    linarith [dist_nonneg (x := x) (y := base j)]
  · have hs : (0 : ℝ) < s.1 := s.2.1
    simp [rawDist] at h
    linarith [dist_nonneg (x := base i) (y := y)]
  · by_cases hij : i = j
    · subst j
      simp [rawDist] at h
      have hst : s.1 = t.1 := sub_eq_zero.mp h
      have hst' : s = t := Subtype.ext hst
      rw [hst']
    · simp only [rawDist, hij, ↓reduceIte] at h
      have hs : (0 : ℝ) < s.1 := s.2.1
      have ht : (0 : ℝ) < t.1 := t.2.1
      linarith [dist_nonneg (x := base i) (y := base j)]

@[simp] theorem dist_old_old (x y : X) :
    rawDist base ell (old base ell x) (old base ell y) = dist x y := rfl

@[simp] theorem dist_old_newPoint (x : X) (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) :
    rawDist base ell (old base ell x) (newPoint base ell i s hs hsell) = dist x (base i) + s := rfl

@[simp] theorem dist_newPoint_old (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) (x : X) :
    rawDist base ell (newPoint base ell i s hs hsell) (old base ell x) = dist (base i) x + s := rfl

@[simp] theorem dist_newPoint_same (i : ι) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hsell : s ≤ ell i) (htell : t ≤ ell i) :
    rawDist base ell (newPoint base ell i s hs hsell) (newPoint base ell i t ht htell) = |s - t| := by
  simp [rawDist, newPoint]

@[simp] theorem dist_newPoint_ne {i j : ι} (hij : i ≠ j) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hsell : s ≤ ell i) (htell : t ≤ ell j) :
    rawDist base ell (newPoint base ell i s hs hsell) (newPoint base ell j t ht htell) =
      dist (base i) (base j) + s + t := by
  simp [rawDist, newPoint, hij]

theorem rawDist_triangle (z y w : Carrier base ell) :
    rawDist base ell z w ≤ rawDist base ell z y + rawDist base ell y w := by
  rcases z with x | ⟨i, s⟩ <;> rcases y with y | ⟨j, t⟩ <;>
    rcases w with z | ⟨k, u⟩
  · exact dist_triangle x y z
  · simp [rawDist]
    linarith [dist_triangle x y (base k)]
  · simp [rawDist]
    have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
    linarith [dist_triangle x (base j) z]
  · by_cases hjk : j = k
    · subst k
      simp [rawDist]
      have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
      have hu : (0 : ℝ) ≤ u.1 := u.2.1.le
      have h := dist_triangle u.1 t.1 0
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg ht, abs_of_nonneg hu] at h
      rw [abs_sub_comm u.1 t.1] at h
      linarith
    · simp [rawDist]
      simp only [hjk, ↓reduceIte]
      have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
      have hu : (0 : ℝ) ≤ u.1 := u.2.1.le
      linarith [dist_triangle x (base j) (base k), dist_nonneg (x := base j) (y := base k)]
  · simp [rawDist]
    have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
    linarith [dist_triangle (base i) y z]
  · by_cases hik : i = k
    · subst k
      simp [rawDist]
      have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
      have hu : (0 : ℝ) ≤ u.1 := u.2.1.le
      have h := abs_sub s.1 u.1
      rw [abs_of_nonneg hs, abs_of_nonneg hu] at h
      linarith [dist_nonneg (x := base i) (y := y), dist_nonneg (x := y) (y := base i)]
    · simp [rawDist]
      simp only [hik, ↓reduceIte]
      linarith [dist_triangle (base i) y (base k)]
  · by_cases hij : i = j
    · subst j
      simp [rawDist]
      have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
      have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
      have h := dist_triangle s.1 t.1 0
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg hs, abs_of_nonneg ht] at h
      linarith
    · simp [rawDist]
      simp only [hij, ↓reduceIte]
      have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
      have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
      linarith [dist_triangle (base i) (base j) z]
  · by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        simp [rawDist]
        simpa only [Real.dist_eq] using dist_triangle s.1 t.1 u.1
      · simp [rawDist]
        simp only [hik, ↓reduceIte]
        have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
        have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
        have h := dist_triangle s.1 t.1 0
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg hs, abs_of_nonneg ht] at h
        linarith [dist_nonneg (x := base i) (y := base k)]
    · by_cases hjk : j = k
      · subst k
        simp [rawDist]
        simp only [hij, ↓reduceIte]
        have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
        have hu : (0 : ℝ) ≤ u.1 := u.2.1.le
        have h := dist_triangle u.1 t.1 0
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg ht, abs_of_nonneg hu] at h
        rw [abs_sub_comm u.1 t.1] at h
        linarith [dist_nonneg (x := base i) (y := base j)]
      · by_cases hik : i = k
        · subst k
          simp [rawDist]
          simp only [hij, hjk, ↓reduceIte]
          have hs : (0 : ℝ) ≤ s.1 := s.2.1.le
          have hu : (0 : ℝ) ≤ u.1 := u.2.1.le
          have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
          have h := abs_sub s.1 u.1
          rw [abs_of_nonneg hs, abs_of_nonneg hu] at h
          linarith [dist_nonneg (x := base i) (y := base j),
            dist_nonneg (x := base j) (y := base i)]
        · simp [rawDist]
          simp only [hij, hjk, hik, ↓reduceIte]
          have ht : (0 : ℝ) ≤ t.1 := t.2.1.le
          linarith [dist_triangle (base i) (base j) (base k)]

/-- The explicit metric obtained by attaching the intervals at their base points. -/
@[instance_reducible]
noncomputable def metricSpace (base : ι → X) (ell : ι → ℝ) : MetricSpace (Carrier base ell) where
  dist := rawDist base ell
  dist_self := rawDist_self base ell
  dist_comm := rawDist_comm base ell
  dist_triangle := rawDist_triangle base ell
  eq_of_dist_eq_zero := rawDist_eq_zero base ell

attribute [local instance] metricSpace

@[simp] theorem dist_old (x y : X) :
    dist (old base ell x) (old base ell y) = dist x y := rfl

@[simp] theorem dist_old_newPoint' (x : X) (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) :
    dist (old base ell x) (newPoint base ell i s hs hsell) = dist x (base i) + s := rfl

@[simp] theorem dist_newPoint_old' (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) (x : X) :
    dist (newPoint base ell i s hs hsell) (old base ell x) = dist (base i) x + s := rfl

@[simp] theorem dist_newPoint_same' (i : ι) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hsell : s ≤ ell i) (htell : t ≤ ell i) :
    dist (newPoint base ell i s hs hsell) (newPoint base ell i t ht htell) = |s - t| := by
  exact dist_newPoint_same base ell i s t hs ht hsell htell

@[simp] theorem dist_newPoint_ne' {i j : ι} (hij : i ≠ j) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hsell : s ≤ ell i) (htell : t ≤ ell j) :
    dist (newPoint base ell i s hs hsell) (newPoint base ell j t ht htell) =
      dist (base i) (base j) + s + t := by
  exact dist_newPoint_ne base ell hij s t hs ht hsell htell

/-- The original tree is isometrically embedded in the extension. -/
theorem isometry_old : Isometry (old base ell) := Isometry.of_dist_eq fun _ _ => rfl

@[simp] theorem dist_old_tip (x : X) (i : ι) (hi : 0 < ell i) :
    dist (old base ell x) (tip base ell i hi) = dist x (base i) + ell i := rfl

@[simp] theorem dist_tip_old (i : ι) (hi : 0 < ell i) (x : X) :
    dist (tip base ell i hi) (old base ell x) = dist (base i) x + ell i := rfl

@[simp] theorem dist_tip_same (i : ι) (hi : 0 < ell i) :
    dist (tip base ell i hi) (tip base ell i hi) = 0 := dist_self _

/-- Distinct appended tips have exactly the prescribed through-base distance. -/
@[simp] theorem dist_tip_ne {i j : ι} (hij : i ≠ j) (hi : 0 < ell i) (hj : 0 < ell j) :
    dist (tip base ell i hi) (tip base ell j hj) =
      dist (base i) (base j) + ell i + ell j := by
  change rawDist base ell (newPoint base ell i (ell i) hi le_rfl)
    (newPoint base ell j (ell j) hj le_rfl) = _
  exact dist_newPoint_ne base ell hij (ell i) (ell j) hi hj le_rfl le_rfl

omit [MetricSpace X] in
/-- The attachment belongs to its pendant interval. -/
theorem old_mem_arm (i : ι) : old base ell (base i) ∈ arm base ell i := by
  exact Set.mem_union_left _ (Set.mem_singleton _)

omit [MetricSpace X] in
/-- Every strictly positive height belongs to its pendant interval. -/
theorem newPoint_mem_arm (i : ι) (s : ℝ) (hs : 0 < s) (hsell : s ≤ ell i) :
    newPoint base ell i s hs hsell ∈ arm base ell i := by
  exact Set.mem_union_right _ ⟨s, hs, hsell, rfl⟩

omit [MetricSpace X] in
/-- The tip belongs to its pendant interval. -/
theorem tip_mem_arm (i : ι) (hi : 0 < ell i) : tip base ell i hi ∈ arm base ell i := by
  exact newPoint_mem_arm base ell i (ell i) hi le_rfl

omit [MetricSpace X] in
/-- An old-tree point in a pendant interval is its attachment. -/
theorem eq_base_of_old_mem_arm {x : X} {i : ι} (hx : old base ell x ∈ arm base ell i) :
    x = base i := by
  rcases hx with hx | ⟨s, hs, hsell, h⟩
  · exact Sum.inl.inj (Set.mem_singleton_iff.mp hx)
  · exact (by cases h)

omit [MetricSpace X] in
/-- Different attachment-inclusive pendant intervals meet only at their attachments. -/
theorem eq_attachments_of_mem_arm_inter {z : Carrier base ell} {i j : ι}
    (hij : i ≠ j) (hzi : z ∈ arm base ell i) (hzj : z ∈ arm base ell j) :
    z = old base ell (base i) ∧ z = old base ell (base j) := by
  simp only [arm, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hzi hzj
  rcases hzi with hzi | ⟨s, hs, hsell, hs⟩ <;>
    rcases hzj with hzj | ⟨t, ht, htell, ht⟩
  · exact ⟨hzi, hzj⟩
  · exact (by cases hzi.symm.trans ht)
  · exact (by cases hs.symm.trans hzj)
  · have hindices : i = j := by
      have heq := hs.symm.trans ht
      exact congrArg (fun q => q.1) (Sum.inr.inj heq)
    exact (hij hindices).elim

end Burning.PendantExtension
