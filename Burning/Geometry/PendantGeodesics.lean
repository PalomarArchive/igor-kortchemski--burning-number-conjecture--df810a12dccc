module

public import Burning.Geometry.PendantExtension

@[expose] public section

namespace Burning.PendantExtension

open Set BGW.ContinuumTrees
open scoped Classical

universe u v

variable {X : Type u} {ι : Type v} [MetricSpace X]
variable (base : ι → X) (ell : ι → ℝ)

attribute [local instance] metricSpace

/-- A point at height `t` on the `i`-th pendant, with the old attachment at height zero. -/
noncomputable def armPoint (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i)) : Carrier base ell :=
  if h : t = 0 then old base ell (base i)
  else newPoint base ell i t (lt_of_le_of_ne ht.1 (Ne.symm h)) ht.2

omit [MetricSpace X] in
@[simp] theorem armPoint_zero (i : ι) (h0 : (0 : ℝ) ∈ Icc 0 (ell i)) :
    armPoint base ell i 0 h0 = old base ell (base i) := by
  simp [armPoint]

omit [MetricSpace X] in
@[simp] theorem armPoint_pos (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i)) (h : t ≠ 0) :
    armPoint base ell i t ht = newPoint base ell i t (lt_of_le_of_ne ht.1 (Ne.symm h)) ht.2 := by
  simp [armPoint, h]

@[simp] theorem dist_armPoint_same (i : ι) (s t : ℝ)
    (hs : s ∈ Icc 0 (ell i)) (ht : t ∈ Icc 0 (ell i)) :
    dist (armPoint base ell i s hs) (armPoint base ell i t ht) = |s - t| := by
  by_cases hs0 : s = 0
  · subst s
    by_cases ht0 : t = 0
    · subst t
      simp
    · simp [armPoint, ht0, abs_of_nonneg ht.1]
  · by_cases ht0 : t = 0
    · subst t
      simp [armPoint, hs0, abs_of_nonneg hs.1]
    · simp [armPoint, hs0, ht0]

@[simp] theorem dist_old_armPoint (x : X) (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i)) :
    dist (old base ell x) (armPoint base ell i t ht) = dist x (base i) + t := by
  by_cases h : t = 0
  · subst t
    simp
  · simp [armPoint, h]

@[simp] theorem dist_armPoint_old (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i)) (x : X) :
    dist (armPoint base ell i t ht) (old base ell x) = dist (base i) x + t := by
  rw [dist_comm, dist_old_armPoint, dist_comm]

@[simp] theorem dist_armPoint_ne {i j : ι} (hij : i ≠ j) (s t : ℝ)
    (hs : s ∈ Icc 0 (ell i)) (ht : t ∈ Icc 0 (ell j)) :
    dist (armPoint base ell i s hs) (armPoint base ell j t ht) =
      dist (base i) (base j) + s + t := by
  by_cases hs0 : s = 0
  · subst s
    by_cases ht0 : t = 0
    · subst t
      simp
    · simp [armPoint, ht0]
  · by_cases ht0 : t = 0
    · subst t
      simp [armPoint, hs0]
    · simp [armPoint, hs0, ht0, hij]

omit [MetricSpace X] in
@[simp] theorem armPoint_mem_arm (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i)) :
    armPoint base ell i t ht ∈ arm base ell i := by
  by_cases h : t = 0
  · subst t
    rw [armPoint_zero]
    exact old_mem_arm base ell i
  · rw [armPoint_pos base ell i t ht h]
    exact newPoint_mem_arm base ell i t _ _

omit [MetricSpace X] in
theorem arm_eq_range_armPoint (i : ι) (hi : 0 ≤ ell i) :
    arm base ell i = range (fun t : {t : ℝ // t ∈ Icc 0 (ell i)} => armPoint base ell i t.1 t.2) := by
  ext z
  constructor
  · intro hz
    rcases hz with hz | ⟨s, hs, hsell, rfl⟩
    · have hz' : z = old base ell (base i) := hz
      subst z
      exact ⟨⟨0, ⟨le_rfl, hi⟩⟩, (armPoint_zero base ell i ⟨le_rfl, hi⟩)⟩
    · exact ⟨⟨s, hs.le, hsell⟩, (armPoint_pos base ell i s ⟨hs.le, hsell⟩ hs.ne')⟩
  · rintro ⟨t, rfl⟩
    exact armPoint_mem_arm base ell i t.1 t.2

/-- On its attachment-inclusive interval, `armPoint` is a unit-speed embedding. -/
theorem continuousOn_armPoint (i : ι) :
    ContinuousOn (fun t : {t : ℝ // t ∈ Icc 0 (ell i)} => armPoint base ell i t.1 t.2) univ := by
  rw [Metric.continuousOn_iff]
  intro s _ ε hε
  refine ⟨ε, hε, ?_⟩
  intro t _ hts
  rw [dist_armPoint_same]
  change dist t.1 s.1 < ε at hts
  simpa only [Real.dist_eq] using hts

/-- Pendant arms are compact when their indexing type is finite. Empty arms are included. -/
theorem isCompact_arm [Finite ι] (i : ι) : IsCompact (arm base ell i) := by
  by_cases hi : (0 : ℝ) ≤ ell i
  · rw [arm_eq_range_armPoint base ell i hi]
    exact isCompact_range (continuousOn_univ.mp (continuousOn_armPoint base ell i))
  · have hsingleton : arm base ell i = {old base ell (base i)} := by
      ext z
      constructor
      · intro hz
        rcases hz with hz | ⟨s, hs, hsell, h⟩
        · exact hz
        · exfalso
          linarith
      · intro hz
        exact Set.mem_union_left _ hz
    rw [hsingleton]
    exact isCompact_singleton

/-- With finitely many pendant arms, the extension of a compact space is compact. -/
theorem isCompact_univ [CompactSpace X] [Finite ι] :
    IsCompact (univ : Set (Carrier base ell)) := by
  have hold : IsCompact (old base ell '' (univ : Set X)) :=
    IsCompact.image (f := old base ell) (_root_.isCompact_univ : IsCompact (univ : Set X)) (isometry_old base ell).continuous
  have hc := hold.union (isCompact_iUnion fun i : ι => isCompact_arm base ell i)
  have heq : (univ : Set (Carrier base ell)) =
      old base ell '' univ ∪ ⋃ i, arm base ell i := by
    ext z
    constructor
    · intro _
      rcases z with x | ⟨i, s⟩
      · exact Or.inl ⟨x, mem_univ _, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i, newPoint_mem_arm base ell i s.1 s.2.1 s.2.2⟩)
    · intro _
      exact mem_univ _
  rw [heq]
  exact hc

/-- A compact-space structure for a finitely indexed pendant extension. -/
theorem compactSpace [CompactSpace X] [Finite ι] : CompactSpace (Carrier base ell) :=
  ⟨isCompact_univ base ell⟩

attribute [local instance] compactSpace

private theorem exists_midpoint_old_arm (x : X) (i : ι) (t : ℝ) (ht : t ∈ Icc 0 (ell i))
    (hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ) :
    ∃ m : Carrier base ell,
      dist (old base ell x) m = dist (old base ell x) (armPoint base ell i t ht) / 2 ∧
      dist m (armPoint base ell i t ht) = dist (old base ell x) (armPoint base ell i t ht) / 2 := by
  obtain ⟨γ, hγ⟩ := hseg x (base i)
  let a : ℝ := (dist x (base i) + t) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.1, dist_nonneg (x := x) (y := base i)]
  by_cases hax : a ≤ dist x (base i)
  · have haIcc : a ∈ Icc 0 (dist x (base i)) := ⟨ha, hax⟩
    refine ⟨old base ell (γ a), ?_, ?_⟩
    · rw [dist_old, hγ.dist_left haIcc, dist_old_armPoint]
    · rw [dist_old_armPoint, hγ.dist_right haIcc, dist_old_armPoint]
      dsimp [a]
      ring
  · have hta : dist x (base i) < a := lt_of_not_ge hax
    let u : ℝ := a - dist x (base i)
    have hu : u ∈ Icc 0 (ell i) := by
      constructor
      · exact (sub_nonneg.mpr hta.le)
      · dsimp [u, a]
        linarith [ht.1, ht.2, dist_nonneg (x := x) (y := base i)]
    refine ⟨armPoint base ell i u hu, ?_, ?_⟩
    · rw [dist_old_armPoint, dist_old_armPoint]
      dsimp [u, a]
      ring
    · rw [dist_armPoint_same base ell, dist_old_armPoint]
      have hu' : u - t ≤ 0 := by dsimp [a] at hta; dsimp [u, a]; linarith [ht.1, dist_nonneg (x := x) (y := base i)]
      rw [abs_of_nonpos hu']
      dsimp [u, a]
      ring

private theorem exists_midpoint_arm_arm_same (i : ι) (s t : ℝ)
    (hs : s ∈ Icc 0 (ell i)) (ht : t ∈ Icc 0 (ell i)) :
    ∃ m : Carrier base ell,
      dist (armPoint base ell i s hs) m = dist (armPoint base ell i s hs) (armPoint base ell i t ht) / 2 ∧
      dist m (armPoint base ell i t ht) = dist (armPoint base ell i s hs) (armPoint base ell i t ht) / 2 := by
  let u : ℝ := (s + t) / 2
  have hu : u ∈ Icc 0 (ell i) := by
    constructor
    · dsimp [u]
      linarith [hs.1, ht.1]
    · dsimp [u]
      linarith [hs.2, ht.2]
  refine ⟨armPoint base ell i u hu, ?_, ?_⟩ <;> rw [dist_armPoint_same base ell, dist_armPoint_same base ell]
  · dsimp [u]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (by linarith : s - (s + t) / 2 ≤ 0), abs_of_nonpos (by linarith : s - t ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - (s + t) / 2), abs_of_nonneg (by linarith : 0 ≤ s - t)]
      linarith
  · dsimp [u]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (by linarith : (s + t) / 2 - t ≤ 0), abs_of_nonpos (by linarith : s - t ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ (s + t) / 2 - t), abs_of_nonneg (by linarith : 0 ≤ s - t)]
      linarith

private theorem exists_midpoint_arm_arm_ne {i j : ι} (hij : i ≠ j) (s t : ℝ)
    (hs : s ∈ Icc 0 (ell i)) (ht : t ∈ Icc 0 (ell j))
    (hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ) :
    ∃ m : Carrier base ell,
      dist (armPoint base ell i s hs) m =
        dist (armPoint base ell i s hs) (armPoint base ell j t ht) / 2 ∧
      dist m (armPoint base ell j t ht) =
        dist (armPoint base ell i s hs) (armPoint base ell j t ht) / 2 := by
  obtain ⟨γ, hγ⟩ := hseg (base i) (base j)
  let D : ℝ := dist (base i) (base j) + s + t
  let a : ℝ := D / 2
  have ha : 0 ≤ a := by dsimp [a, D]; linarith [hs.1, ht.1, dist_nonneg (x := base i) (y := base j)]
  by_cases has : a ≤ s
  · have hu : s - a ∈ Icc 0 (ell i) := ⟨sub_nonneg.mpr has, by linarith [hs.2]⟩
    refine ⟨armPoint base ell i (s - a) hu, ?_, ?_⟩
    · rw [dist_armPoint_same base ell, dist_armPoint_ne base ell hij]
      rw [abs_of_nonneg (by linarith : 0 ≤ s - (s - a))]
      dsimp [a, D]
      ring
    · rw [dist_armPoint_ne base ell hij, dist_armPoint_ne base ell hij]
      dsimp [a, D]
      ring
  · have hsa : s < a := lt_of_not_ge has
    by_cases had : a ≤ s + dist (base i) (base j)
    · let u : ℝ := a - s
      have hu : u ∈ Icc 0 (dist (base i) (base j)) := by
        exact ⟨sub_nonneg.mpr hsa.le, by dsimp [u]; linarith⟩
      refine ⟨old base ell (γ u), ?_, ?_⟩
      · rw [dist_armPoint_old, hγ.dist_left hu, dist_armPoint_ne base ell hij]
        dsimp [u, a, D]
        ring
      · rw [dist_old_armPoint, hγ.dist_right hu, dist_armPoint_ne base ell hij]
        dsimp [u, a, D]
        ring
    · have hda : s + dist (base i) (base j) < a := lt_of_not_ge had
      let u : ℝ := t - a
      have hu : u ∈ Icc 0 (ell j) := by
        constructor
        · dsimp [a, D] at hda
          dsimp [u, a, D]
          linarith
        · have huta : u ≤ t := by
            dsimp [u]
            linarith [ha]
          exact huta.trans ht.2
      refine ⟨armPoint base ell j u hu, ?_, ?_⟩
      · rw [dist_armPoint_ne base ell hij, dist_armPoint_ne base ell hij]
        dsimp [u, a, D]
        ring
      · rw [dist_armPoint_same base ell, dist_armPoint_ne base ell hij]
        have hut : u - t ≤ 0 := by dsimp [u]; linarith [ha]
        rw [abs_of_nonpos hut]
        dsimp [u, a, D]
        ring

/-- Exact midpoints in the pendant extension, obtained from geodesics in the original space. -/
theorem hasMidpoints (hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ) :
    RealTree.HasMidpoints (Carrier base ell) := by
  intro z w
  have hz : ∀ (z : Carrier base ell),
      (∃ x, z = old base ell x) ∨ ∃ (i : ι) (s : ℝ) (hs : s ∈ Icc 0 (ell i)), z = armPoint base ell i s hs := by
    intro q
    rcases q with x | ⟨i, s⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨i, s.1, ⟨s.2.1.le, s.2.2⟩, (armPoint_pos base ell i s.1 _ s.2.1.ne').symm⟩
  rcases hz z with ⟨x, rfl⟩ | ⟨i, s, hs, rfl⟩ <;> rcases hz w with ⟨y, rfl⟩ | ⟨j, t, ht, rfl⟩
  · obtain ⟨γ, hγ⟩ := hseg x y
    let a : ℝ := dist x y / 2
    have ha : a ∈ Icc 0 (dist x y) := ⟨by dsimp [a]; positivity, by dsimp [a]; linarith [dist_nonneg (x := x) (y := y)]⟩
    exact ⟨old base ell (γ a), by rw [dist_old, dist_old, hγ.dist_left ha],
      by rw [dist_old, dist_old, hγ.dist_right ha]; dsimp [a]; ring⟩
  · exact exists_midpoint_old_arm base ell x j t ht hseg
  · obtain ⟨m, hm₁, hm₂⟩ := exists_midpoint_old_arm base ell y i s hs hseg
    exact ⟨m, by rw [dist_comm, dist_comm (armPoint base ell i s hs) (old base ell y)]; exact hm₂,
      by rw [dist_comm m (old base ell y), dist_comm (armPoint base ell i s hs) (old base ell y)]; exact hm₁⟩
  · by_cases hij : i = j
    · subst j
      exact exists_midpoint_arm_arm_same base ell i s t hs ht
    · exact exists_midpoint_arm_arm_ne base ell hij s t hs ht hseg

/-- Any two points of a compact finitely indexed pendant extension are joined by a geodesic. -/
theorem exists_isSegment [CompactSpace X] [Finite ι]
    (hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ) (z w : Carrier base ell) :
    ∃ γ, RealTree.IsSegment z w γ :=
  RealTree.exists_isSegment (hasMidpoints base ell hseg) z w

end Burning.PendantExtension
