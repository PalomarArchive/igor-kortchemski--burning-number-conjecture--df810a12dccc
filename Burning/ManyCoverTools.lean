module

public import Burning.Geometry.WalkCovers
public import Burning.TripleRadii
public import Burning.TwoBallTree
public import Burning.RigidityMass

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [BorelSpace X]

omit [Nonempty X] in
/-- Finite-span length controls the diameter of an arbitrary demand set. -/
theorem pairwise_dist_le_of_lengthLE (h : TreeMetric X) {S : Set X} {L : ℝ}
    (hL : LengthLE S L) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ L := by
  let pair : Fin 2 → X := ![x, y]
  have hspan := length_span h pair
  change RealTree.lengthMeasure X (span ![x,y]) = _ at hspan
  rw [span_two_eq_segment, RealTree.lengthMeasure_segment h.1 ((treeMetric_iff _).mp h x y).1] at hspan
  have he : spanLength pair = dist x y := by
    exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (Finset.sum_nonneg fun _ _ => infDist_nonneg)).mp hspan).symm
  rw [← he]
  exact hL 1 pair (by intro i; fin_cases i <;> assumption)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Allow empty demands in the diameter form of the single-ball lemma. -/
theorem exists_ball_of_pairwise_dist {S : Set X} (h : TreeMetric X) {r : ℝ}
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ 2*r) : ∃ c : X, S ⊆ closedBall c r := by
  by_cases hn : S.Nonempty
  · obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h hn hdiam
    have he : 2*r/2 = r := by ring
    exact ⟨c, he ▸ hc⟩
  · exact ⟨Classical.choice ‹Nonempty X›, by rw [not_nonempty_iff_eq_empty.mp hn]; exact empty_subset _⟩

/-- A demand set of length at most `w+z` is covered by widths `w,z`
when the larger width is at least twice the smaller. -/
theorem exists_two_balls_of_lengthLE (h : TreeMetric X) {S : Set X} {w z : ℝ}
    (hz : 0 < z) (hw : 2*z ≤ w) (hL : LengthLE S (w+z)) :
    ∃ c d : X, S ⊆ closedBall c (w/2) ∪ closedBall d (z/2) := by
  classical
  let radius : Fin 2 → ℝ := ![w/2, z/2]
  let A (x : S) : Set (Fin 2 → X) := ⋃ i, {c | dist (c i) x ≤ radius i}
  have hclosed (x : S) : IsClosed (A x) := isClosed_iUnion_of_finite fun i =>
    isClosed_le ((continuous_apply i).dist continuous_const) continuous_const
  have hfinite (t : Finset S) : (univ ∩ ⋂ x ∈ t, A x).Nonempty := by
    by_cases hn : t.Nonempty
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hn)
      let e := (t.equivFinOfCardEq hm).symm
      let a (j : Fin (m+1)) : X := ((e j : t) : S)
      have ha (j : Fin (m+1)) : a j ∈ S := ((e j : t) : S).property
      have hconv : ∀ x ∈ span a, ∀ y ∈ span a, segment x y ⊆ span a :=
        fun x hx y hy => RealTree.segment_subset_span h.1 (fun u v => ((treeMetric_iff _).mp h u v).1) a hx hy
      have hLen : 0 ≤ spanLength a := Finset.sum_nonneg fun _ _ => infDist_nonneg
      have hμ : RealTree.lengthMeasure X (span a) ≤ ENNReal.ofReal (spanLength a) := (length_span h a).le
      obtain ⟨U, V, hV, _, hsum, _, hhalf, _, hcover⟩ := finite_span_two_ball_of_split h a
        (P := span a) (Q := span a) (union_self _).symm hconv hconv hLen hμ hμ
      have hs := TripleRadii.splitShift_radius_bounds hz hw hV hsum hhalf (hL m a ha)
      obtain ⟨c, _, d, _, hcd⟩ := hcover _ hs.1 hs.2.1
      refine ⟨![c,d], mem_univ _, mem_iInter₂.mpr fun x hx => ?_⟩
      have hx' : (x : X) ∈ span a := by
        change (x : X) ∈ RealTree.span a
        have he : a (e.symm ⟨x, hx⟩) = x := by
          dsimp only [a]
          rw [Equiv.apply_symm_apply]
        rw [← he]
        exact RealTree.sample_mem_span a _
      rcases hcd hx' with hc | hd
      · exact mem_iUnion.mpr ⟨0, by simpa [radius, dist_comm] using (mem_closedBall.mp hc).trans hs.2.2.1⟩
      · exact mem_iUnion.mpr ⟨1, by simpa [radius, dist_comm] using (mem_closedBall.mp hd).trans hs.2.2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.choice ‹Nonempty X›, by simp⟩
  obtain ⟨c, _, hc⟩ := isCompact_univ.inter_iInter_nonempty A hclosed hfinite
  refine ⟨c 0, c 1, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hc ⟨x,hx⟩)
  fin_cases j
  · exact Or.inl (mem_closedBall.mpr (by simpa [radius, dist_comm] using hj))
  · exact Or.inr (mem_closedBall.mpr (by simpa [radius, dist_comm] using hj))

namespace AllocatedCover

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
/-- A single actual label assigned to a ball. -/
def singletonBall {k : ℕ} (j : Fin k) (c : X) {D : Set X}
    (hcover : D ⊆ closedBall c ((j.val : ℝ)+1/2)) : AllocatedCover univ D {j} where
  centre _ := c
  centre_mem _ := mem_univ _
  cover x hx := ⟨⟨j, Finset.mem_singleton_self j⟩, by simpa only [dist_comm] using mem_closedBall.mp (hcover hx)⟩

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
/-- A two-ball residual cover retaining the actual two labels. -/
noncomputable def pairBalls {k : ℕ} (a b : Fin k) (c d : X) (hab : a ≠ b) {D : Set X}
    (hD : D ⊆ closedBall c ((a.val : ℝ)+1/2) ∪ closedBall d ((b.val : ℝ)+1/2)) :
    AllocatedCover univ D {a,b} := by
  let centre (j : ↥({a,b} : Finset (Fin k))) := if j.val = a then c else d
  refine ⟨centre, fun _ => mem_univ _, fun x hx => ?_⟩
  rcases hD hx with h | h
  · exact ⟨⟨a, by simp⟩, by simpa [centre, dist_comm] using mem_closedBall.mp h⟩
  · exact ⟨⟨b, by simp⟩, by simpa [centre, hab.symm, dist_comm] using mem_closedBall.mp h⟩

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- Project any allocated cover from its ambient tree to the original subtree. -/
theorem project_and_complete (h : TreeMetric X) {k : ℕ} {S D : Set X}
    {labels : Finset (Fin k)} (a : AllocatedCover univ D labels)
    (hS : IsCompact S) (hne : S.Nonempty) (hconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    (hD : S ⊆ D) : Covers S k := by
  let p : X → X := treeProjection h hS hne hconv
  have hp (x : X) : p x ∈ S := treeProjection_mem h hS hne hconv x
  let projected : AllocatedCover S S labels := ⟨p ∘ a.centre, fun j => hp _, fun z hz => by
    obtain ⟨j, hj⟩ := a.cover z (hD hz)
    refine ⟨j, ?_⟩
    have he := dist_eq_dist_treeProjection_add_dist h hS hne hconv (z := a.centre j) hz
    change dist (a.centre j) z = dist (a.centre j) (p (a.centre j)) + dist (p (a.centre j)) z at he
    change dist (p (a.centre j)) z ≤ _
    linarith [dist_nonneg (x := a.centre j) (y := p (a.centre j))]⟩
  exact projected.complete hne Subset.rfl

end AllocatedCover
end Burning
