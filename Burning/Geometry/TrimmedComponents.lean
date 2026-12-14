module

public import Burning.Core
public import Burning.Geometry.BallTraces

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X : Type*} [MetricSpace X]

/-- Passing to subsegments of opposite arms preserves the separating point. -/
theorem mem_segment_of_opposite_arms {p u v x y : X} (hp : p ∈ segment u v)
    (hx : x ∈ segment p u) (hy : y ∈ segment p v) : p ∈ segment x y := by
  rw [mem_segment_iff] at hp hx hy ⊢
  apply le_antisymm ?_ (dist_triangle x p y)
  linarith [dist_triangle u x v, dist_triangle x y v,
    dist_comm u p, dist_comm x p, dist_comm u x]

/-- A point with three directions in the core extending at least the given height. -/
@[expose] def HeavyAt (C : Set X) (b : ℝ) (p : X) : Prop :=
  p ∈ C ∧ ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C,
    b ≤ dist p x ∧ b ≤ dist p y ∧ b ≤ dist p z ∧
      p ∈ segment x y ∧ p ∈ segment y z ∧ p ∈ segment x z

variable [CompactSpace X]

/-- A point at any prescribed distance along a real-tree segment. -/
theorem exists_point_on_segment_at_dist (h : TreeMetric X) {a b : X} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ dist a b) :
    ∃ q ∈ segment a b, dist a q = t ∧ dist q b = dist a b - t := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h a b).1
  refine ⟨γ t, ?_, hγ.dist_left ⟨ht₀, ht⟩, hγ.dist_right ⟨ht₀, ht⟩⟩
  rw [RealTree.segment_eq_image h.1 hγ]
  exact ⟨t, ⟨ht₀, ht⟩, rfl⟩

/-- If the trimmed core has at most one point, all pairs of points are at distance at most
twice the trimming parameter. -/
theorem pairwise_dist_le_of_subsingleton_core (h : TreeMetric X) {S : Set X}
    (hS : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : (core S a).Subsingleton) : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * a := by
  intro x hx y hy
  by_contra! hbig
  obtain ⟨p, hp, hxp, hpy⟩ := exists_point_on_segment_at_dist h (a := x) (b := y) ha
    (by linarith)
  obtain ⟨q, hq, hxq, hqy⟩ := exists_point_on_segment_at_dist h
    (a := x) (b := y) (t := dist x y - a) (by linarith) (by linarith)
  have hpC : p ∈ core S a :=
    ⟨hS x hx y hy hp, x, hx, y, hy, mem_segment_iff.mp hp, by linarith, by linarith⟩
  have hqC : q ∈ core S a :=
    ⟨hS x hx y hy hq, x, hx, y, hy, mem_segment_iff.mp hq, by linarith, by linarith⟩
  rw [hsmall hpC hqC] at hxp
  linarith

/-- In the empty or singleton core case, the largest available burning ball covers the tree. -/
theorem covers_of_subsingleton_core (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hne : S.Nonempty) (hconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {k : ℕ} (hk : 1 ≤ k) (hsmall : (core S ((k : ℝ) / 1024)).Subsingleton) :
    Covers S k := by
  cases k with
  | zero => omega
  | succ k =>
    let a : ℝ := ((k + 1 : ℕ) : ℝ) / 1024
    have ha : 0 ≤ a := by positivity
    have hd := pairwise_dist_le_of_subsingleton_core h hconv ha hsmall
    have hdiam : diam S ≤ 2 * a := diam_le_of_forall_dist_le (by positivity) hd
    obtain ⟨c, hc, hcov⟩ :=
      (exists_subtree_closedBall_iff_diam h hS hne hconv Subset.rfl ha).mpr hdiam
    refine ⟨fun _ ↦ c, fun _ ↦ hc, fun y hy ↦ ⟨Fin.last k, ?_⟩⟩
    have hb := mem_closedBall.mp (hcov hy)
    rw [dist_comm, Fin.val_last]
    dsimp [a] at hb
    push_cast at hb
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Every point of a compact subtree with nonempty trimmed core is at distance at most
the trimming parameter from its projection onto that core. -/
theorem dist_treeProjection_core_le (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S) {a : ℝ} (ha : 0 ≤ a)
    (hne : (core S a).Nonempty) {y : X} (hy : y ∈ S) :
    dist y (treeProjection h (isCompact_core hS a) hne (core_segment_closed h.1 a hconv) y) ≤ a := by
  let p := treeProjection h (isCompact_core hS a) hne (core_segment_closed h.1 a hconv) y
  have hpC : p ∈ core S a :=
    treeProjection_mem h (isCompact_core hS a) hne (core_segment_closed h.1 a hconv) y
  obtain ⟨hpS, x₁, hx₁, x₂, hx₂, hseg, ha₁, ha₂⟩ := hpC
  have hw : ∃ w ∈ S, p ∈ segment w y ∧ a ≤ dist w p := by
    rcases one_endpoint_beyond h.1 hseg y with h₁ | h₂
    · exact ⟨x₁, hx₁, h₁, ha₁⟩
    · exact ⟨x₂, hx₂, h₂, by simpa only [dist_comm x₂ p] using ha₂⟩
  obtain ⟨w, hwS, hpw, haw⟩ := hw
  change dist y p ≤ a
  by_contra! hlong
  let t := (dist p y - a) / 2
  have ht₀ : 0 < t := by dsimp [t]; linarith [dist_comm p y]
  have ht : t ≤ dist p y := by dsimp [t]; linarith [dist_nonneg (x := p) (y := y)]
  obtain ⟨q, hq, hpq, hqy⟩ := exists_point_on_segment_at_dist h ht₀.le ht
  have hwp := mem_segment_iff.mp hpw
  have hwq : dist w q = dist w p + t := by
    linarith [dist_triangle w p q, dist_triangle w q y]
  have hqC : q ∈ core S a := by
    refine ⟨hconv p hpS y hy hq, w, hwS, y, hy, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · dsimp [t] at hqy
      linarith [dist_comm p y]
  have hg : dist y q = dist y p + dist p q :=
    dist_eq_dist_treeProjection_add_dist h (isCompact_core hS a) hne
      (core_segment_closed h.1 a hconv) hqC
  linarith [dist_comm y p, dist_comm y q]

private theorem shorten_arm_into_core (h : TreeMetric X) {T S : Set X}
    (hST : S ⊆ T) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {p v w : X} (hp : p ∈ S) (hv : v ∈ S) (hw : w ∈ T) (hpvw : p ∈ segment v w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hvw : b + a < dist p v) (hpw : a ≤ dist p w) :
    ∃ q ∈ S ∩ core T a, q ∈ segment p v ∧ b < dist p q := by
  let t := dist p v - a
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have ht : t ≤ dist p v := by dsimp [t]; linarith
  obtain ⟨q, hq, hpq, hqv⟩ := exists_point_on_segment_at_dist h ht₀ ht
  have hqS := hSconv p hp v hv hq
  have hqv' : dist v q = a := by linarith [dist_comm v q]
  have hpa := mem_segment_iff.mp hpvw
  have hqw : dist q w = t + dist p w := by
    linarith [dist_triangle q p w, dist_triangle v q w, dist_comm q p, dist_comm v p]
  refine ⟨q, ⟨hqS, hST hqS, v, hST hv, w, hw, ?_, ?_, ?_⟩, hq, ?_⟩
  · linarith [dist_comm v p]
  · linarith
  · linarith
  · dsimp [t] at hpq
    linarith

/-- In a convex component containing no heavy core vertex, every point lies within
`b + a` of any diameter segment of that component. -/
theorem dist_to_diameter_le_of_no_heavy_core (h : TreeMetric X) {T S : Set X}
    (hST : S ⊆ T) (hSconv : ∀ x ∈ S, ∀ y ∈ S, segment x y ⊆ S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hno : ∀ p ∈ S, ¬ HeavyAt (core T a) b p)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hdiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ dist x y) :
    ∀ z ∈ S, infDist z (segment x y) ≤ b + a := by
  intro z hz
  have hK : IsCompact (segment x y) := (RealTree.isClosed_segment _ _).isCompact
  have hn : (segment x y).Nonempty := ⟨x, RealTree.left_mem_segment _ _⟩
  have hKconv : ∀ p ∈ segment x y, ∀ q ∈ segment x y, segment p q ⊆ segment x y :=
    fun p hp q hq ↦ segment_closed_under_segments h.1 hp hq
  obtain ⟨p, ⟨hp, hpgate⟩, _⟩ := exists_unique_gate h hK hn hKconv z
  have hpS := hSconv x hx y hy hp
  have hpx : p ∈ segment x z := by
    rw [segment_comm, mem_segment_iff]
    exact (hpgate x (RealTree.left_mem_segment _ _)).symm
  have hpy : p ∈ segment y z := by
    rw [segment_comm, mem_segment_iff]
    exact (hpgate y (RealTree.right_mem_segment _ _)).symm
  have hzp : dist z p ≤ b + a := by
    by_contra! hlarge
    have hpx' := mem_segment_iff.mp hpx
    have hpy' := mem_segment_iff.mp hpy
    have hxy := mem_segment_iff.mp hp
    have hdx : b + a < dist p x := by
      linarith [hdiam y hy z hz, dist_comm x p, dist_comm y p, dist_comm z p]
    have hdy : b + a < dist p y := by linarith [hdiam x hx z hz, dist_comm z p]
    have hdz : b + a < dist p z := by rwa [dist_comm]
    obtain ⟨u, hu, hup, huheight⟩ := shorten_arm_into_core h hST hSconv hpS hx (hST hy) hp
      ha hb hdx (by linarith)
    obtain ⟨v, hv, hvp, hvheight⟩ := shorten_arm_into_core h hST hSconv hpS hy (hST hx)
      (segment_comm x y ▸ hp) ha hb hdy (by linarith)
    obtain ⟨w, hw, hwp, hwheight⟩ := shorten_arm_into_core h hST hSconv hpS hz (hST hx)
      (segment_comm x z ▸ hpx) ha hb hdz (by linarith)
    have hpCore : p ∈ core T a :=
      ⟨hST hpS, x, hST hx, y, hST hy, hxy, by linarith [dist_comm x p], by linarith⟩
    exact hno p hpS ⟨hpCore, u, hu.2, v, hv.2, w, hw.2,
      huheight.le, hvheight.le, hwheight.le,
      mem_segment_of_opposite_arms hp hup hvp,
      mem_segment_of_opposite_arms hpy hvp hwp,
      mem_segment_of_opposite_arms hpx hup hwp⟩
  exact (infDist_le_dist_of_mem hp).trans hzp

end Burning
