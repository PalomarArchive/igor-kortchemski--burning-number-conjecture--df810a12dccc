module

public import Burning.Explicit.CoreArcInterior
public import Burning.Explicit.PriceTranslation
import Burning.Geometry.BallTraces

public section

namespace Burning.PriceTranslationGeometry

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open CoreArcGeometry PriceCalculus
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The points of the subtree whose gates lie in the initial interval of
length `x` on the arc from `u` to `w`. -/
noncomputable def projectionPrefix (h : TreeMetric X) (S : Set X) (u w : X) (x : ℝ) :
    Set X := {p ∈ S | dist u (arcProjection h u w p) ≤ x}

/-- The points of the subtree whose gates lie beyond distance `x` from
`u` on the arc to `w`, including the gate exactly at `x`. -/
noncomputable def projectionSuffix (h : TreeMetric X) (S : Set X) (u w : X) (x : ℝ) :
    Set X := {p ∈ S | x ≤ dist u (arcProjection h u w p)}

theorem projectionPrefix_mono (h : TreeMetric X) (S : Set X) (u w : X) :
    Monotone (projectionPrefix h S u w) := by
  intro x y hxy p hp
  exact ⟨hp.1, hp.2.trans hxy⟩

theorem projectionSuffix_antitone (h : TreeMetric X) (S : Set X) (u w : X) :
    Antitone (projectionSuffix h S u w) := by
  intro x y hxy p hp
  exact ⟨hp.1, hxy.trans hp.2⟩

theorem projectionPrefix_union_suffix (h : TreeMetric X) (S : Set X) (u w : X)
    (x : ℝ) : projectionPrefix h S u w x ∪ projectionSuffix h S u w x = S := by
  ext p
  constructor
  · rintro (hp | hp) <;> exact hp.1
  · intro hp
    rcases le_total (dist u (arcProjection h u w p)) x with hp' | hp'
    · exact Or.inl ⟨hp, hp'⟩
    · exact Or.inr ⟨hp, hp'⟩

theorem projectionSuffix_eq_reversePrefix (h : TreeMetric X) (S : Set X) (u w : X)
    (x : ℝ) :
    projectionSuffix h S u w x = projectionPrefix h S w u (dist u w - x) := by
  ext p
  have hg := mem_segment_iff.mp (arcProjection_mem h u w p)
  have hf :
      x ≤ dist u (arcProjection h u w p) ↔
        dist w (arcProjection h w u p) ≤ dist u w - x := by
    rw [arcProjection_swap h u w p, dist_comm w (arcProjection h u w p)]
    constructor <;> intro hx <;> linarith
  exact and_congr_right (fun _ => hf)

theorem projectionPrefix_arc_point (h : TreeMetric X)
    {S : Set X} {u w z : X} {x : ℝ} (hz : z ∈ segment u w) (hzS : z ∈ S)
    (hd : dist u z ≤ x) : z ∈ projectionPrefix h S u w x := by
  refine ⟨hzS, ?_⟩
  rw [arcProjection_eq_self h hz]
  exact hd

private theorem arcProjection_leg_subset (h : TreeMetric X)
    {S : Set X} {u w p : X}
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) (hp : p ∈ S) :
    segment p (arcProjection h u w p) ⊆
      (S \ segment u w) ∪ {arcProjection h u w p} := by
  intro z hz
  by_cases hzAxis : z ∈ segment u w
  · have hg := mem_segment_iff.mp hz
    have hd := arcProjection_dist h (x := p) hzAxis
    have heq : z = arcProjection h u w p := by
      apply dist_eq_zero.mp
      linarith [dist_comm z (arcProjection h u w p)]
    exact Or.inr (mem_singleton_iff.mpr heq)
  · exact Or.inl ⟨hconv p hp _ (hAxis (arcProjection_mem h u w p)) hz, hzAxis⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- A prefix, including all its grafts, has diameter at most the length
of the initial interval plus the total length outside the diameter arc. -/
theorem dist_le_of_mem_projectionPrefix (h : TreeMetric X)
    {S : Set X} {u w p q : X} {b x : ℝ}
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hxD : x ≤ dist u w)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hp : p ∈ projectionPrefix h S u w x) (hq : q ∈ projectionPrefix h S u w x) :
    dist p q ≤ x + b := by
  obtain ⟨z, hz, huz, _⟩ := exists_point_on_segment_at_dist h (a := u) (b := w) hx hxD
  let g := arcProjection h u w
  have hgp : g p ∈ segment u z := by
    apply mem_prefix_segment h.1 (arcProjection_mem h u w p) hz
    rw [huz]
    exact hp.2
  have hgq : g q ∈ segment u z := by
    apply mem_prefix_segment h.1 (arcProjection_mem h u w q) hz
    rw [huz]
    exact hq.2
  have hmid : segment (g p) (g q) ⊆ segment u z :=
    segment_subset_of_endpoints_in_segment h hgp hgq
  have hleft := arcProjection_leg_subset h hAxis hconv hp.1
  have hright := arcProjection_leg_subset h hAxis hconv hq.1
  have hsub : segment p q ⊆ segment u z ∪ (S \ segment u w) := by
    intro a ha
    rcases segment_subset_union_segments h.1 p q (g p) ha with ha | ha
    · rcases hleft ha with ha | ha
      · exact Or.inr ha
      · exact Or.inl (by simpa only [mem_singleton_iff.mp ha] using hgp)
    · rcases segment_subset_union_segments h.1 (g p) q (g q) ha with ha | ha
      · exact Or.inl (hmid ha)
      · rw [segment_comm (g q) q] at ha
        rcases hright ha with ha | ha
        · exact Or.inr ha
        · exact Or.inl (by simpa only [mem_singleton_iff.mp ha] using hgq)
  let μ := RealTree.lengthMeasure X
  have hmeasure : μ (segment p q) ≤ ENNReal.ofReal (x + b) := calc
    _ ≤ μ (segment u z ∪ (S \ segment u w)) := measure_mono hsub
    _ ≤ μ (segment u z) + μ (S \ segment u w) := measure_union_le _ _
    _ ≤ ENNReal.ofReal x + ENNReal.ofReal b := by
      rw [show μ (segment u z) = ENNReal.ofReal x from
        (RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h u z).1)).trans
          (congrArg ENNReal.ofReal huz)]
      exact add_le_add le_rfl hOff
    _ = _ := (ENNReal.ofReal_add hx hb).symm
  rw [show μ (segment p q) = ENNReal.ofReal (dist p q) from
    RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h p q).1)] at hmeasure
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx hb)).mp hmeasure

theorem dist_le_of_mem_projectionSuffix (h : TreeMetric X)
    {S : Set X} {u w p q : X} {b x : ℝ}
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hxD : x ≤ dist u w)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hp : p ∈ projectionSuffix h S u w x) (hq : q ∈ projectionSuffix h S u w x) :
    dist p q ≤ dist u w - x + b := by
  rw [projectionSuffix_eq_reversePrefix] at hp hq
  have hAxis' : segment w u ⊆ S := by rwa [segment_comm]
  have hOff' : RealTree.lengthMeasure X (S \ segment w u) ≤ ENNReal.ofReal b := by
    rwa [segment_comm]
  exact dist_le_of_mem_projectionPrefix h hAxis' hconv hb (sub_nonneg.mpr hxD)
    (by linarith [dist_comm u w]) hOff' hp hq

omit [MeasurableSpace X] [BorelSpace X] in
/-- A ball containing both ends of a prefix reaches inward from the root
by the smaller of the two longitudinal clearances, with loss at most
the entire off-arc length. -/
theorem prefix_ball_margin (h : TreeMetric X) {u w z v c : X} {b : ℝ}
    (hz : z ∈ segment u w)
    (hc₁ : dist c u ≤ (dist u z + b) / 2)
    (hc₂ : dist c z ≤ (dist u z + b) / 2)
    (hv : dist v (arcProjection h u w v) ≤ b) :
    dist c v + (min (dist u (arcProjection h u w v))
      (dist u z - dist u (arcProjection h u w v)) - b) ≤ (dist u z + b) / 2 := by
  obtain ⟨m, hum, hmz⟩ := h.2 u z
  have hm : m ∈ segment u z := mem_segment_iff.mpr (by linarith)
  have hmAxis : m ∈ segment u w :=
    segment_subset_of_endpoints_in_segment h (RealTree.left_mem_segment u w) hz hm
  have hcM : dist c m ≤ b / 2 := by
    have hf := h.1 u z c m
    rw [dist_comm z m, hum, hmz] at hf
    rcases le_max_iff.mp hf with h₁ | h₂ <;>
      linarith [dist_comm u c, dist_comm z c]
  let g := arcProjection h u w v
  have hg : g ∈ segment u w := arcProjection_mem h u w v
  have hmd : dist m g = |dist u m - dist u g| := by
    rcases le_total (dist u m) (dist u g) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [mem_segment_iff.mp hmAxis, mem_segment_iff.mp hg,
        mem_segment_iff.mp (mem_segment_of_dist_le h.1 hmAxis hg hle)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [mem_segment_iff.mp hmAxis, mem_segment_iff.mp hg,
        mem_segment_iff.mp (mem_segment_of_dist_le h.1 hg hmAxis hle), dist_comm g m]
  have hmd_min : dist m g + min (dist u g) (dist u z - dist u g) = dist u z / 2 := by
    rw [hmd, hum]
    by_cases hle : dist u g ≤ dist u z / 2
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
      ring
  have hvg := arcProjection_dist h (x := v) hmAxis
  change dist v m = dist v g + dist g m at hvg
  change dist v g ≤ b at hv
  change dist c v + (min (dist u g) (dist u z - dist u g) - b) ≤ (dist u z + b) / 2
  linarith [dist_triangle c m v, dist_comm m v, dist_comm g m]

/-- Every prefix is covered by one ball of radius half its width budget.
The centre can be chosen in the original compact subtree. -/
theorem exists_projectionPrefix_ball (h : TreeMetric X)
    {S : Set X} {u w : X} {b x : ℝ} (hS : IsCompact S)
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hxD : x ≤ dist u w)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b) :
    ∃ c ∈ S, projectionPrefix h S u w x ⊆ closedBall c ((x + b) / 2) := by
  have hsub : projectionPrefix h S u w x ⊆ S := fun _ hp => hp.1
  have hSne : S.Nonempty := ⟨u, hAxis (RealTree.left_mem_segment u w)⟩
  refine (exists_subtree_closedBall_iff_diam h hS hSne hconv hsub (by positivity)).mpr ?_
  apply diam_le_of_forall_dist_le (by positivity)
  intro p hp q hq
  linarith [dist_le_of_mem_projectionPrefix h hAxis hconv hb hx hxD hOff hp hq]

/-- The suffix ball is the prefix ball for the reversed orientation. -/
theorem exists_projectionSuffix_ball (h : TreeMetric X)
    {S : Set X} {u w : X} {b x : ℝ} (hS : IsCompact S)
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hxD : x ≤ dist u w)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b) :
    ∃ c ∈ S, projectionSuffix h S u w x ⊆ closedBall c ((dist u w - x + b) / 2) := by
  rw [projectionSuffix_eq_reversePrefix]
  have hAxis' : segment w u ⊆ S := by rwa [segment_comm]
  have hOff' : RealTree.lengthMeasure X (S \ segment w u) ≤ ENNReal.ofReal b := by
    rwa [segment_comm]
  exact exists_projectionPrefix_ball h hS hAxis' hconv hb (sub_nonneg.mpr hxD)
    (by linarith [dist_comm u w]) hOff'

omit [CompactSpace X] [BorelSpace X] in
private theorem toReal_le_price_of_subset_ball (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) {P : Set X} {c : X} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hP : P ⊆ closedBall c r) : (σ P).toReal ≤ M r :=
  (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono hP)).trans (hprice c r hr)

omit [CompactSpace X] [BorelSpace X] in
/-- The margin at the root lets a prefix ball also capture nearby mass
outside the prefix. -/
theorem add_mass_le_price_of_margin (σ : Measure X) [IsFiniteMeasure σ]
    {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) {P E : Set X} {c v : X} {r a : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hP : P ⊆ closedBall c r)
    (hE : MeasurableSet E) (hdisj : Disjoint P E)
    (hmargin : dist c v + a ≤ r) (hnear : ∀ x ∈ E, dist v x ≤ a) :
    (σ P).toReal + (σ E).toReal ≤ M r := by
  have hcov : P ∪ E ⊆ closedBall c r := by
    rintro x (hx | hx)
    · exact hP hx
    · apply mem_closedBall.mpr
      linarith [dist_triangle c v x, dist_comm x c, hnear x hx]
  have h := toReal_le_price_of_subset_ball σ hprice hr hcov
  have hadd := measure_union (μ := σ) hdisj hE
  rwa [hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h

omit [BorelSpace X] in
theorem mass_le_projectionPrefix_add_suffix (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ] (S : Set X) (u w : X) (x : ℝ) :
    (σ S).toReal ≤
      (σ (projectionPrefix h S u w x)).toReal + (σ (projectionSuffix h S u w x)).toReal := by
  let P := projectionPrefix h S u w x
  let Q := projectionSuffix h S u w x
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top σ P, measure_ne_top σ Q⟩)
    (measure_union_le (μ := σ) P Q)
  rw [ENNReal.toReal_add (measure_ne_top σ P) (measure_ne_top σ Q)] at hle
  have hU : P ∪ Q = S := projectionPrefix_union_suffix h S u w x
  rwa [hU] at hle

/-- The prefix and suffix covers give the nonnegative defect and its
lower bound by the difference between the prefix price and its mass. -/
theorem projection_defect_nonneg (h : TreeMetric X)
    {S : Set X} {u w : X} {b x : ℝ} (hS : IsCompact S)
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : x ∈ Ioo b (dist u w - b)) (hD : dist u w ≤ 2)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ}
    (hprice : ClosedBallPrice σ M) (hM : Monotone M) :
    max 0 (M (x / 2) - (σ (projectionPrefix h S u w x)).toReal) ≤
      M ((x + b) / 2) + M ((dist u w - x + b) / 2) - (σ S).toReal := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxD : x ≤ dist u w := by linarith [hx.2]
  obtain ⟨c₁, _, hc₁⟩ := exists_projectionPrefix_ball h hS hAxis hconv hb hx0 hxD hOff
  obtain ⟨c₂, _, hc₂⟩ := exists_projectionSuffix_ball h hS hAxis hconv hb hx0 hxD hOff
  have hp := toReal_le_price_of_subset_ball σ hprice
    (show (x + b) / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩) hc₁
  have hq := toReal_le_price_of_subset_ball σ hprice
    (show (dist u w - x + b) / 2 ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [hx.2], by linarith [hx.1]⟩) hc₂
  have hsum := mass_le_projectionPrefix_add_suffix h σ S u w x
  apply max_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  have hm := hM (show x / 2 ≤ (x + b) / 2 by linarith)
  linarith

/-- If the root projects well inside the prefix, the two complementary
ball prices account for the original mass and the extra near-arc mass. -/
theorem projection_defect_ge_near_mass_of_margin (h : TreeMetric X)
    {S E : Set X} {u w v : X} {b x a : ℝ} (hS : IsCompact S)
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx : x ∈ Ioo b (dist u w - b)) (hD : dist u w ≤ 2)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hv : dist v (arcProjection h u w v) ≤ b)
    (ha : a ≤ min (dist u (arcProjection h u w v))
      (x - dist u (arcProjection h u w v)) - b)
    (hnear : ∀ p ∈ E, dist v p ≤ a) (hE : MeasurableSet E) (hdisj : Disjoint S E)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) :
    (σ E).toReal ≤ M ((x + b) / 2) + M ((dist u w - x + b) / 2) - (σ S).toReal := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxD : x ≤ dist u w := by linarith [hx.2]
  obtain ⟨z, hz, huz, _⟩ := exists_point_on_segment_at_dist h (a := u) (b := w) hx0 hxD
  obtain ⟨c₁, _, hc₁⟩ := exists_projectionPrefix_ball h hS hAxis hconv hb hx0 hxD hOff
  obtain ⟨c₂, _, hc₂⟩ := exists_projectionSuffix_ball h hS hAxis hconv hb hx0 hxD hOff
  have hu := RealTree.left_mem_segment u w
  have hPu := projectionPrefix_arc_point h (x := x) hu (hAxis hu) (by
    rw [dist_self]
    exact hx0)
  have hPz := projectionPrefix_arc_point h (x := x) hz (hAxis hz) huz.le
  have hcu := mem_closedBall.mp (hc₁ hPu)
  have hcz := mem_closedBall.mp (hc₁ hPz)
  have hcu' : dist c₁ u ≤ (dist u z + b) / 2 := by
    rw [dist_comm c₁ u, huz]
    exact hcu
  have hcz' : dist c₁ z ≤ (dist u z + b) / 2 := by
    rw [dist_comm c₁ z, huz]
    exact hcz
  have hm := prefix_ball_margin h hz hcu' hcz' hv
  have hmargin : dist c₁ v + a ≤ (x + b) / 2 := by
    rw [huz] at hm
    linarith
  have hp := add_mass_le_price_of_margin σ hprice
    (show (x + b) / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    hc₁ hE (hdisj.mono_left fun _ hp => hp.1) hmargin hnear
  have hq := toReal_le_price_of_subset_ball σ hprice
    (show (dist u w - x + b) / 2 ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [hx.2], by linarith [hx.1]⟩) hc₂
  linarith [mass_le_projectionPrefix_add_suffix h σ S u w x]

/-- Adding near-arc mass at a point of the prefix increases its width by at
most `h₀`, provided the near-arc points are within `h₀ - b` of that point. -/
theorem price_shift_of_near_mass (h : TreeMetric X)
    {S E : Set X} {u w v : X} {b x h₀ : ℝ}
    (hAxis : segment u w ⊆ S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hxD : x ≤ dist u w) (hbh : b ≤ h₀) (hhx : h₀ ≤ x)
    (hr : (x + h₀) / 2 ∈ Ioo (0 : ℝ) 1)
    (hOff : RealTree.lengthMeasure X (S \ segment u w) ≤ ENNReal.ofReal b)
    (hv : v ∈ projectionPrefix h S u w x)
    (hnear : ∀ p ∈ E, dist v p ≤ h₀ - b)
    (hE : MeasurableSet E) (hdisj : Disjoint S E)
    (σ : Measure X) [IsFiniteMeasure σ] {M : ℝ → ℝ} (hprice : ClosedBallPrice σ M) :
    (σ (projectionPrefix h S u w x)).toReal + (σ E).toReal ≤ M ((x + h₀) / 2) := by
  let P := projectionPrefix h S u w x
  have hbound (p q : X) (hp : p ∈ P ∪ E) (hq : q ∈ P ∪ E) : dist p q ≤ x + h₀ := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · linarith [dist_le_of_mem_projectionPrefix h hAxis hconv hb hx0 hxD hOff hp hq]
    · linarith [dist_triangle p v q, hnear q hq,
        dist_le_of_mem_projectionPrefix h hAxis hconv hb hx0 hxD hOff hp hv]
    · linarith [dist_triangle p v q, hnear p hp, dist_comm p v,
        dist_le_of_mem_projectionPrefix h hAxis hconv hb hx0 hxD hOff hv hq]
    · linarith [dist_triangle p v q, hnear p hp, hnear q hq, dist_comm p v]
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h (S := P ∪ E)
    ⟨v, Or.inl hv⟩ (fun p hp q hq => hbound p q hp hq)
  have hdis : Disjoint P E := hdisj.mono_left fun _ hp => hp.1
  have hm := toReal_le_price_of_subset_ball σ hprice hr hc
  have hadd := measure_union (μ := σ) hdis hE
  rwa [hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm

end Burning.PriceTranslationGeometry
