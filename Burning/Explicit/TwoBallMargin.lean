module

public import Burning.Geometry.Directions
public import Burning.Geometry.TrimmedComponents

public section

namespace Burning.TwoBallMargin

open Set Metric BGW.ContinuumTrees
open RealTree (segment)

variable {X : Type*} [MetricSpace X]

/-- If no covering ball has `ξ` margin at `v`, the centre covering a point of
depth at least `ξ` lies in the same open tree direction. -/
theorem centre_mem_openTreeDirection (h : TreeMetric X) {v a x c : X} {R ξ : ℝ}
    (hx : x ∈ openTreeDirection v a) (hdepth : ξ ≤ dist v x)
    (hcover : dist c x ≤ R) (hmargin : R < dist c v + ξ) :
    c ∈ openTreeDirection v a := by
  have hcv : c ≠ v := by
    intro hcv
    subst c
    rw [dist_self] at hmargin
    linarith
  have hxc : 0 < gromovProduct v x c := by
    rw [gromovProduct_eq]
    linarith [dist_comm c x, dist_comm c v]
  have hge := RealTree.gromovProduct_ge_min h.1 v a c x
  exact lt_of_lt_of_le (lt_min hx hxc) hge

/-- The midpoint of a diameter of any subset of a real tree is the centre of a
ball containing that subset, with radius equal to half the diameter. -/
theorem subset_closedBall_midpoint (h : TreeMetric X) {S : Set X} {u w m : X}
    (hu : u ∈ S) (hw : w ∈ S)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ dist u w)
    (hum : dist u m = dist u w / 2) (hmw : dist m w = dist u w / 2) :
    S ⊆ closedBall m (dist u w / 2) := by
  intro z hz
  have h₄ := h.1 u w z m
  rw [dist_comm w m, hum, hmw] at h₄
  rw [mem_closedBall]
  rcases le_max_iff.mp h₄ with h₄ | h₄
  · linarith [hdiam u hu z hz]
  · linarith [hdiam w hw z hz]

/-- Choose the midpoint of a prescribed diameter and recenter there. -/
theorem exists_midpoint_cover [CompactSpace X] (h : TreeMetric X) {S : Set X} {u w : X}
    (hu : u ∈ S) (hw : w ∈ S) (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ dist u w) :
    ∃ m ∈ S, dist u m = dist u w / 2 ∧ dist m w = dist u w / 2 ∧
      S ⊆ closedBall m (dist u w / 2) := by
  have huw : 0 ≤ dist u w := dist_nonneg
  obtain ⟨m, hm, hum, hmw⟩ := exists_point_on_segment_at_dist h
    (a := u) (b := w) (t := dist u w / 2) (by positivity) (by linarith)
  have hmw' : dist m w = dist u w / 2 := by linarith
  exact ⟨m, hconv u hu w hw hm, hum, hmw',
    subset_closedBall_midpoint h hu hw hdiam hum hmw'⟩

variable [CompactSpace X]

/-- At any positive depth below the height of a direction, there is a point of
that direction at exactly the prescribed depth. -/
theorem exists_openTreeDirection_at_depth (h : TreeMetric X) {v a y : X} {ξ : ℝ}
    (hξ : 0 < ξ) (hy : y ∈ openTreeDirection v a) (hdepth : ξ ≤ dist v y) :
    ∃ q ∈ openTreeDirection v a, dist v q = ξ := by
  obtain ⟨q, hq, hvq, _⟩ := exists_point_on_segment_at_dist h hξ.le hdepth
  have hqv : q ≠ v := by
    intro hqv
    subst q
    rw [dist_self] at hvq
    linarith
  have hyq : q ∈ openTreeDirection v y := by
    change 0 < gromovProduct v y q
    rw [gromovProduct_eq]
    have hseg := RealTree.mem_segment_iff.mp hq
    linarith [dist_pos.mpr hqv, dist_comm v q, dist_comm q y]
  exact ⟨q, mem_treeDirection_trans h.1 hy hyq, hvq⟩

omit [CompactSpace X] in
/-- With no `ξ`-margin at `v`, distinct long directions receive injectively
assigned covering centres. -/
theorem exists_injective_centre_on_long_directions {ι κ : Type*}
    (h : TreeMetric X) (v : X) (a : ι → X) (long : Finset ι) {ξ : ℝ}
    (hne : ∀ i ∈ long, ∀ j ∈ long, i ≠ j →
      openTreeDirection v (a i) ≠ openTreeDirection v (a j))
    (hlong : ∀ i ∈ long, ∃ x ∈ openTreeDirection v (a i), ξ < dist v x)
    (c : κ → X) (r : κ → ℝ)
    (hcover : ∀ x, ∃ j, dist (c j) x ≤ r j)
    (hmargin : ∀ j, r j < dist (c j) v + ξ) :
    ∃ f : {i // i ∈ long} → κ, Function.Injective f ∧
      ∀ i : {i // i ∈ long}, c (f i) ∈ openTreeDirection v (a (i : ι)) := by
  classical
  choose x hx hxd using fun i : {i // i ∈ long} => hlong i i.property
  choose f hf using fun i => hcover (x i)
  have hfc (i : {i // i ∈ long}) : c (f i) ∈ openTreeDirection v (a (i : ι)) := by
    exact centre_mem_openTreeDirection h (hx i) (hxd i).le (hf i) (hmargin (f i))
  refine ⟨f, ?_, hfc⟩
  intro i j hfij
  apply Subtype.ext
  by_contra hij
  apply hne i i.property j j.property hij
  exact (treeDirection_eq_of_mem h.1 (hfc i)).trans
    (treeDirection_eq_of_mem h.1 (hfij ▸ hfc j)).symm

/-- If only one centre lies in a long direction, enlarging its radius by `2ξ`
covers the entire closed direction. -/
theorem closedDirection_subset_enlarged_ball {κ : Type*}
    (h : TreeMetric X) {v a y : X} {ξ : ℝ} (hξ : 0 < ξ)
    (hy : y ∈ openTreeDirection v a) (hdepth : ξ < dist v y)
    (c : κ → X) (r : κ → ℝ) (j : κ)
    (hcover : ∀ x, ∃ k, dist (c k) x ≤ r k)
    (hmargin : ∀ k, r k < dist (c k) v + ξ)
    (hunique : ∀ k, c k ∈ openTreeDirection v a → k = j) :
    insert v (openTreeDirection v a) ⊆ closedBall (c j) (r j + 2 * ξ) := by
  obtain ⟨q, hq, hvq⟩ := exists_openTreeDirection_at_depth h hξ hy hdepth.le
  obtain ⟨k, hk⟩ := hcover q
  have hkc : c k ∈ openTreeDirection v a :=
    centre_mem_openTreeDirection h hq hvq.ge hk (hmargin k)
  have hkj : k = j := hunique k hkc
  subst k
  intro x hx
  rw [mem_closedBall]
  rcases hx with hx | hx
  · have hxv : x = v := hx
    subst x
    calc
      dist v (c j) = dist (c j) v := dist_comm _ _
      _ ≤ dist (c j) q + dist q v := dist_triangle _ _ _
      _ ≤ r j + 2 * ξ := by rw [dist_comm q v, hvq]; linarith
  · by_cases hxdeep : ξ ≤ dist v x
    · obtain ⟨k, hk⟩ := hcover x
      have hkc : c k ∈ openTreeDirection v a :=
        centre_mem_openTreeDirection h hx hxdeep hk (hmargin k)
      have hkj : k = j := hunique k hkc
      subst k
      rw [dist_comm x (c j)]
      linarith
    · calc
        dist x (c j) ≤ dist x q + dist q (c j) := dist_triangle _ _ _
        _ ≤ dist x v + dist v q + dist q (c j) := by
          gcongr
          exact dist_triangle _ _ _
        _ ≤ r j + 2 * ξ := by
          have hk' : dist q (c j) ≤ r j := by simpa only [dist_comm] using hk
          have hx' : dist x v < ξ := by
            simpa only [dist_comm] using (lt_of_not_ge hxdeep : dist v x < ξ)
          rw [hvq]
          linarith

omit [CompactSpace X] in
/-- Closing a direction with an enlarged ball forces its half-diameter to be
at most the enlarged radius. -/
theorem halfDiameter_le_enlarged_radius {D : Set X} {u w c : X} {R H ξ : ℝ}
    (hu : u ∈ D) (hw : w ∈ D) (hdist : dist u w = 2 * H)
    (hcover : D ⊆ closedBall c (R + 2 * ξ)) : H ≤ R + 2 * ξ := by
  have hu' := mem_closedBall.mp (hcover hu)
  have hw' := mem_closedBall.mp (hcover hw)
  have htriangle := dist_triangle u c w
  rw [dist_comm c w] at htriangle
  linarith

/-- Recenter a closed direction at its diameter midpoint when its old radius
avoids the first exceptional interval. -/
theorem exists_recentered_direction_of_not_mem_interval
    (h : TreeMetric X) {v a u w : X} {R H ξ : ℝ}
    (hu : u ∈ insert v (openTreeDirection v a))
    (hw : w ∈ insert v (openTreeDirection v a))
    (hdist : dist u w = 2 * H)
    (hdiam : ∀ x ∈ insert v (openTreeDirection v a),
      ∀ y ∈ insert v (openTreeDirection v a), dist x y ≤ dist u w)
    {c : X} (henlarged : insert v (openTreeDirection v a) ⊆ closedBall c (R + 2 * ξ))
    (hexceptional : ¬R ∈ Ico (H - 2 * ξ) H) :
    ∃ m ∈ insert v (openTreeDirection v a),
      insert v (openTreeDirection v a) ⊆ closedBall m H ∧
      insert v (openTreeDirection v a) ⊆ closedBall m R := by
  have hdiamRadius := halfDiameter_le_enlarged_radius hu hw hdist henlarged
  have hlow : H - 2 * ξ ≤ R := by linarith
  have hHR : H ≤ R := by
    by_contra! hlt
    exact hexceptional ⟨hlow, hlt⟩
  obtain ⟨m, hm, hum, hmw, hmc⟩ := exists_midpoint_cover h hu hw
    (fun x hx y hy => segment_subset_closedTreeDirection h.1 hx hy) hdiam
  have hhalf : dist u w / 2 = H := by rw [hdist]; ring
  rw [hhalf] at hmc
  exact ⟨m, hm, hmc, fun x hx =>
    mem_closedBall.mpr ((mem_closedBall.mp (hmc hx)).trans hHR)⟩

/-- The two exceptional intervals for an enlarged two-ball cover. -/
def ExceptionalIntervals (R H ξ : ℝ) : Prop :=
  R ∈ Ico (H - 2 * ξ) H ∨ R ∈ Ico H (H + ξ)

/-- Diameter-midpoint recentering outside the exceptional intervals gives a
`ξ`-margin at the root and also absorbs every remaining shallow direction. -/
theorem recenter_two_directions_outside_exceptional_intervals
    (h : TreeMetric X) {v a b : X} {R₁ R₂ H₁ H₂ ξ : ℝ} (_hξ : 0 < ξ)
    (_hR : R₂ ≤ R₁) (_hH : H₂ ≤ H₁)
    {u₁ w₁ u₂ w₂ : X}
    (hu₁ : u₁ ∈ insert v (openTreeDirection v a))
    (hw₁ : w₁ ∈ insert v (openTreeDirection v a))
    (hu₂ : u₂ ∈ insert v (openTreeDirection v b))
    (hw₂ : w₂ ∈ insert v (openTreeDirection v b))
    (hdist₁ : dist u₁ w₁ = 2 * H₁) (hdist₂ : dist u₂ w₂ = 2 * H₂)

    (hdiam₁ : ∀ x ∈ insert v (openTreeDirection v a),
      ∀ y ∈ insert v (openTreeDirection v a), dist x y ≤ dist u₁ w₁)
    (hdiam₂ : ∀ x ∈ insert v (openTreeDirection v b),
      ∀ y ∈ insert v (openTreeDirection v b), dist x y ≤ dist u₂ w₂)
    {c₁ c₂ : X}
    (henlarged₁ : insert v (openTreeDirection v a) ⊆ closedBall c₁ (R₁ + 2 * ξ))
    (henlarged₂ : insert v (openTreeDirection v b) ⊆ closedBall c₂ (R₂ + 2 * ξ))
    (hexceptional₁ : ¬R₁ ∈ Ico (H₁ - 2 * ξ) H₁)
    (hexceptional₂ : ¬R₂ ∈ Ico (H₂ - 2 * ξ) H₂)
    (hexceptional₁' : ¬R₁ ∈ Ico H₁ (H₁ + ξ))
    (T : Set X) (hT : ∀ x ∈ T, dist v x ≤ ξ) :
    ∃ m₁ ∈ insert v (openTreeDirection v a),
      ∃ m₂ ∈ insert v (openTreeDirection v b),
        dist m₁ v + ξ ≤ R₁ ∧
        insert v (openTreeDirection v a) ∪ insert v (openTreeDirection v b) ∪ T ⊆
          closedBall m₁ R₁ ∪ closedBall m₂ R₂ := by
  obtain ⟨m₁, hm₁, hmc₁H, hmc₁⟩ := exists_recentered_direction_of_not_mem_interval
    h hu₁ hw₁ hdist₁ hdiam₁ henlarged₁ hexceptional₁
  obtain ⟨m₂, hm₂, _, hmc₂⟩ := exists_recentered_direction_of_not_mem_interval
    h hu₂ hw₂ hdist₂ hdiam₂ henlarged₂ hexceptional₂
  have hlow₁ : H₁ - 2 * ξ ≤ R₁ := by
    have hdiamRadius := halfDiameter_le_enlarged_radius hu₁ hw₁ hdist₁ henlarged₁
    linarith
  have hmargin : H₁ + ξ ≤ R₁ := by
    have hH₁R : H₁ ≤ R₁ := by
      by_contra! hlt
      exact hexceptional₁ ⟨hlow₁, hlt⟩
    by_contra! hlt
    exact hexceptional₁' ⟨hH₁R, hlt⟩
  have hv : v ∈ insert v (openTreeDirection v a) := mem_insert _ _
  have hm₁v : dist m₁ v ≤ H₁ := by simpa only [mem_closedBall, dist_comm] using hmc₁H hv
  refine ⟨m₁, hm₁, m₂, hm₂, by linarith, ?_⟩
  rintro x (hx | hx)
  · rcases hx with hx | hx
    · exact Or.inl (hmc₁ hx)
    · exact Or.inr (hmc₂ hx)
  · apply Or.inl
    rw [mem_closedBall]
    calc
      dist x m₁ ≤ dist x v + dist v m₁ := dist_triangle _ _ _
      _ ≤ ξ + H₁ := add_le_add (by simpa only [dist_comm] using hT x hx)
        (by simpa only [dist_comm] using hm₁v)
      _ ≤ R₁ := by linarith


/-- The oriented two-ball form of the placement improvement. With no `ξ`-margin
at the root, each long direction has its own centre. Outside the exceptional
intervals, midpoint recentering produces the desired margin without changing
the radii. -/
theorem two_ball_margin_of_outside_exceptional_intervals
    (h : TreeMetric X) {v a b y₁ y₂ : X} {R₁ R₂ H₁ H₂ ξ : ℝ} (hξ : 0 < ξ)
    (hR : R₂ ≤ R₁) (hH : H₂ ≤ H₁)
    (hne : openTreeDirection v a ≠ openTreeDirection v b)
    (hy₁ : y₁ ∈ openTreeDirection v a) (hdepth₁ : ξ < dist v y₁)
    (hy₂ : y₂ ∈ openTreeDirection v b) (hdepth₂ : ξ < dist v y₂)
    (c : Fin 2 → X) (r : Fin 2 → ℝ)
    (hr₁ : r 0 = R₁) (hr₂ : r 1 = R₂)
    (hc₁ : c 0 ∈ openTreeDirection v a) (hc₂ : c 1 ∈ openTreeDirection v b)
    (hcover : ∀ x, ∃ j, dist (c j) x ≤ r j)
    (hmargin : ∀ j, r j < dist (c j) v + ξ)
    {u₁ w₁ u₂ w₂ : X}
    (hu₁ : u₁ ∈ insert v (openTreeDirection v a))
    (hw₁ : w₁ ∈ insert v (openTreeDirection v a))
    (hu₂ : u₂ ∈ insert v (openTreeDirection v b))
    (hw₂ : w₂ ∈ insert v (openTreeDirection v b))
    (hdist₁ : dist u₁ w₁ = 2 * H₁) (hdist₂ : dist u₂ w₂ = 2 * H₂)
    (hdiam₁ : ∀ x ∈ insert v (openTreeDirection v a),
      ∀ y ∈ insert v (openTreeDirection v a), dist x y ≤ dist u₁ w₁)
    (hdiam₂ : ∀ x ∈ insert v (openTreeDirection v b),
      ∀ y ∈ insert v (openTreeDirection v b), dist x y ≤ dist u₂ w₂)
    (hexceptional₁ : ¬R₁ ∈ Ico (H₁ - 2 * ξ) H₁)
    (hexceptional₂ : ¬R₂ ∈ Ico (H₂ - 2 * ξ) H₂)
    (hexceptional₁' : ¬R₁ ∈ Ico H₁ (H₁ + ξ))
    (T : Set X) (hT : ∀ x ∈ T, dist v x ≤ ξ) :
    ∃ m₁ ∈ insert v (openTreeDirection v a),
      ∃ m₂ ∈ insert v (openTreeDirection v b),
        dist m₁ v + ξ ≤ R₁ ∧
        insert v (openTreeDirection v a) ∪ insert v (openTreeDirection v b) ∪ T ⊆
          closedBall m₁ R₁ ∪ closedBall m₂ R₂ := by
  have hunique₁ : ∀ j, c j ∈ openTreeDirection v a → j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · exfalso
      apply hne
      exact (treeDirection_eq_of_mem h.1 hj).trans
        (treeDirection_eq_of_mem h.1 hc₂).symm
  have hunique₂ : ∀ j, c j ∈ openTreeDirection v b → j = 1 := by
    intro j hj
    fin_cases j
    · exfalso
      apply hne
      exact (treeDirection_eq_of_mem h.1 hc₁).trans
        (treeDirection_eq_of_mem h.1 hj).symm
    · rfl
  have henlarged₁ := closedDirection_subset_enlarged_ball h hξ hy₁ hdepth₁
    c r 0 hcover hmargin hunique₁
  have henlarged₂ := closedDirection_subset_enlarged_ball h hξ hy₂ hdepth₂
    c r 1 hcover hmargin hunique₂
  rw [hr₁] at henlarged₁
  rw [hr₂] at henlarged₂
  exact recenter_two_directions_outside_exceptional_intervals h hξ hR hH
    hu₁ hw₁ hu₂ hw₂ hdist₁ hdist₂ hdiam₁ hdiam₂ henlarged₁ henlarged₂
    hexceptional₁ hexceptional₂ hexceptional₁' T hT

end Burning.TwoBallMargin
