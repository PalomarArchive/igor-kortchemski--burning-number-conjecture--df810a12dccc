module

public import Burning.Explicit.TwoBallMargin

public section

namespace Burning.TwoBallMargin

open Set Metric BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Outside the three exceptional intervals, two balls covering the tree can
be placed with margin `ξ` at the root. The closed directions are ordered by
diameter, and the original centres may occur in either order. -/
theorem two_ball_sorted_margin_of_outside_exceptional_intervals
    (h : TreeMetric X) {v a b y₁ y₂ : X} {H₁ H₂ ξ : ℝ} (hξ : 0 < ξ)
    (hH : H₂ ≤ H₁) (hne : openTreeDirection v a ≠ openTreeDirection v b)
    (hy₁ : y₁ ∈ openTreeDirection v a) (hdepth₁ : ξ < dist v y₁)
    (hy₂ : y₂ ∈ openTreeDirection v b) (hdepth₂ : ξ < dist v y₂)
    (c : Fin 2 → X) (r : Fin 2 → ℝ) (hr : r 1 ≤ r 0)
    (hcover : ∀ x, ∃ j, dist (c j) x ≤ r j)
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
    (hnot₁ : r 0 ∉ Ico (H₁ - 2 * ξ) H₁)
    (hnot₂ : r 1 ∉ Ico (H₂ - 2 * ξ) H₂)
    (hnot₁' : r 0 ∉ Ico H₁ (H₁ + ξ)) :
    ∃ c' : Fin 2 → X, (∀ x, ∃ j, dist (c' j) x ≤ r j) ∧
      ∃ j, dist (c' j) v + ξ ≤ r j := by
  by_cases hgood : ∃ j, dist (c j) v + ξ ≤ r j
  · exact ⟨c, hcover, hgood⟩
  have hbad (j : Fin 2) : r j < dist (c j) v + ξ :=
    lt_of_not_ge fun hj => hgood ⟨j, hj⟩
  obtain ⟨j₁, hj₁⟩ := hcover y₁
  obtain ⟨j₂, hj₂⟩ := hcover y₂
  have hc₁ := centre_mem_openTreeDirection h hy₁ hdepth₁.le hj₁ (hbad j₁)
  have hc₂ := centre_mem_openTreeDirection h hy₂ hdepth₂.le hj₂ (hbad j₂)
  have hjne : j₁ ≠ j₂ := by
    intro e
    rw [e] at hc₁
    exact hne ((treeDirection_eq_of_mem h.1 hc₁).trans
      (treeDirection_eq_of_mem h.1 hc₂).symm)
  have hboth (j : Fin 2) : j = j₁ ∨ j = j₂ := by
    omega
  have hunique₁ (j : Fin 2) (hj : c j ∈ openTreeDirection v a) : j = j₁ := by
    refine (hboth j).resolve_right fun e => hne ?_
    rw [e] at hj
    exact (treeDirection_eq_of_mem h.1 hj).trans (treeDirection_eq_of_mem h.1 hc₂).symm
  have hunique₂ (j : Fin 2) (hj : c j ∈ openTreeDirection v b) : j = j₂ := by
    refine (hboth j).resolve_left fun e => hne ?_
    rw [e] at hj
    exact (treeDirection_eq_of_mem h.1 hc₁).trans (treeDirection_eq_of_mem h.1 hj).symm
  have henlarged₁ :=
    closedDirection_subset_enlarged_ball h hξ hy₁ hdepth₁ c r j₁ hcover hbad hunique₁
  have henlarged₂ :=
    closedDirection_subset_enlarged_ball h hξ hy₂ hdepth₂ c r j₂ hcover hbad hunique₂
  have hhalf₁ := halfDiameter_le_enlarged_radius hu₁ hw₁ hdist₁ henlarged₁
  have hhalf₂ := halfDiameter_le_enlarged_radius hu₂ hw₂ hdist₂ henlarged₂
  have hsorted : H₁ ≤ r 0 + 2 * ξ ∧ H₂ ≤ r 1 + 2 * ξ := by
    by_cases hj : j₁ = 0
    · have hje : j₂ = 1 := by omega
      exact ⟨by simpa only [hj] using hhalf₁, by simpa only [hje] using hhalf₂⟩
    · have hje : j₁ = 1 := by omega
      rw [hje] at hhalf₁
      exact ⟨by linarith [hr], hH.trans hhalf₁⟩
  have hfit₁ : H₁ ≤ r 0 := by
    by_contra! hlt
    exact hnot₁ ⟨by linarith [hsorted.1], hlt⟩
  have hfit₂ : H₂ ≤ r 1 := by
    by_contra! hlt
    exact hnot₂ ⟨by linarith [hsorted.2], hlt⟩
  have hmargin₁ : H₁ + ξ ≤ r 0 := by
    by_contra! hlt
    exact hnot₁' ⟨hfit₁, hlt⟩
  have hshallow (x : X) (hx₁ : x ∉ openTreeDirection v a)
      (hx₂ : x ∉ openTreeDirection v b) : dist v x ≤ ξ := by
    by_contra! hxd
    have hxv : x ≠ v := by
      rintro rfl
      rw [dist_self] at hxd
      linarith
    obtain ⟨j, hj⟩ := hcover x
    have hjdir := centre_mem_openTreeDirection h (mem_own_treeDirection hxv) hxd.le hj (hbad j)
    rcases hboth j with e | e
    · rw [e] at hjdir
      have he := (treeDirection_eq_of_mem h.1 hjdir).trans
        (treeDirection_eq_of_mem h.1 hc₁).symm
      exact hx₁ (he ▸ mem_own_treeDirection hxv)
    · rw [e] at hjdir
      have he := (treeDirection_eq_of_mem h.1 hjdir).trans
        (treeDirection_eq_of_mem h.1 hc₂).symm
      exact hx₂ (he ▸ mem_own_treeDirection hxv)
  obtain ⟨m₁, _, _, _, hm₁⟩ := exists_midpoint_cover h hu₁ hw₁
    (fun _ hx _ hy => segment_subset_closedTreeDirection h.1 hx hy) hdiam₁
  obtain ⟨m₂, _, _, _, hm₂⟩ := exists_midpoint_cover h hu₂ hw₂
    (fun _ hx _ hy => segment_subset_closedTreeDirection h.1 hx hy) hdiam₂
  have h₁ (x : X) (hx : x ∈ insert v (openTreeDirection v a)) : dist m₁ x ≤ H₁ := by
    have := mem_closedBall.mp (hm₁ hx)
    rw [hdist₁, dist_comm x m₁] at this
    linarith
  have h₂ (x : X) (hx : x ∈ insert v (openTreeDirection v b)) : dist m₂ x ≤ H₂ := by
    have := mem_closedBall.mp (hm₂ hx)
    rw [hdist₂, dist_comm x m₂] at this
    linarith
  have h₁v : dist m₁ v ≤ H₁ := h₁ _ (mem_insert _ _)
  refine ⟨![m₁, m₂], ?_, ⟨0, ?_⟩⟩
  · intro x
    by_cases hx₁ : x ∈ insert v (openTreeDirection v a)
    · exact ⟨0, (h₁ _ hx₁).trans hfit₁⟩
    by_cases hx₂ : x ∈ insert v (openTreeDirection v b)
    · exact ⟨1, (h₂ _ hx₂).trans hfit₂⟩
    refine ⟨0, ?_⟩
    change dist m₁ x ≤ r 0
    have hx := hshallow x (fun hx => hx₁ (mem_insert_of_mem _ hx))
      (fun hx => hx₂ (mem_insert_of_mem _ hx))
    linarith [dist_triangle m₁ v x]
  · change dist m₁ v + ξ ≤ r 0
    linarith

end Burning.TwoBallMargin
