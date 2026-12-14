module

public import Burning.Geometry.TrimmedComponents
public import Burning.Geometry.Directions
public import Burning.RigidityMass

public section

namespace Burning

open Set Metric BGW.ContinuumTrees
open RealTree (segment mem_segment_iff)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- Either a diameter segment is the whole tree, or it has a graft at an interior
point and gives three distinct arms of a common positive length less than one. -/
theorem interval_or_equal_tripod (h : TreeMetric X) :
    (∃ u v : X, (univ : Set X) = segment u v) ∨
    ∃ (o a b c : X) (r : ℝ), 0 < r ∧ r < 1 ∧
      dist o a = r ∧ dist o b = r ∧ dist o c = r ∧
      openTreeDirection o a ≠ openTreeDirection o b ∧
      openTreeDirection o b ≠ openTreeDirection o c ∧
      openTreeDirection o a ≠ openTreeDirection o c := by
  obtain ⟨⟨u, v⟩, _, hd⟩ := (isCompact_univ : IsCompact (univ : Set (X × X))).exists_isMaxOn
    univ_nonempty (continuous_fst.dist continuous_snd).continuousOn
  have hmax (x y : X) : dist x y ≤ dist u v := isMaxOn_univ_iff.mp hd (x, y)
  by_cases hwhole : (univ : Set X) = segment u v
  · exact Or.inl ⟨u, v, hwhole⟩
  · right
    obtain ⟨z, hz⟩ : ∃ z, z ∉ segment u v := by
      by_contra! hno
      exact hwhole (eq_univ_of_forall hno).symm
    have hne : (segment u v).Nonempty := ⟨u, RealTree.left_mem_segment _ _⟩
    have hconv : ∀ a ∈ segment u v, ∀ b ∈ segment u v, segment a b ⊆ segment u v :=
      fun _ ha _ hb => segment_closed_under_segments h.1 ha hb
    obtain ⟨p, ⟨hp, hproj⟩, _⟩ := exists_unique_gate h (compact_metricSegment h u v) hne hconv z
    have hpu := hproj u (RealTree.left_mem_segment _ _)
    have hpv := hproj v (RealTree.right_mem_segment _ _)
    have hzp : z ≠ p := fun e => hz (e.symm ▸ hp)
    have hpz0 : 0 < dist p z := dist_pos.mpr hzp.symm
    have hpdu : 0 < dist p u := by
      by_contra! hh
      have he := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
      rw [he] at hpv
      have hzu : 0 < dist z u := he ▸ dist_pos.mpr hzp
      linarith [hmax z v]
    have hpdv : 0 < dist p v := by
      by_contra! hh
      have he := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
      rw [he, dist_comm v u] at hpu
      have hzv : 0 < dist z v := he ▸ dist_pos.mpr hzp
      linarith [hmax z u]
    have dir_ne {x y : X} (hx : x ≠ p) (hzero : gromovProduct p x y = 0) :
        openTreeDirection p x ≠ openTreeDirection p y := by
      intro he
      have hm : x ∈ openTreeDirection p y := he ▸ mem_own_treeDirection hx
      change 0 < gromovProduct p y x at hm
      rw [gromovProduct_comm p y x, hzero] at hm
      exact (lt_irrefl _ hm)
    have hduv : openTreeDirection p u ≠ openTreeDirection p v := by
      apply dir_ne (dist_pos.mp hpdu).symm
      have hp' := mem_segment_iff.mp hp
      rw [gromovProduct_eq, dist_comm p u]
      linarith
    have hdvz : openTreeDirection p v ≠ openTreeDirection p z := by
      apply dir_ne (dist_pos.mp hpdv).symm
      rw [gromovProduct_eq, dist_comm v z, dist_comm p z]
      linarith
    have hduz : openTreeDirection p u ≠ openTreeDirection p z := by
      apply dir_ne (dist_pos.mp hpdu).symm
      rw [gromovProduct_eq, dist_comm u z, dist_comm p z]
      linarith
    let m := min 1 (min (dist p u) (min (dist p v) (dist p z)))
    let r := m / 2
    have hm : 0 < m := lt_min zero_lt_one (lt_min hpdu (lt_min hpdv hpz0))
    have hr : 0 < r := half_pos hm
    have hrm : r ≤ m := by dsimp [r]; linarith
    have hr₁ : r < 1 := by
      have h := min_le_left (1 : ℝ) (min (dist p u) (min (dist p v) (dist p z)))
      change m ≤ 1 at h
      dsimp [r]
      linarith
    have hsmall : m ≤ min (dist p u) (min (dist p v) (dist p z)) := min_le_right _ _
    have hru : r ≤ dist p u := hrm.trans (hsmall.trans (min_le_left _ _))
    have hrv : r ≤ dist p v := hrm.trans (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hrz : r ≤ dist p z := hrm.trans (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have arm (w : X) (hw : r ≤ dist p w) :
        ∃ a : X, dist p a = r ∧ openTreeDirection p a = openTreeDirection p w := by
      obtain ⟨a, _, hpa, haw⟩ := exists_point_on_segment_at_dist h hr.le hw
      refine ⟨a, hpa, (treeDirection_eq_of_mem h.1 ?_).symm⟩
      change 0 < gromovProduct p w a
      rw [gromovProduct_eq, dist_comm w a, hpa, haw]
      linarith
    obtain ⟨a, ha, heqa⟩ := arm u hru
    obtain ⟨b, hb, heqb⟩ := arm v hrv
    obtain ⟨c, hc, heqc⟩ := arm z hrz
    exact ⟨p, a, b, c, r, hr, hr₁, ha, hb, hc, by simpa [heqa, heqb] using hduv,
      by simpa [heqb, heqc] using hdvz, by simpa [heqa, heqc] using hduz⟩

end Burning
