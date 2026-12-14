module

public import Burning.RigidityTripod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A tree consisting of a single segment has its usual interval parametrization. -/
theorem exists_interval_isometry_of_univ_eq_segment (h : TreeMetric X) {u v : X}
    (huv : (univ : Set X) = segment u v) :
    ∃ e : Icc (0 : ℝ) (dist u v) → X, Isometry e ∧ Function.Surjective e := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  refine ⟨fun t => γ t, isometry_iff_dist_eq.mpr fun s t => ?_, fun x => ?_⟩
  · exact hγ.2.2 _ s.property _ t.property
  · have hx : x ∈ segment u v := huv ▸ mem_univ x
    rw [RealTree.segment_eq_image h.1 hγ] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨⟨t, ht⟩, rfl⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Finite Borel measures on a single segment agree when they agree on all subsegments. -/
theorem measure_eq_of_tight_segments (h : TreeMetric X) (σ μ : Measure X) [IsFiniteMeasure σ]
    {u v : X} (huv : (univ : Set X) = segment u v)
    (htight : ∀ a b : X, σ (segment a b) = μ (segment a b)) : σ = μ := by
  obtain ⟨γ, hγ⟩ := ((treeMetric_iff X).mp h u v).1
  have himage (x : X) : ∃ t ∈ Icc 0 (dist u v), γ t = x := by
    have hx : x ∈ segment u v := huv ▸ mem_univ x
    rwa [RealTree.segment_eq_image h.1 hγ] at hx
  let f (x : X) := dist u x
  have hiso : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    obtain ⟨s, hs, rfl⟩ := himage x
    obtain ⟨t, ht, rfl⟩ := himage y
    change dist (dist u (γ s)) (dist u (γ t)) = dist (γ s) (γ t)
    rw [hγ.dist_left hs, hγ.dist_left ht, hγ.2.2 _ hs _ ht]
    rfl
  have hf : MeasurableEmbedding f := hiso.continuous.measurableEmbedding hiso.injective
  apply hf.map_injective
  apply Measure.ext_of_Iic
  intro a
  rw [hf.map_apply, hf.map_apply]
  by_cases ha : a < 0
  · have hempty : f ⁻¹' Iic a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_le_of_gt ha) (dist_nonneg.trans hx)
    rw [hempty, measure_empty, measure_empty]
  · by_cases hlarge : dist u v ≤ a
    · have hfull : f ⁻¹' Iic a = univ := by
        apply eq_univ_of_forall
        intro x
        obtain ⟨t, ht, rfl⟩ := himage x
        change dist u (γ t) ≤ a
        rw [hγ.dist_left ht]
        exact ht.2.trans hlarge
      rw [hfull, huv, htight]
    · have ha' : a ∈ Icc 0 (dist u v) := ⟨le_of_not_gt ha, le_of_not_ge hlarge⟩
      have hua : dist u (γ a) = a := hγ.dist_left ha'
      have hinit : f ⁻¹' Iic a = segment u (γ a) := by
        ext x
        constructor
        · intro hx
          obtain ⟨t, ht, rfl⟩ := himage x
          change dist u (γ t) ≤ a at hx
          rw [hγ.dist_left ht] at hx
          apply mem_segment_iff.mpr
          rw [hua, hγ.dist_left ht, hγ.2.2 _ ht _ ha', abs_of_nonpos (sub_nonpos.mpr hx)]
          ring
        · intro hx
          change dist u x ≤ a
          have he := mem_segment_iff.mp hx
          rw [hua] at he
          linarith [dist_nonneg (x := x) (y := γ a)]
      rw [hinit, htight]

end Burning
