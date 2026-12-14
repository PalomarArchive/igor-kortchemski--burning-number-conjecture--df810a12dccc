module

public import Burning.Explicit.CoreArcGeometry
import Burning.Geometry.BranchCounts

public section

namespace Burning.CoreArcGeometry

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment segment_comm mem_segment_iff)

variable {X ι : Type*} [MetricSpace X]

/-- The interior of an arc, with its two endpoints removed. -/
def openArc (v w : X) : Set X := segment v w \ ({v, w} : Set X)

theorem mem_openArc {v w x : X} :
    x ∈ openArc v w ↔ x ∈ segment v w ∧ x ≠ v ∧ x ≠ w := by
  simp [openArc]

variable [CompactSpace X]

/-- Project onto the closed arc joining `v` and `w`. -/
noncomputable def arcProjection (h : TreeMetric X) (v w : X) (x : X) : X :=
  treeProjection h (compact_metricSegment h v w) ⟨v, RealTree.left_mem_segment v w⟩
    (fun _ hp _ hq => segment_subset_of_endpoints_in_segment h hp hq) x

theorem arcProjection_mem (h : TreeMetric X) (v w x : X) :
    arcProjection h v w x ∈ segment v w :=
  treeProjection_mem h (compact_metricSegment h v w) ⟨v, RealTree.left_mem_segment v w⟩
    (fun _ hp _ hq => segment_subset_of_endpoints_in_segment h hp hq) x

theorem arcProjection_dist (h : TreeMetric X) {v w x q : X} (hq : q ∈ segment v w) :
    dist x q = dist x (arcProjection h v w x) + dist (arcProjection h v w x) q :=
  dist_eq_dist_treeProjection_add_dist h (compact_metricSegment h v w)
    ⟨v, RealTree.left_mem_segment v w⟩
    (fun _ hp _ hq => segment_subset_of_endpoints_in_segment h hp hq) hq

theorem arcProjection_eq_self (h : TreeMetric X) {v w x : X} (hx : x ∈ segment v w) :
    arcProjection h v w x = x := by
  have hd := arcProjection_dist h (x := x) hx
  rw [dist_self] at hd
  exact dist_eq_zero.mp (by linarith [dist_comm x (arcProjection h v w x)])

theorem arcProjection_swap (h : TreeMetric X) (v w x : X) :
    arcProjection h w v x = arcProjection h v w x := by
  refine (exists_unique_gate h (compact_metricSegment h v w)
    ⟨v, RealTree.left_mem_segment v w⟩
    (fun _ hp _ hq => segment_subset_of_endpoints_in_segment h hp hq) x).unique ?_ ?_
  · refine ⟨?_, fun q hq => ?_⟩
    · rw [segment_comm v w]
      exact arcProjection_mem h w v x
    · rw [segment_comm v w] at hq
      exact arcProjection_dist h hq
  · exact ⟨arcProjection_mem h v w x, fun _ hq => arcProjection_dist h hq⟩

/-- The left endpoint fibre is the complement of the direction
from the left endpoint towards the right endpoint. -/
theorem arcProjection_eq_left_iff (h : TreeMetric X) (v w x : X) :
    arcProjection h v w x = v ↔ x ∉ openTreeDirection v w := by
  constructor
  · intro hproj hx
    have hd := arcProjection_dist h (x := x) (RealTree.right_mem_segment v w)
    rw [hproj] at hd
    change 0 < gromovProduct v w x at hx
    rw [gromovProduct_eq] at hx
    linarith [dist_comm w x, dist_comm v x]
  · intro hx
    refine (exists_unique_gate h (compact_metricSegment h v w)
      ⟨v, RealTree.left_mem_segment v w⟩
      (fun _ hp _ hq => segment_subset_of_endpoints_in_segment h hp hq) x).unique
      ⟨arcProjection_mem h v w x, fun _ hq => arcProjection_dist h hq⟩
      ⟨RealTree.left_mem_segment v w, ?_⟩
    intro q hq
    by_cases hqv : q = v
    · simp [hqv]
    have hxq : x ∉ openTreeDirection v q := by
      rw [← openTreeDirection_eq_of_mem_segment h.1 hq hqv]
      exact hx
    change ¬0 < gromovProduct v q x at hxq
    have hprod : gromovProduct v q x = 0 :=
      le_antisymm (le_of_not_gt hxq) (gromovProduct_nonneg _ _ _)
    rw [gromovProduct_eq] at hprod
    linarith [dist_comm q x, dist_comm v x]

theorem arcProjection_eq_right_iff (h : TreeMetric X) (v w x : X) :
    arcProjection h v w x = w ↔ x ∉ openTreeDirection w v := by
  rw [← arcProjection_swap h v w x, arcProjection_eq_left_iff]

/-- Inside the ambient subtree, the endpoint cell used in the length
and mass estimates is exactly the corresponding projection fibre. -/
theorem compl_treeDirection_eq_arcProjection_fibre (h : TreeMetric X)
    (S : Set X) (v w : X) :
    S \ treeDirection S v w = S ∩ arcProjection h v w ⁻¹' ({v} : Set X) := by
  ext x
  by_cases hx : x ∈ S
  · simp [treeDirection, hx, arcProjection_eq_left_iff h, openTreeDirection]
  · simp [hx]

variable [MeasurableSpace X] [BorelSpace X]

namespace FiniteArcGraftData

variable [Fintype ι] {S : Set X} {v w : X} (d : FiniteArcGraftData S (segment v w) ι)

/-- The projection recorded by the graft decomposition agrees with metric
projection on every point of the represented subtree. -/
theorem projection_eq_arcProjection (h : TreeMetric X) {x : X} (hx : x ∈ S) :
    d.projection x = arcProjection h v w x := by
  rw [d.cover] at hx
  rcases hx with hx | hx
  · exact (d.projection_eq_self x hx).trans (arcProjection_eq_self h hx).symm
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hπ := arcProjection_mem h v w x
    have hπsegment : arcProjection h v w x ∈ segment x (d.base i) :=
      mem_segment_iff.mpr (arcProjection_dist h (d.base_mem_arc i)).symm
    have hmem : arcProjection h v w x ∈ segment v w ∩ d.graft i :=
      ⟨hπ, d.graft_segment_closed i x hi _ (d.base_mem_graft i) hπsegment⟩
    rw [d.graft_axis i] at hmem
    exact (d.projection_graft i x hi).trans (mem_singleton_iff.mp hmem).symm

/-- Indices of grafts based strictly inside the arc. -/
noncomputable def interiorIndices : Finset ι := by
  classical
  exact Finset.univ.filter fun i => d.base i ≠ v ∧ d.base i ≠ w

omit [CompactSpace X] in
theorem mem_interiorIndices {i : ι} :
    i ∈ d.interiorIndices ↔ d.base i ≠ v ∧ d.base i ≠ w := by
  classical
  simp [interiorIndices]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The two endpoint cells are disjoint when the arc has distinct endpoints. -/
theorem disjoint_endpointCells (h : TreeMetric X) (hvw : v ≠ w) :
    Disjoint (S \ treeDirection S v w) (S \ treeDirection S w v) := by
  rw [compl_treeDirection_eq_arcProjection_fibre h S v w,
    compl_treeDirection_eq_arcProjection_fibre h S w v]
  refine disjoint_left.mpr fun x hx hy => hvw ?_
  have hxv : arcProjection h v w x = v := mem_singleton_iff.mp hx.2
  have hxw : arcProjection h w v x = w := mem_singleton_iff.mp hy.2
  exact hxv.symm.trans ((arcProjection_swap h v w x).symm.trans hxw)

/-- Removing the endpoint cells leaves the open arc and precisely the
open grafts whose bases are in its interior. -/
theorem interior_decomposition (h : TreeMetric X) :
    treeDirection S v w ∩ treeDirection S w v =
      openArc v w ∪ ⋃ i ∈ d.interiorIndices, d.openBranch i := by
  classical
  have hleft {x : X} (hx : x ∈ S) :
      d.projection x ≠ v ↔ x ∈ openTreeDirection v w := by
    rw [d.projection_eq_arcProjection h hx]
    exact (not_congr (arcProjection_eq_left_iff h v w x)).trans not_not
  have hright {x : X} (hx : x ∈ S) :
      d.projection x ≠ w ↔ x ∈ openTreeDirection w v := by
    rw [d.projection_eq_arcProjection h hx]
    exact (not_congr (arcProjection_eq_right_iff h v w x)).trans not_not
  ext x
  constructor
  · rintro ⟨⟨hxS, hxv⟩, ⟨_, hxw⟩⟩
    have hv := (hleft hxS).mpr hxv
    have hw := (hright hxS).mpr hxw
    rw [d.cover] at hxS
    rcases hxS with hx | hx
    · rw [d.projection_eq_self x hx] at hv hw
      exact Or.inl (mem_openArc.mpr ⟨hx, hv, hw⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [d.projection_graft i x hi] at hv hw
      by_cases hxb : x = d.base i
      · exact Or.inl (mem_openArc.mpr ⟨hxb.symm ▸ d.base_mem_arc i, hxb.symm ▸ hv,
          hxb.symm ▸ hw⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
          ⟨d.mem_interiorIndices.mpr ⟨hv, hw⟩, hi, fun hx => hxb (mem_singleton_iff.mp hx)⟩⟩)
  · intro hx
    have aux (hxS : x ∈ S) (hxv : d.projection x ≠ v) (hxw : d.projection x ≠ w) :
        x ∈ treeDirection S v w ∩ treeDirection S w v :=
      ⟨⟨hxS, (hleft hxS).mp hxv⟩, ⟨hxS, (hright hxS).mp hxw⟩⟩
    rcases hx with hx | hx
    · obtain ⟨ha, hxv, hxw⟩ := mem_openArc.mp hx
      have hxS : x ∈ S := by
        rw [d.cover]
        exact Or.inl ha
      apply aux hxS <;> rw [d.projection_eq_self x ha] <;> assumption
    · obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨hv, hw⟩ := d.mem_interiorIndices.mp hi
      apply aux (d.openBranch_subset i hxi) <;> rw [d.projection_graft i x hxi.1] <;> assumption

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The interior region is the complement of the two closed endpoint
cells inside the original subtree. -/
theorem interior_eq_sdiff_endpointCells :
    treeDirection S v w ∩ treeDirection S w v =
      S \ ((S \ treeDirection S v w) ∪ (S \ treeDirection S w v)) := by
  ext x
  simp only [treeDirection, mem_sdiff, mem_union, mem_inter_iff]
  tauto

/-- Use the near-arc deletion bound on the region strictly between the
endpoint cells, so no mass from the endpoint fibres is retained. -/
theorem exists_measurable_near_openArc (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ]
    {u L δ : ℝ} (hL : 0 ≤ L) (hLmax : L ≤ 4 * 10 ^ 15)
    (hδ : 0 < δ) (hδmax : δ ≤ 10 ^ (-35 : ℤ)) (hu : 0 ≤ u)
    (hlength : ∑ i ∈ d.interiorIndices, d.ell i ≤ L)
    (hinitial : u + (∑ i ∈ d.interiorIndices, d.ell i) - δ ≤
      (σ (treeDirection S v w ∩ treeDirection S w v)).toReal)
    (hmass : ∀ i ∈ d.interiorIndices, (σ (d.openBranch i)).toReal ≤ d.ell i + δ)
    (hshort_mass : (σ (openArc v w ∪ ⋃ i ∈ d.interiorIndices.filter
      (fun i ↦ ¬(1 / 2 : ℝ) < d.ell i), d.openBranch i)).toReal ≤ 151 / 100) :
    ∃ T : Set X, MeasurableSet T ∧ openArc v w ⊆ T ∧
      T ⊆ ⋃ a ∈ openArc v w, closedBall a NearArcMass.radius ∧
      d.projection '' T ⊆ openArc v w ∧ u - NearArcMass.radius ≤ (σ T).toReal := by
  have harc : MeasurableSet (openArc v w) := d.arc_measurable.diff
    ((measurableSet_singleton w).insert v)
  have hbase (i : ι) (hi : i ∈ d.interiorIndices) : d.base i ∈ openArc v w :=
    mem_openArc.mpr ⟨d.base_mem_arc i, d.mem_interiorIndices.mp hi⟩
  refine NearArcMass.exists_measurable_near_arc_explicit σ d.interiorIndices d.openBranch
    (openArc v w) d.projection (openArc v w) d.ell d.height hL hLmax hδ hδmax hu
    (fun i _ ↦ d.ell_eq i ▸ ENNReal.toReal_nonneg)
    (fun i _ ↦ d.height_le_ell i) hlength harc
    (fun i _ ↦ d.measurable_openBranch i)
    (fun _ _ _ _ hij ↦ d.openBranch_pairwise hij)
    (fun i _ ↦ (d.disjoint_arc_openBranch i).mono sdiff_subset Subset.rfl)
    ?_ hmass hshort_mass ?_ ?_ ?_
  · rwa [← d.interior_decomposition h]
  · intro i hi ht x hx
    exact ⟨d.base i, hbase i hi, (d.height_bound i x hx.1).trans (le_of_not_gt ht)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [d.projection_eq_self x hx.1]
  · intro i hi
    rintro _ ⟨x, hx, rfl⟩
    rw [d.projection_graft i x hx.1]
    exact hbase i hi

end FiniteArcGraftData
end Burning.CoreArcGeometry
