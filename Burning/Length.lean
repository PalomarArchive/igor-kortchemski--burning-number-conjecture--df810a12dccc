module

public import Burning.FiniteGeometry
public import Mathlib.MeasureTheory.Measure.Continuity

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Points of a segment inside a compact subtree lie on the segment between
the projected endpoints. -/
theorem inter_segment_subset_projected (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S) (x y : X) :
    S ∩ RealTree.segment x y ⊆
      RealTree.segment (treeProjection h hS hne hconv x) (treeProjection h hS hne hconv y) := by
  rintro z ⟨hz, hseg⟩
  let p := treeProjection h hS hne hconv x
  let q := treeProjection h hS hne hconv y
  have hx : dist x z = dist x p + dist p z :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hz
  have hy : dist y z = dist y q + dist q z :=
    dist_eq_dist_treeProjection_add_dist h hS hne hconv hz
  change dist x z + dist z y = dist x y at hseg
  change dist p z + dist z q = dist p q
  apply le_antisymm ?_ (dist_triangle p z q)
  have hp := dist_triangle x p y
  have hq := dist_triangle p q y
  linarith [dist_comm z y, dist_comm z q, dist_comm y q]


/-- The finite-span definition bounds exactly the skeletal length of any
nonempty compact subtree, including when that length is infinite. -/
theorem lengthLE_iff_lengthMeasure (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    {L : ℝ} (hL : 0 ≤ L) :
    LengthLE S L ↔ RealTree.lengthMeasure X S ≤ ENNReal.ofReal L := by
  constructor
  · intro hbound
    let : Nonempty X := hne.to_subtype.map Subtype.val
    let x := TopologicalSpace.denseSeq X
    let F : ℕ → Set X := fun n => span (fun i : Fin (n + 1) => x i.val)
    have hmono : Monotone F := by
      intro m n hmn z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      let i' : Fin (n + 1) := Fin.castLE (Nat.succ_le_succ hmn) i
      let j' : Fin (n + 1) := Fin.castLE (Nat.succ_le_succ hmn) j
      exact mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨j', hj⟩⟩
    have hsk : RealTree.skeleton X ⊆ ⋃ n, F n := by
      intro z hz
      rw [RealTree.skeleton_eq_iUnion_openSegment h.1
        (TopologicalSpace.denseRange_denseSeq X)] at hz
      simp only [mem_iUnion, mem_range] at hz
      obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, hab⟩ := hz
      let N := max i j
      let i' : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
      let j' : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
      exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨j', hab.1⟩⟩⟩
    have hmeas : ∀ n, MeasurableSet (F n) := by
      intro n
      exact (RealTree.isCompact_span h.1 (fun a b => ((treeMetric_iff X).mp h a b).1)
        (fun i : Fin (n + 1) => x i.val)).isClosed.measurableSet
    have hmass : RealTree.lengthMeasure X S =
        RealTree.lengthMeasure X (S ∩ ⋃ n, F n) := by
      have hset : (S ∩ ⋃ n, F n) ∩ RealTree.skeleton X = S ∩ RealTree.skeleton X := by
        rw [inter_assoc, inter_eq_right.mpr hsk]
      rw [RealTree.lengthMeasure_apply hS.isClosed.measurableSet,
        RealTree.lengthMeasure_apply (hS.isClosed.measurableSet.inter
          (MeasurableSet.iUnion hmeas)), hset]
    have hmono' : Monotone (fun n => S ∩ F n) :=
      fun _ _ hmn => inter_subset_inter_right _ (hmono hmn)
    rw [hmass, inter_iUnion, hmono'.measure_iUnion]
    refine iSup_le fun n => ?_
    let p (i : Fin (n + 1)) := treeProjection h hS hne hconv (x i.val)
    have hp : S ∩ F n ⊆ span p := by
      rintro z ⟨hzS, hzF⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hzF
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,
        inter_segment_subset_projected h hS hne hconv (x i.val) (x j.val) ⟨hzS, hj⟩⟩⟩
    refine (measure_mono hp).trans ?_
    rw [length_span h]
    exact ENNReal.ofReal_le_ofReal (hbound n p
      (fun i => treeProjection_mem h hS hne hconv (x i.val)))
  · intro hbound n x hx
    have hspan : span x ⊆ S := by
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact hconv _ (hx i) _ (hx j) hj
    have hm := (measure_mono (μ := RealTree.lengthMeasure X) hspan).trans hbound
    rw [length_span h] at hm
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp hm

/-- On a nonempty compact real tree, the finite-span definition bounds exactly
the skeletal length of the whole space. -/
theorem lengthLE_univ_iff_lengthMeasure [Nonempty X] (h : TreeMetric X)
    {L : ℝ} (hL : 0 ≤ L) :
    LengthLE (univ : Set X) L ↔ RealTree.lengthMeasure X univ ≤ ENNReal.ofReal L :=
  lengthLE_iff_lengthMeasure h isCompact_univ univ_nonempty
    (fun _ _ _ _ => subset_univ _) hL

end Burning
