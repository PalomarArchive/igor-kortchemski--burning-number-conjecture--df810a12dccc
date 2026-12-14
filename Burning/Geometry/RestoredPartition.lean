module

public import Burning.Geometry.CorePartition
public import Burning.Geometry.PieceLift
public import Burning.Geometry.CutGain

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)

variable {X ι : Type*} [MetricSpace X]

/-- Compact nonempty sets have two points attaining their diameter. -/
theorem exists_diameter_pair {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ dist x y := by
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨x, hxy.1, y, hxy.2, fun u hu v hv ↦ hmax (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩)⟩

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The cut and final pieces after restoring the branches trimmed away from the core. -/
structure RestoredCoreCut [LinearOrder ι] (T : Set X) (c : ι → X) (a b R : ℝ)
    (retained : Finset (Set X)) where
  pieces : (ι ⊕ ↥retained) → Set X
  pieces_subset : ∀ i, pieces i ⊆ T
  compact : ∀ i, IsCompact (pieces i)
  nonempty : ∀ i, (pieces i).Nonempty
  segment_closed : ∀ i, ∀ a' ∈ pieces i, ∀ b' ∈ pieces i, segment a' b' ⊆ pieces i
  cover : (⋃ i, pieces i) = T
  finite_inter : ∀ i j, i ≠ j → (pieces i ∩ pieces j).Finite
  cut_radius : ∀ i, pieces (.inl i) ⊆ closedBall (c i) (R + b + a)
  cut_ball : ∀ i, core T a ∩ closedBall (c i) b ⊆ pieces (.inl i)
  cut_on_region : ∀ i, pieces (.inl i) ∩ cutRegion (core T a) c R =
    closure (nearestCell (core T a) c R i)
  cut_gain : ∀ i x y, segment x y ⊆ pieces (.inl i) →
    ENNReal.ofReal (dist x y + b) ≤ RealTree.lengthMeasure X (pieces (.inl i))
  final_shallow : ∀ i : ↥retained, ∃ x ∈ pieces (.inr i), ∃ y ∈ pieces (.inr i),
    (∀ u ∈ pieces (.inr i), ∀ v ∈ pieces (.inr i), dist u v ≤ dist x y) ∧
    ∀ z ∈ pieces (.inr i), infDist z (segment x y) ≤ b + a

omit [CompactSpace X] in
theorem finiteSet_lengthMeasure_zero {S : Set X} (hS : S.Finite) :
    RealTree.lengthMeasure X S = 0 := by
  let : NullSingletonClass (μH[1] : Measure X) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff X zero_lt_one
  have hzero : (μH[1] : Measure X) S = 0 := hS.countable.measure_zero _
  exact le_antisymm ((Measure.measure_mono_left Measure.restrict_le_self S).trans_eq hzero) bot_le

/-- Restore each graft to one incident piece. The pieces retain their finite intersections,
their lengths add to the length of the original tree, and the final pieces are shallow. -/
theorem CoreCutPartition.exists_restored [Fintype ι] [LinearOrder ι] (h : TreeMetric X) {T : Set X}
    (hT : IsCompact T) (hTconv : ∀ x ∈ T, ∀ y ∈ T, segment x y ⊆ T)
    {c : ι → X} {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : (core T a).Nonempty)
    {q : ℕ} (C : CoreCutPartition (core T a) c b R q)
    (hheavy : ∀ i, HeavyAt (core T a) b (c i)) :
    ∃ P : RestoredCoreCut T c a b R C.retained,
      RealTree.lengthMeasure X T = ∑ i, RealTree.lengthMeasure X (P.pieces i) := by
  classical
  let J := ι ⊕ ↥C.retained
  let S := core T a
  have hS : IsCompact S := isCompact_core hT a
  have hST : S ⊆ T := fun _ hx ↦ hx.1
  have hSconv := core_segment_closed h.1 a hTconv
  have hsome (x : X) (hx : x ∈ S) : ∃ i : J, x ∈ C.pieces i := by
    have hm : x ∈ ⋃ i, C.pieces i := C.cover.symm ▸ hx
    exact mem_iUnion.mp hm
  obtain ⟨i₀, _⟩ := hsome hne.choose hne.choose_spec
  let assign (x : X) : J := if hx : x ∈ S then (hsome x hx).choose else i₀
  have hassign (x : X) (hx : x ∈ S) : x ∈ C.pieces (assign x) := by
    simpa only [assign, dite_eq_left hx] using (hsome x hx).choose_spec
  let p := treeProjection h hS hne hSconv
  let Q := liftAlongProjection T S C.pieces p assign
  have hav (i : J) : C.pieces i ⊆ Q i := fun _ hx ↦ Or.inl hx
  have hQS (i : J) : Q i ⊆ T := by
    rintro x (hx | hx)
    · exact hST (C.pieces_subset i hx)
    · exact hx.1.1
  have hQ (i : J) : IsCompact (Q i) ∧ ∀ x ∈ Q i, ∀ y ∈ Q i, segment x y ⊆ Q i :=
    liftAlongProjection_compact_convex h hT hST hS hne hTconv hSconv C.pieces
      C.pieces_subset assign hassign (C.compact i) (C.segment_closed i)
  have hQne (i : J) : (Q i).Nonempty := (C.nonempty i).mono (hav i)
  have hcover : (⋃ i, Q i) = T := iUnion_liftAlongProjection hST C.pieces_subset hassign
  have hint (i j : J) (hne : i ≠ j) : (Q i ∩ Q j).Finite := by
    change (liftAlongProjection T S C.pieces p assign i ∩ liftAlongProjection T S C.pieces p assign j).Finite
    rw [liftAlongProjection_inter_of_ne C.pieces_subset hne]
    exact C.finite_inter i j hne
  have hfiniteSum : RealTree.lengthMeasure X T = ∑ i : J, RealTree.lengthMeasure X (Q i) :=
    measure_liftAlongProjection_eq_sum _ hST C.pieces_subset hassign
      (fun i ↦ (hQ i).1.isClosed.measurableSet)
      (fun i j hij ↦ finiteSet_lengthMeasure_zero (C.finite_inter i j hij))
  have hRadius (i : ι) : Q (.inl i) ⊆ closedBall (c i) (R + b + a) :=
    liftAlongProjection_subset_closedBall (treeProjection_mem h hS hne hSconv) hassign ha
      (C.cut_radius i) (fun _ hx ↦ dist_treeProjection_core_le h hT hTconv ha hne hx)
  have hgain (i : ι) (x y : X) (hD : segment x y ⊆ Q (.inl i)) :
      ENNReal.ofReal (dist x y + b) ≤ RealTree.lengthMeasure X (Q (.inl i)) :=
    lengthMeasure_ge_segment_add_heavy_arm h hSconv hb (hheavy i) ((C.cut_ball i).trans (hav _)) hD
  have hShallow (i : ↥C.retained) : ∃ x ∈ Q (.inr i), ∃ y ∈ Q (.inr i),
      (∀ u ∈ Q (.inr i), ∀ v ∈ Q (.inr i), dist u v ≤ dist x y) ∧
      ∀ z ∈ Q (.inr i), infDist z (segment x y) ≤ b + a := by
    obtain ⟨x, hx, y, hy, hdiam⟩ := exists_diameter_pair (hQ (.inr i)).1 (hQne (.inr i))
    have hNo (z : X) (hz : z ∈ Q (.inr i)) : ¬ HeavyAt S b z := by
      intro hh
      rcases hz with hz | hz
      · exact C.retained_no_heavy i z hz hh
      · exact hz.1.2 hh.1
    exact ⟨x, hx, y, hy, hdiam, dist_to_diameter_le_of_no_heavy_core h (hQS _)
      (hQ _).2 ha hb.le hNo hx hy hdiam⟩
  let P : RestoredCoreCut T c a b R C.retained :=
    { pieces := Q
      pieces_subset := hQS
      compact := fun i ↦ (hQ i).1
      nonempty := hQne
      segment_closed := fun i ↦ (hQ i).2
      cover := hcover
      finite_inter := hint
      cut_radius := hRadius
      cut_ball := fun i ↦ (C.cut_ball i).trans (hav _)
      cut_on_region := fun i ↦ by
        rw [← C.cut_on_region i]
        ext x
        constructor
        · rintro ⟨hx | hx, hxU⟩
          · exact ⟨hx, hxU⟩
          · exact (hx.1.2 hxU.1).elim
        · exact fun ⟨hx, hxU⟩ ↦ ⟨hav _ hx, hxU⟩
      cut_gain := hgain
      final_shallow := hShallow }
  exact ⟨P, hfiniteSum⟩

end Burning
