module

public import Burning.Geometry.ManyAugmentedSetup
public import Burning.Geometry.PendantFourPoint
public import Burning.Geometry.PendantGeodesics
public import Burning.ManyAppendSet
public import Burning.ManyNewMarkBound

public section

namespace Burning.ManyAugmentation

open Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open scoped Classical

attribute [local instance] PendantExtension.metricSpace

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Compactness comes from the original compact tree and the finitely many
pendant intervals. -/
theorem space_compact (s : SeparationThresholds.Input) (W : Finset X) (append : Finset ↥W) :
    CompactSpace (Space s W append) :=
  PendantExtension.compactSpace (Subtype.val : ↥W → X) (extensionHeight s W append)

attribute [local instance] space_compact

/-- Once four-point is supplied, the explicit pendant midpoints complete the
real-tree metric on the concrete enlarged space. -/
theorem space_treeMetric_of_fourPoint (s : SeparationThresholds.Input) (W : Finset X) (append : Finset ↥W)
    (tree : TreeMetric X) (h4 : RealTree.FourPoint (Space s W append)) : TreeMetric (Space s W append) :=
  ⟨h4, PendantExtension.hasMidpoints (Subtype.val : ↥W → X) (extensionHeight s W append)
    (fun a b ↦ ((treeMetric_iff X).mp tree a b).1)⟩

/-- The attached segments preserve the original real-tree metric. -/
theorem space_treeMetric (s : SeparationThresholds.Input) (W : Finset X) (append : Finset ↥W)
    (tree : TreeMetric X) : TreeMetric (Space s W append) :=
  space_treeMetric_of_fourPoint s W append tree (PendantExtension.fourPoint tree.1 _ _)

variable [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} (I : ManyRankInput T k) (P : I.ExtremalPackings)

omit [CompactSpace X] in
theorem recent_card_at_least_three : 3 ≤ P.recent.card := by
  have hH : (1 : ℝ) ≤ I.thresholds.H := by exact_mod_cast I.thresholds.one_le_H
  have hr := I.thresholds.q_H_spec_real
  have hkH := I.thresholds.H_le_k_real
  norm_num at hkH
  have h3 : 3 ≤ (P.recent.card : ℝ) := by rw [P.recent_card]; linarith
  exact_mod_cast h3

omit [CompactSpace X] in
theorem recent_nonempty : Nonempty ↥P.recent := by
  have h := recent_card_at_least_three I P
  have hP : P.recent.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hP
  exact ⟨⟨i, hi⟩⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem recent_relaxedRadius_eq : I.relaxedRadius = I.thresholds.deepestRadius := by
  rw [ManyRankInput.relaxedRadius, SeparationThresholds.Input.deepestRadius, I.rank_eq]
  norm_num

/-- Build §7.2 directly from the optimizers of the two packing thresholds and
the bound on their new marks. The attach set is the actual certified set. -/
theorem exists_setup_from_extremal_packings_of_fourPoint [Nonempty ↥P.recent]
    [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
    [BorelSpace (Space I.thresholds P.recent P.appendSet)]
    (tree : TreeMetric X) (hT : Piece T k) (hnew : (P.recent \ P.old).card < 10 * I.thresholds.D0)
    (h4 : RealTree.FourPoint (Space I.thresholds P.recent P.appendSet)) :
    Nonempty (Setup I.thresholds P.recent P.appendSet T) := by
  let s := I.thresholds
  have hRadius := recent_relaxedRadius_eq I
  have raised := space_treeMetric_of_fourPoint s P.recent P.appendSet tree h4
  have hT' : Piece T s.k := I.rank_eq.symm ▸ hT
  refine exists_setup s P.recent P.appendSet tree raised hT'
    (fun _ hx ↦ I.net_subset (P.recent_packing.1 hx)) I.net_contains_leaves
    (recent_card_at_least_three I P) ?_ ?_ (P.appendSet_card_lt tree hT hnew) ?_ ?_
    (enlarged_length_le_of_piece s P.recent P.appendSet tree raised hT')
  · intro i j hne
    have h := P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
    simpa only [hRadius] using h
  · intro i y hy hsep
    have hpos : 0 ≤ I.relaxedRadius := hRadius.symm ▸ s.deepestRadius_nonneg
    exact P.recent_hull_update_le hpos i hy (by simpa only [hRadius] using hsep)
  · intro i j hne hi hj
    exact P.old_packing.2.1 (P.unappended_in_old_and_leaves hi).1
      (P.unappended_in_old_and_leaves hj).1 (fun e ↦ hne (Subtype.ext e))
  · exact fun i hi ↦ (P.unappended_in_old_and_leaves hi).2

/-- The completed augmentation uses the certified append set and the actual
pendant real-tree metric. -/
theorem exists_setup_from_extremal_packings [Nonempty ↥P.recent]
    [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
    [BorelSpace (Space I.thresholds P.recent P.appendSet)]
    (tree : TreeMetric X) (hT : Piece T k) (hnew : (P.recent \ P.old).card < 10 * I.thresholds.D0) :
    Nonempty (Setup I.thresholds P.recent P.appendSet T) :=
  exists_setup_from_extremal_packings_of_fourPoint I P tree hT hnew
    (space_treeMetric I.thresholds P.recent P.appendSet tree).1

end Burning.ManyAugmentation

namespace Burning.ManyRankInput.ExtremalPackings

open ManyAugmentation
open scoped Classical

attribute [local instance] PendantExtension.metricSpace ManyAugmentation.space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} {I : ManyRankInput T k} (P : I.ExtremalPackings)

/-- The two extremal packings of a finite piece determine its augmented
terminal geometry, with no remaining append-count hypothesis. -/
theorem exists_augmented_setup [Nonempty ↥P.recent]
    [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
    [BorelSpace (Space I.thresholds P.recent P.appendSet)]
    (tree : TreeMetric X) (hT : Piece T k) : Nonempty (Setup I.thresholds P.recent P.appendSet T) :=
  exists_setup_from_extremal_packings I P tree hT (P.recent_sdiff_old_card_lt tree hT)

end Burning.ManyRankInput.ExtremalPackings
