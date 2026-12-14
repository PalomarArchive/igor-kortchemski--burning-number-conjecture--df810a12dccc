module

public import Burning.Geometry.FewCutPreparation
public import Burning.Geometry.ShallowGrafts

public section

namespace Burning

open Set Metric MeasureTheory BGW.ContinuumTrees SweepOverlap

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite diameter data for a final component of the few-leaf cut. -/
structure FewFinalDiameter (S : Set X) (k : ℕ) where
  diameter : ℝ
  feet : Finset X
  geometry : ShallowDiameter (ι := ↥feet) S diameter ((k : ℝ) / 256)
  budget : ShallowDiameterBudget geometry

/-- A sweep has a residual walk or a residual subtree for one small ball. The
spent widths and the residual cost fit within the original component length. -/
structure FewFinalSweep (S : Set X) (k : ℕ) where
  used : Finset ℕ
  centre : ℕ → X
  centre_mem : ∀ j ∈ used, centre j ∈ S
  residual : Set X
  residual_subset : residual ⊆ S
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  cover : S ⊆ (⋃ j ∈ used, closedBall (centre j) (oddWidth j / 2)) ∪ residual
  budget : (∑ j ∈ used, oddWidth j) + cost ≤ (RealTree.lengthMeasure X S).toReal
  completion : (0 < cost ∧ ∃ walk : ℝ → X,
      LipschitzWith 1 walk ∧ walk '' Icc 0 cost = residual) ∨
    (∃ c ∈ S, residual ⊆ closedBall c (cost / 2) ∧ cost < 3 * (k : ℝ) / 4)

omit [MeasurableSpace X] [BorelSpace X] in
/-- A nonempty finite piece can be presented by a nonempty sample. -/
theorem exists_piece_span_succ {T : Set X} {k : ℕ} (hT : Piece T k) :
    ∃ (n : ℕ) (sample : Fin (n + 1) → X), T = span sample := by
  obtain ⟨hne, ⟨n, x, hx⟩, _⟩ := hT
  cases n with
  | zero =>
    change T = ⋃ i, ⋃ j, RealTree.segment (x i) (x j) at hx
    simp at hx
    simp [hx] at hne
  | succ n => exact ⟨n, x, hx⟩

variable [CompactSpace X]

/-- Pieces of a specified finite span have finite skeletal length. -/
theorem lengthMeasure_ne_top_of_subset_span (h : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    {S : Set X} (hS : S ⊆ span sample) : RealTree.lengthMeasure X S ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono hS)
  rw [length_span h]
  exact ENNReal.ofReal_ne_top

namespace FewCutPreparation

variable {T : Set X} {k : ℕ} (P : FewCutPreparation T k)

/-- Give each final piece its own parametrization and finite graft budget. -/
theorem exists_finalDiameter (h : TreeMetric X) {n : ℕ} (sample : Fin (n + 1) → X)
    (hs : T ⊆ span sample) (i : Fin P.finalCount) :
    Nonempty (FewFinalDiameter (P.pieces (.inr i)) k) := by
  obtain ⟨u, hu, v, hv, hdiam, hnear⟩ := P.final_shallow i
  have hsub := (P.pieces_subset (.inr i)).trans hs
  obtain ⟨feet, A, ⟨B⟩⟩ := exists_shallowDiameterBudget h (P.compact (.inr i))
    (P.segment_closed (.inr i)) (lengthMeasure_ne_top_of_subset_span h sample hsub)
    sample hsub hu hv hdiam hnear
  exact ⟨⟨dist u v, feet, A, B⟩⟩

/-- A cut piece is covered by a diameter ball whose centre stays in the piece. -/
theorem exists_cut_centre (h : TreeMetric X) (i : Fin P.cutCount) :
    ∃ c ∈ P.pieces (.inl i), P.pieces (.inl i) ⊆ closedBall c (P.cutWidth i / 2) := by
  let S := P.pieces (.inl i)
  have hSc : IsCompact S := P.compact (.inl i)
  have hSne : S.Nonempty := P.nonempty (.inl i)
  have hSv := P.segment_closed (.inl i)
  obtain ⟨c, hc⟩ := exists_closedBall_of_pairwise_dist_le h hSne (P.cut_pairwise_dist i)
  let p := treeProjection h hSc hSne hSv c
  refine ⟨p, treeProjection_mem h hSc hSne hSv c, fun z hz ↦ ?_⟩
  have hcz := mem_closedBall.mp (hc hz)
  have hp := dist_eq_dist_treeProjection_add_dist h hSc hSne hSv (z := c) hz
  exact mem_closedBall.mpr (by linarith [dist_comm z c, dist_comm z p, dist_nonneg (x := c) (y := p)])

end FewCutPreparation

end Burning
