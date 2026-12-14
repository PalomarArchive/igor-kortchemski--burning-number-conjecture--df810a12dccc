module

public import Burning.Geometry.ManyAugmentedSetupConcrete
public import Burning.Geometry.ZeroDefectAllocation

public section

namespace Burning.ManyAugmentation

open Set Metric MeasureTheory BGW.ContinuumTrees GreedyBallPacking
open scoped Classical

attribute [local instance] PendantExtension.metricSpace space_compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : Set X} {k : ℕ} (I : ManyRankInput T k) (P : I.ExtremalPackings)
variable [Nonempty ↥P.recent] [MeasurableSpace (Space I.thresholds P.recent P.appendSet)]
variable [BorelSpace (Space I.thresholds P.recent P.appendSet)]

/-- In the zero-defect branch the concrete enlarged setup either covers the
original piece already, or supplies the close pair and its exceptional
representatives for the enlarged-tree allocation. -/
theorem zero_defect_of_setup (A : Setup I.thresholds P.recent P.appendSet T)
    (tree : TreeMetric X) (hT : Piece T k) (hM : I.thresholds.M = 0) (hA : I.thresholds.A = 0)
    (hHsmall : I.thresholds.H ≤ 1000) :
    let T₀ := original I.thresholds P.recent P.appendSet T
    let R := I.thresholds.RStar
    Covers T k ∨ ∃ i j : ↥P.recent, i ≠ j ∧ dist (i : X) (j : X) ≤ 2 * R ∧
      ∃ (D : Finset ↥P.recent), D ⊆ ({i, j} : Finset ↥P.recent)ᶜ ∧ D.card < 10 ∧
        ∃ c ∈ T₀, ∃ rep : D → T₀,
          (T₀ ⊆ (closedBall c R ∪ ⋃ l : D, closedBall (rep l).val (R - I.thresholds.exceptionalSlack)) ∪
            ⋃ l : {l : ↥P.recent // l ∉ ({i, j} : Finset ↥P.recent) ∪ D}, A.sites.privateTree A.tree T₀ l) ∧
          (∀ l ∈ ({i, j} : Finset ↥P.recent), A.sites.privateTree A.tree T₀ l ⊆ closedBall c R) ∧
          (∀ l x, x ∈ A.sites.privateTree A.tree T₀ l → ∀ y, y ∈ A.sites.privateTree A.tree T₀ l →
            dist x y ≤ 2 * (R - I.thresholds.exceptionalSlack)) := by
  classical
  obtain ⟨n, x, rfl⟩ := exists_piece_span_succ hT
  let s := I.thresholds
  let ell := extensionHeight s P.recent P.appendSet
  let base : ↥P.recent → X := Subtype.val
  have hr : s.r = (k : ℝ) := by
    change (s.k : ℝ) + s.M - s.r = 0 at hA
    rw [hM, Nat.cast_zero, I.rank_eq] at hA
    linarith
  have hCard : Fintype.card ↥P.recent = k := by
    have hc : (Fintype.card ↥P.recent : ℝ) = k := by
      rw [Fintype.card_coe, P.recent_card]
      exact hr
    exact_mod_cast hc
  have hk : 3 ≤ k := by
    rw [← hCard, Fintype.card_coe]
    exact recent_card_at_least_three I P
  have hntr : 1 < Fintype.card ↥P.recent := by omega
  let : Nontrivial ↥P.recent := ⟨Fintype.one_lt_card_iff.mp hntr⟩
  have hHBig : 10^30 * s.H ≤ k := by
    rw [← I.rank_eq]
    exact (Nat.mul_le_mul_left _ s.H_le_d).trans s.hkd
  have hR : s.RStar = (k : ℝ) - 1 / 2 := by
    rw [SeparationThresholds.Input.RStar, I.rank_eq, hM, Nat.cast_zero, sub_zero]
  have hOldR : 0 < s.deepestRadius := by
    have hTiny := s.H_le_k_real
    norm_num at hTiny
    have hH : (1 : ℝ) ≤ s.H := by exact_mod_cast s.one_le_H
    unfold SeparationThresholds.Input.deepestRadius
    linarith
  have hδeq : s.delta = (k : ℝ) / 2 + s.slack := by
    rw [SeparationThresholds.Input.delta, I.rank_eq, hr, hR]
    ring
  have hδ : s.delta ≤ (501 / 1000 : ℝ) * (k : ℝ) := by
    have hh : (s.H : ℝ) ≤ 1000 := by exact_mod_cast hHsmall
    have hm := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)
    rw [hδeq, SeparationThresholds.Input.slack, I.rank_eq]
    linarith
  have hBudget : (RealTree.lengthMeasure (Space s P.recent P.appendSet) (enlarged s P.recent P.appendSet (span x))).toReal ≤
      (Fintype.card ↥P.recent : ℝ) * s.RStar + s.delta := by
    rw [hCard, SeparationThresholds.Input.delta, hr]
    linarith [A.length_bound]
  have hLength : spanLength x ≤ (k : ℝ)^2 := hT.2.2 n x (RealTree.sample_mem_span x)
  have hbase (i : ↥P.recent) : base i ∈ span x := I.net_subset (P.recent_packing.1 i.property)
  have hEll (i : ↥P.recent) : 0 ≤ ell i := extensionHeight_nonneg s P.recent P.appendSet i
  have hTip (i : ↥P.recent) : ell i ≤ 12000 * (s.H : ℝ) := by
    unfold ell extensionHeight
    split
    · exact le_rfl
    · positivity
  have hRadius := recent_relaxedRadius_eq I
  have hOldSep (i j : ↥P.recent) (hne : i ≠ j) : 2 * s.deepestRadius < dist (base i) (base j) := by
    have h := P.recent_packing.2.1 i.property j.property (fun e ↦ hne (Subtype.ext e))
    simpa only [hRadius] using h
  have hmax (i : ↥P.recent) (y : X) (hy : y ∈ I.net)
      (hsep : ∀ j l, j ≠ l → 2 * s.deepestRadius < dist (Function.update base i y j) (Function.update base i y l)) :
      (RealTree.lengthMeasure X (indexedTreeSpan (Function.update base i y))).toReal ≤
        (RealTree.lengthMeasure X (indexedTreeSpan base)).toReal := by
    exact P.recent_hull_update_le (hRadius.symm ▸ hOldR.le) i hy (by simpa only [hRadius] using hsep)
  have hImage : PendantExtension.old base ell '' span x ⊆ enlarged s P.recent P.appendSet (span x) :=
    fun _ hz ↦ Or.inl hz
  exact PendantExtension.zero_defect_cover_or_close_pair base ell tree A.tree hEll hk hCard
    s.one_le_H hHBig hR hOldR A.sites x hLength hbase I.net_contains_leaves hOldSep hmax
    A.mark_subset A.enlarged_convex A.length_ne_top hImage A.mark_separated hBudget hTip hδ

end Burning.ManyAugmentation
