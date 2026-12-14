/-
The rooted balanced-refinement step of §8.2.  The balancing measure is the
atomless skeletal length; an arbitrary finite mass is handled separately by
`deficit_restrict_add_deficit_sub_atom`.
-/
module

public import Burning.RigidityHub
public import Burning.TreeDecomposition

@[expose] public section

namespace Burning.BalancedRefinement

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Length minus mass on a subtree. -/
noncomputable def deficit (μ : Measure X) (S : Set X) : ℝ :=
  (RealTree.lengthMeasure X S).toReal - (μ S).toReal

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem finite_of_subset {μ : Measure X} {A B : Set X}
    (hsub : A ⊆ B) (hfinite : μ B ≠ ∞) : μ A ≠ ∞ :=
  ((measure_mono hsub).trans_lt hfinite.lt_top).ne

/-- Split a positive finite span at skeletal length `L / 3`.  Both closed
children have lengths in `[L / 3, 2 * L / 3]`, and the child `Q` retains the
incoming root.  Projecting the original sample recovers finite-span
presentations of both children. -/
theorem exists_rooted_balanced_refinement (h : TreeMetric X) {n : ℕ}
    (sample : Fin (n + 1) → X) {r : X} (hr : r ∈ span sample)
    {L : ℝ} (hL : 0 < L)
    (hlen : (RealTree.lengthMeasure X (span sample)).toReal = L) :
    ∃ (x : X) (P Q : Set X) (pSample qSample : Fin (n + 1) → X),
      P = span pSample ∧ Q = span qSample ∧ r ∈ Q ∧
      x ∈ P ∧ x ∈ Q ∧ P ∪ Q = span sample ∧ P ∩ Q = {x} ∧
      L / 3 ≤ (RealTree.lengthMeasure X P).toReal ∧
      (RealTree.lengthMeasure X P).toReal ≤ 2 * L / 3 ∧
      L / 3 ≤ (RealTree.lengthMeasure X Q).toReal ∧
      (RealTree.lengthMeasure X Q).toReal ≤ 2 * L / 3 := by
  let μ := RealTree.lengthMeasure X
  have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
  have hconv : ∀ a ∈ span sample, ∀ b ∈ span sample, segment a b ⊆ span sample :=
    fun _ ha _ hb ↦ RealTree.segment_subset_span h.1 hseg sample ha hb
  have hcomp : IsCompact (span sample) := RealTree.isCompact_span h.1 hseg sample
  have hfinite : μ (span sample) ≠ ∞ := by
    rw [length_span h]
    exact ENNReal.ofReal_ne_top
  have hμ : μ (span sample) = ENNReal.ofReal L := by
    rw [← hlen, ENNReal.ofReal_toReal hfinite]
  have hb : ENNReal.ofReal (L / 3) ≤ μ (span sample) := by
    rw [hμ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨x, P, Q, hrQ, hxP, hxQ, hunion, hinter, hPcomp, hQcomp,
    hPconv, hQconv, hPlo, hPhi, hsum⟩ :=
      exists_subtree_cut h μ hcomp hfinite hconv hr (skeletal_length_singleton h) hb
  have hPS : P ⊆ span sample := by rw [← hunion]; exact subset_union_left
  have hQS : Q ⊆ span sample := by rw [← hunion]; exact subset_union_right
  have hPfinite : μ P ≠ ∞ := finite_of_subset hPS hfinite
  have hQfinite : μ Q ≠ ∞ := finite_of_subset hQS hfinite
  have hPlo' : L / 3 ≤ (μ P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hPfinite).mp hPlo
  have hPhi' : (μ P).toReal ≤ L / 3 + L / 3 := by
    have hh := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hPhi
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show 0 ≤ L / 3 by linarith)] at hh
    exact hh
  have hsum' : L = (μ P).toReal + (μ Q).toReal := by
    have hh := congrArg ENNReal.toReal hsum
    rw [hlen, ENNReal.toReal_add hPfinite hQfinite] at hh
    exact hh
  obtain ⟨pSample, hPspan⟩ := exists_span_eq_of_compact_convex_subset_span h
    hPcomp ⟨x, hxP⟩ hPconv sample hPS
  obtain ⟨qSample, hQspan⟩ := exists_span_eq_of_compact_convex_subset_span h
    hQcomp ⟨x, hxQ⟩ hQconv sample hQS
  exact ⟨x, P, Q, pSample, qSample, hPspan, hQspan, hrQ, hxP, hxQ, hunion, hinter,
    hPlo', by dsimp [μ] at hPhi' ⊢; linarith, by dsimp [μ] at hsum' ⊢; linarith,
    by dsimp [μ] at hsum' hPhi' ⊢; linarith⟩

/-- Restrict a finite mass to both closed children of a one-point split.  The
sum of the child deficits is the old deficit minus the mass of the cut atom;
no atomless assumption on the mass is needed. -/
theorem deficit_restrict_add_deficit_sub_atom (h : TreeMetric X) (σ : Measure X)
    {S P Q : Set X} {x : X} (hPcomp : IsCompact P) (hQcomp : IsCompact Q)
    (hunion : P ∪ Q = S) (hinter : P ∩ Q = {x})
    (hσfinite : σ S ≠ ∞) (hlengthFinite : RealTree.lengthMeasure X S ≠ ∞) :
    deficit (σ.restrict P) P + deficit (σ.restrict Q) Q =
      deficit σ S - (σ {x}).toReal := by
  let μ := RealTree.lengthMeasure X
  have hPS : P ⊆ S := by rw [← hunion]; exact subset_union_left
  have hQS : Q ⊆ S := by rw [← hunion]; exact subset_union_right
  have hPfinite : μ P ≠ ∞ := finite_of_subset hPS hlengthFinite
  have hQfinite : μ Q ≠ ∞ := finite_of_subset hQS hlengthFinite
  have hσPfinite : σ P ≠ ∞ := finite_of_subset hPS hσfinite
  have hσQfinite : σ Q ≠ ∞ := finite_of_subset hQS hσfinite
  have hxQ : x ∈ Q := by
    have hx : x ∈ P ∩ Q := by rw [hinter]; exact mem_singleton x
    exact hx.2
  have hσxfinite : σ {x} ≠ ∞ :=
    finite_of_subset (singleton_subset_iff.mpr hxQ) hσQfinite
  have hQmeas : MeasurableSet Q := hQcomp.isClosed.measurableSet
  have hμadd := measure_union_add_inter (μ := μ) P hQmeas
  rw [hunion, hinter, skeletal_length_singleton h x, add_zero] at hμadd
  have hμadd' := congrArg ENNReal.toReal hμadd
  rw [ENNReal.toReal_add hPfinite hQfinite] at hμadd'
  have hσadd := measure_union_add_inter (μ := σ) P hQmeas
  rw [hunion, hinter] at hσadd
  have hσadd' := congrArg ENNReal.toReal hσadd
  rw [ENNReal.toReal_add hσPfinite hσQfinite,
    ENNReal.toReal_add hσfinite hσxfinite] at hσadd'
  have hPrestrict : (σ.restrict P) P = σ P := by
    rw [Measure.restrict_apply hPcomp.isClosed.measurableSet, inter_self]
  have hQrestrict : (σ.restrict Q) Q = σ Q := by
    rw [Measure.restrict_apply hQmeas, inter_self]
  unfold deficit
  rw [hPrestrict, hQrestrict]
  change (μ P).toReal - (σ P).toReal + ((μ Q).toReal - (σ Q).toReal) =
    (μ S).toReal - (σ S).toReal - (σ {x}).toReal
  change (μ S).toReal = (μ P).toReal + (μ Q).toReal at hμadd'
  linarith

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Assemble the root-retaining child first, then adjoin the other child at
its unique cut point. -/
theorem pointAssembly_rooted_refinement {parts : List (Set X)} {P Q : Set X} {x : X}
    (hroot : PointAssembly parts Q) (hinter : P ∩ Q = {x}) :
    PointAssembly (P :: parts) (P ∪ Q) :=
  PointAssembly.adjoin x hroot hinter

end Burning.BalancedRefinement
