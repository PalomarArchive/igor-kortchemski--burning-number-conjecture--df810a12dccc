/-
The elementary packing estimate for separated points in a compact real tree.
-/
module

public import Burning.TreeBridge

public section

namespace Burning

open Set Function MeasureTheory BGW.ContinuumTrees
open scoped BigOperators

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- A finite `u`-separated set in a compact real tree has at most `max 1 (2L/u)`
points, where `L` is any upper bound on its skeletal length. For two or more points,
the segments of length `u/2` leaving the points towards other marked points are disjoint. -/
theorem packing_card_le_max (h : TreeMetric X) {L u : ℝ} (hu : 0 < u)
    (hlength : RealTree.lengthMeasure X univ ≤ ENNReal.ofReal L)
    (t : Finset X) (hsep : (t : Set X).Pairwise fun x y => u < dist x y) :
    (t.card : ℝ) ≤ max 1 (2 * L / u) := by
  classical
  by_cases hcard : t.card ≤ 1
  · have hcardReal : (t.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact hcardReal.trans (le_max_left _ _)
  have hcard' : 1 < t.card := Nat.lt_of_not_ge hcard
  have hother (x : X) (hx : x ∈ t) : ∃ y ∈ t, y ≠ x := by
    by_contra hn
    push Not at hn
    have hone : t.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      rw [hn a ha, hn b hb]
    exact hcard hone
  choose! y hy hyx using hother
  have hex (x : X) (hx : x ∈ t) : ∃ z, dist x z = u / 2 := by
    obtain ⟨γ, hγ⟩ := (((treeMetric_iff X).mp h) x (y x)).1
    refine ⟨γ (u / 2), hγ.dist_left ?_⟩
    have hxy : u < dist x (y x) := hsep hx (hy x hx) (hyx x hx).symm
    constructor <;> linarith
  choose! e he using hex
  have hdisjoint : (t : Set X).Pairwise
      (AEDisjoint (RealTree.lengthMeasure X) on fun x => RealTree.segment x (e x)) := by
    intro x hx z hz hxz
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    intro w hxw hzw
    have hxw' := hxw
    have hzw' := hzw
    rw [RealTree.mem_segment_iff, he x hx] at hxw'
    rw [RealTree.mem_segment_iff, he z hz] at hzw'
    rw [dist_comm z w] at hzw'
    have hsep' := hsep hx hz hxz
    linarith [dist_triangle x w z, dist_nonneg (x := w) (y := e x),
      dist_nonneg (x := w) (y := e z)]
  have hmeasure : (∑ x ∈ t, ENNReal.ofReal (u / 2)) ≤ ENNReal.ofReal L := by
    calc
      (∑ x ∈ t, ENNReal.ofReal (u / 2)) =
          ∑ x ∈ t, RealTree.lengthMeasure X (RealTree.segment x (e x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) x (e x)).1,
          he x hx]
      _ ≤ RealTree.lengthMeasure X univ :=
        sum_measure_le_measure_univ
          (fun x _ => (RealTree.measurableSet_segment x (e x)).nullMeasurableSet) hdisjoint
      _ ≤ ENNReal.ofReal L := hlength
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by linarith)] at hmeasure
  have hsumpos : 0 < ∑ _x ∈ t, u / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have : 0 < (t.card : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hcard')
    positivity
  have hreal : (∑ _x ∈ t, u / 2) ≤ L :=
    (ENNReal.ofReal_le_ofReal_iff'.mp hmeasure).resolve_right (not_le_of_gt hsumpos)
  simp only [Finset.sum_const, nsmul_eq_mul] at hreal
  refine (show (t.card : ℝ) ≤ 2 * L / u from ?_).trans (le_max_right _ _)
  rw [le_div_iff₀ hu]
  nlinarith

end Burning
