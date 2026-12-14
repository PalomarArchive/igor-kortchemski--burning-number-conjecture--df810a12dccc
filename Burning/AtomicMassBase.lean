module

public import Burning.PriceCalculus
public import Burning.TreeBridge

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open PriceCalculus

variable {X : Type*} [MetricSpace X]

/-- Every finite set of atoms admits a positive lower bound on the distance
between distinct atoms. This also covers zero and one atom. -/
theorem finite_atoms_positive_spacing (atoms : Finset X) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → η ≤ dist x y := by
  classical
  let pairs := (atoms ×ˢ atoms).filter fun z => z.1 ≠ z.2
  by_cases hp : pairs.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image pairs (fun p => dist p.1 p.2) hp
    refine ⟨dist z.1 z.2, dist_pos.mpr (Finset.mem_filter.mp hz).2, ?_⟩
    intro x hx y hy hxy
    exact hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy => False.elim (hp ?_)⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩

variable [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- Terminal case of the finite atomic mass induction: at most one atom
carries the mass, so its arbitrarily small centered balls majorize all mass. -/
theorem mass_bound_of_at_most_one_atom {S : Set X} (hS : S.Nonempty)
    (ν : Measure X) [IsFiniteMeasure ν] (atoms : Finset X) (hcard : atoms.card ≤ 1)
    (hsub : (↑atoms : Set X) ⊆ S) (hsupp : ν (↑atoms : Set X)ᶜ = 0)
    (M : ℝ → ℝ) {r L : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L)
    (hint : IntervalIntegrable M volume 0 r)
    (hprice : ∀ y ∈ S, ∀ s ∈ Ioo 0 r, (ν (Metric.closedBall y s)).toReal ≤ M s) :
    (ν univ).toReal * r^2 ≤ L * primitive M r := by
  have hm (s : ℝ) (hs : s ∈ Ioo 0 r) : (ν univ).toReal ≤ M s := by
    obtain ⟨x, hx, hatoms⟩ : ∃ x ∈ S, (↑atoms : Set X) ⊆ Metric.closedBall x s := by
      by_cases hne : atoms.Nonempty
      · obtain ⟨x, hx⟩ := hne
        refine ⟨x, hsub hx, fun y hy => ?_⟩
        rw [Finset.card_le_one.mp hcard y hy x hx]
        exact Metric.mem_closedBall_self hs.1.le
      · obtain ⟨x, hx⟩ := hS
        have h := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨x, hx, by simp [h]⟩
    have hnull : ν (univ \ Metric.closedBall x s) = 0 :=
      measure_mono_null (fun _ hz => show _ from fun ha => hz.2 (hatoms ha)) hsupp
    have hmass : ν (Metric.closedBall x s) = ν univ :=
      measure_eq_measure_of_null_sdiff (subset_univ _) hnull
    rw [← hmass]
    exact hprice x hx s hs
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hr.le intervalIntegrable_const hint hm
  have hmr : r * (ν univ).toReal ≤ primitive M r := by
    simpa [primitive] using hi
  have hm0 : 0 ≤ (ν univ).toReal := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by linarith
  calc
    _ = r * (r * (ν univ).toReal) := by ring
    _ ≤ L * (r * (ν univ).toReal) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr.le hm0)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmr hL

variable [CompactSpace X]

/-- A compact segment-closed subtree of length below the atomic separation
scale contains at most one atom. -/
theorem atomic_card_le_one_of_short (h : TreeMetric X) {S : Set X}
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (atoms : Finset X) (hsub : (↑atoms : Set X) ⊆ S) {η L : ℝ} (hL : 0 ≤ L)
    (hspace : ∀ a ∈ atoms, ∀ b ∈ atoms, a ≠ b → η ≤ dist a b)
    (hlen : RealTree.lengthMeasure X S ≤ ENNReal.ofReal L) (hshort : L < η) :
    atoms.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have hd := (measure_mono (μ := RealTree.lengthMeasure X)
    (hconv a (hsub ha) b (hsub hb))).trans hlen
  rw [RealTree.lengthMeasure_segment h.1 (((treeMetric_iff X).mp h) a b).1] at hd
  exact (not_le_of_gt hshort) ((hspace a ha b hb hne).trans ((ENNReal.ofReal_le_ofReal_iff hL).mp hd))

/-- On a subtree shorter than the common atomic spacing, apply the
one-atom estimate to the restriction of the ambient measure. -/
theorem mass_bound_of_short_subtree (h : TreeMetric X) {S : Set X}
    (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    (ν : Measure X) [IsFiniteMeasure ν] (atoms : Finset X) (hsupp : ν (↑atoms : Set X)ᶜ = 0)
    {η L r : ℝ} (hL : 0 ≤ L) (hlen : RealTree.lengthMeasure X S ≤ ENNReal.ofReal L)
    (hspace : ∀ a ∈ atoms, ∀ b ∈ atoms, a ≠ b → η ≤ dist a b) (hshort : L < η)
    (M : ℝ → ℝ) (hr : 0 < r) (hrL : 2 * r ≤ L) (hint : IntervalIntegrable M volume 0 r)
    (hprice : ∀ y ∈ S, ∀ s ∈ Ioo 0 r, (ν (Metric.closedBall y s)).toReal ≤ M s) :
    (ν S).toReal * r^2 ≤ L * primitive M r := by
  classical
  let restricted := ν.restrict S
  let A := atoms.filter (· ∈ S)
  have hAS : (↑A : Set X) ⊆ S := fun _ hz => (Finset.mem_filter.mp hz).2
  have hcard : A.card ≤ 1 := atomic_card_le_one_of_short h hconv A hAS hL
    (fun a ha b hb hab => hspace a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
    hlen hshort
  have hsupport : restricted (↑A : Set X)ᶜ = 0 := by
    change (ν.restrict S) (↑A : Set X)ᶜ = 0
    rw [Measure.restrict_apply A.finite_toSet.measurableSet.compl]
    exact measure_mono_null (fun z hz hza => hz.1 (Finset.mem_filter.mpr ⟨hza, hz.2⟩)) hsupp
  have hp (y : X) (hy : y ∈ S) (s : ℝ) (hs : s ∈ Ioo 0 r) :
      (restricted (Metric.closedBall y s)).toReal ≤ M s :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self (μ := ν) (s := S) _)).trans
      (hprice y hy s hs)
  have hh := mass_bound_of_at_most_one_atom hne restricted A hcard hAS hsupport M hr hrL hint hp
  simpa only [restricted, Measure.restrict_apply_univ] using hh

end Burning
