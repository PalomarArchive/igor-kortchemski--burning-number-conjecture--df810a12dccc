module

public import Burning.Geometry.IsolatedMatchedRegions
public import Burning.Geometry.UnmatchedSiteBudget

public section

namespace Burning.TripleSelectionGeometry

open Finset Set Metric MeasureTheory BGW.ContinuumTrees
open IsolatedMatchedRegions

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [Fintype I] [DecidableEq I]

/-- The two types of admissible triples use the distance tests in §7.4. -/
@[expose] def CompactGroup (mark : I → X) (ρ P : ℝ) (g : Finset I) : Prop :=
  (↑g : Set I).Pairwise fun i j => dist (mark i) (mark j) ≤ 2 * ρ + 2 * (P / 5)

@[expose] def PairGroup (mark : I → X) (R ρ P : ℝ) (g : Finset I) : Prop :=
  ∃ x ∈ g, ∃ y ∈ g, ∃ z ∈ g, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    dist (mark x) (mark y) ≤ 2 * ρ ∧ dist (mark z) (mark x) ≤ 2 * R + 100 * P ∧
    dist (mark z) (mark y) ≤ 2 * R + 100 * P

/-- The unmatched sites cannot be compact-triple-free after the small
collection of matched pairs and excluded tips has been isolated. -/
theorem false_of_isolated_regions_of_rank_bound {mark : I → X} {R ρ P k H : ℝ}
    (h : TreeMetric X) (hP : 0 < P) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (hRρ : ρ < 2 * R) (hk : 100 ≤ k) (hH : H ≤ k / 10^12)
    (hcard : k - H ≤ (Fintype.card I : ℝ))
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hlen : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (Fintype.card I : ℝ) * ρ ≤
      P * k / 100)
    (unmatched : Finset I) {u f : ℕ}
    (hcount : Fintype.card I = 2 * u + f + unmatched.card) (hf : (f : ℝ) < 7000 * H)
    (hu_sep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    {Q : Set X} (hQ : Q ⊆ indexedTreeSpan mark) (hQmeas : MeasurableSet Q)
    (hQfar : ∀ i ∈ unmatched, ∀ x ∈ Q, R + 7 * P < dist (mark i) x)
    (hQlen : (2 * (u : ℝ) + f) * ρ + 2 * P * u - 9 * P * f ≤
      (RealTree.lengthMeasure X Q).toReal)
    (hfree : ∀ g : Finset I, g ⊆ unmatched → g.card = 3 → ¬ CompactGroup mark ρ P g) : False := by
  have hnontriv : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hb : H ≤ k / 1000 := by
      refine hH.trans ?_
      norm_num
      linarith
    have hc : (1 : ℝ) < Fintype.card I := by linarith
    exact_mod_cast hc)
  let : Nontrivial I := hnontriv
  have hfar (i : I) (hi : i ∈ unmatched) (x : X) (hx : x ∈ Q) :
      ρ + P / 5 < dist (mark i) x := by linarith [hQfar i hi x hx]
  have hall (i : I) (_ : i ∈ unmatched) (j : I) (hne : j ≠ i) :
      ρ < dist (mark i) (mark j) := hRρ.trans (hsep hne.symm)
  obtain ⟨S⟩ := exists_cappedTerminalSites h mark hρ
  have hpack := S.separated_tip_length_budget h unmatched hu_sep hall hQ
    (fun i hi x hx => by linarith [hfar i hi x hx])
  have hcounts : (Fintype.card I : ℝ) = 2 * (u : ℝ) + f + unmatched.card := by exact_mod_cast hcount
  let V := P * k / 100 + 9 * P * f
  have hb : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal -
      (RealTree.lengthMeasure X Q).toReal - (unmatched.card : ℝ) * ρ ≤
        V - 2 * P * u := by
    have hc := congrArg (· * ρ) hcounts
    dsimp only [V]
    linarith
  have hv : 0 ≤ V - 2 * P * u := by
    have hnonneg : 0 ≤ ∑ i ∈ unmatched, (ρ - S.stemLength i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (S.stemLength_le i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hpack
    linarith
  have hpu : 0 ≤ 2 * P * u := by positivity
  have hv0 : 0 ≤ V := by linarith
  have hV : V < P * k / 90 := by
    have hfm : (f : ℝ) < 7000 * (k / 10^12) := hf.trans_le
      (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 7000))
    have hh := mul_lt_mul_of_pos_left hfm hP
    dsimp only [V]
    have hh' : P * (f : ℝ) < (7000 / (10 : ℝ)^12) * (P * k) := by
      apply hh.trans_eq
      ring
    have hpk : 0 < P * k := mul_pos hP (by linarith)
    norm_num at hh'
    linarith
  have hpair_bound : 2 * (u : ℝ) < k / 90 := by
    apply lt_of_mul_lt_mul_left _ hP.le
    linarith
  have hc := S.unmatched_card_le_of_isolated_regions h unmatched hu_sep hall hQ hQmeas
    (by positivity : 0 < P / 5) hv0 hfar (hb.trans (by linarith)) hfree
  have hlarge : 49 * k / 50 < (unmatched.card : ℝ) := by
    have hsmall : (7001 : ℝ) * H ≤ k / 1000 := by
      have hh := mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 7001)
      norm_num at hh
      linarith
    linarith
  exact TripleSelection.selection_numerical_contradiction hP (by linarith) hV hlarge hc

/-- The residual length contradiction at the scale used in the eventual proof. -/
theorem false_of_isolated_regions {mark : I → X} {R ρ P k H : ℝ}
    (h : TreeMetric X) (hP : 0 < P) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R + 3 * P / 2)
    (hRρ : ρ < 2 * R) (hk : 100 ≤ k) (hH : H ≤ k / 10^30)
    (hcard : k - H ≤ (Fintype.card I : ℝ))
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → 2 * R < dist (mark i) (mark j))
    (hlen : (RealTree.lengthMeasure X (indexedTreeSpan mark)).toReal - (Fintype.card I : ℝ) * ρ ≤
      P * k / 100)
    (unmatched : Finset I) {u f : ℕ}
    (hcount : Fintype.card I = 2 * u + f + unmatched.card) (hf : (f : ℝ) < 7000 * H)
    (hu_sep : (↑unmatched : Set I).Pairwise fun i j => 2 * ρ < dist (mark i) (mark j))
    {Q : Set X} (hQ : Q ⊆ indexedTreeSpan mark) (hQmeas : MeasurableSet Q)
    (hQfar : ∀ i ∈ unmatched, ∀ x ∈ Q, R + 7 * P < dist (mark i) x)
    (hQlen : (2 * (u : ℝ) + f) * ρ + 2 * P * u - 9 * P * f ≤
      (RealTree.lengthMeasure X Q).toReal)
    (hfree : ∀ g : Finset I, g ⊆ unmatched → g.card = 3 → ¬ CompactGroup mark ρ P g) : False := by
  have hscale : H ≤ k / 10^12 := by
    refine hH.trans ?_
    norm_num
    linarith only [hk]
  exact false_of_isolated_regions_of_rank_bound h hP hρ hρR hRρ hk hscale hcard
    hsep hlen unmatched hcount hf hu_sep hQ hQmeas hQfar hQlen hfree

end Burning.TripleSelectionGeometry
