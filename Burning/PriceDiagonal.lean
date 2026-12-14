/-
Diagonal selection for the monotone price functions used in §4.3.

The rational radii are indexed by a countable type.  Their uniformly enlarged
bounds give a compact countable product, hence one subsequence converging at
all rational radii.  The right-continuous regularization of its limit also
captures convergence at every continuity point.
-/
module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

namespace Burning.PriceDiagonal

open Filter Set
open scoped ENNReal Topology

/-- A radius in the open parameter interval. -/
abbrev Radius := ↥(Ioo (0 : ℝ) 1)

/-- A rational radius in the open parameter interval. -/
abbrev RationalRadius := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}

/-- The right-continuous version of a function on rational radii. -/
noncomputable def regularize (L : RationalRadius → ℝ) (x : Radius) : ℝ :=
  sInf (L '' {q : RationalRadius | (x : ℝ) < (q : ℝ)})

private lemma rational_above_nonempty (x : Radius) :
    {q : RationalRadius | (x : ℝ) < (q : ℝ)}.Nonempty := by
  obtain ⟨q, hxq, hq1⟩ := exists_rat_btwn x.property.2
  exact ⟨⟨q, ⟨x.property.1.trans hxq, hq1⟩⟩, hxq⟩

private lemma bddBelow_regularizing_values (L : RationalRadius → ℝ)
    (hL0 : ∀ q, 0 ≤ L q) (x : Radius) :
    BddBelow (L '' {q : RationalRadius | (x : ℝ) < (q : ℝ)}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, _hq, rfl⟩
  exact hL0 q

private lemma zero_le_regularize (L : RationalRadius → ℝ) (hL0 : ∀ q, 0 ≤ L q)
    (x : Radius) : 0 ≤ regularize L x := by
  apply le_csInf ((rational_above_nonempty x).image L)
  rintro _ ⟨q, _hq, rfl⟩
  exact hL0 q

private lemma regularize_le (L : RationalRadius → ℝ) (hL0 : ∀ q, 0 ≤ L q)
    (x : Radius) {q : RationalRadius} (hxq : (x : ℝ) < (q : ℝ)) :
    regularize L x ≤ L q :=
  csInf_le (bddBelow_regularizing_values L hL0 x) (mem_image_of_mem L hxq)

private lemma regularize_mono (L : RationalRadius → ℝ) (hL0 : ∀ q, 0 ≤ L q) :
    Monotone (regularize L) := by
  intro x y hxy
  apply csInf_le_csInf (bddBelow_regularizing_values L hL0 x)
    ((rational_above_nonempty y).image L)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, (show (x : ℝ) ≤ y from hxy).trans_lt hq, rfl⟩

private lemma regularize_rightContinuous (L : RationalRadius → ℝ)
    (hL0 : ∀ q, 0 ≤ L q) (x : Radius) :
    ContinuousWithinAt (regularize L) (Ici x) x := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le (regularize_mono L hL0 hy)
  · intro b hb
    have hb' : sInf (L '' {q : RationalRadius | (x : ℝ) < (q : ℝ)}) < b := hb
    obtain ⟨z, hz, hzb⟩ := exists_lt_of_csInf_lt
      ((rational_above_nonempty x).image L) hb'
    rcases hz with ⟨q, hq, rfl⟩
    let q' : Radius := ⟨(q : ℝ), q.property⟩
    have hxq' : x < q' := hq
    filter_upwards [Ico_mem_nhdsGE hxq'] with y hy
    exact (regularize_le L hL0 y hy.2).trans_lt hzb



/-- A sequence converging at the continuity points of a monotone limit
converges almost everywhere for every measure with null singletons. -/
theorem ae_tendsto_of_monotone {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.NullSingletonClass μ]
    {u : ℕ → α → ℝ} {M : α → ℝ} (hM : Monotone M)
    (hconv : ∀ x, ContinuousAt M x → Tendsto (fun n ↦ u n x) atTop (𝓝 (M x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (M x)) := by
  filter_upwards [hM.countable_not_continuousAt.ae_notMem μ] with x hx
  exact hconv x (not_not.mp hx)

/-- **Fatou bound after a.e. convergence.**  If every lower integral of the
nonnegative real parts is at most `C`, the same is true for the limit. -/
theorem lintegral_ofReal_le_of_tendsto_ae {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {u : ℕ → α → ℝ} {M : α → ℝ} {C : ℝ≥0∞}
    (hmeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (u n x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (M x)))
    (hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (u n x) ∂μ ≤ C) :
    ∫⁻ x, ENNReal.ofReal (M x) ∂μ ≤ C := by
  calc
    (∫⁻ x, ENNReal.ofReal (M x) ∂μ) =
        ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (u n x)) atTop ∂μ := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [hlim] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le' hmeas
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- **Abstract Helly selection for prices.**  Nonnegative functions which are
monotone on `(0,1)` and eventually bounded at each radius have a subsequence
converging at all rational radii.  The right-continuous regularization of the
rational limit is nonnegative and monotone, and the same subsequence converges
to it at each of its continuity points. -/
theorem exists_price_subsequence_limit (A : ℕ → ℝ → ℝ)
    (hmono : ∀ n, MonotoneOn (A n) (Ioo (0 : ℝ) 1))
    (hnonneg : ∀ n x, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ A n x)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ᶠ n in atTop, A n x ≤ C) :
    ∃ (φ : ℕ → ℕ) (L : RationalRadius → ℝ) (M : Radius → ℝ),
      StrictMono φ ∧
      (∀ q : RationalRadius, Tendsto (fun n ↦ A (φ n) (q : ℝ)) atTop (𝓝 (L q))) ∧
      Monotone L ∧ (∀ q : RationalRadius, 0 ≤ L q) ∧ Monotone M ∧ (∀ x : Radius, 0 ≤ M x) ∧
      (∀ x : Radius, ContinuousWithinAt M (Ici x) x) ∧
      (∀ x : Radius, ContinuousAt M x →
        Tendsto (fun n ↦ A (φ n) (x : ℝ)) atTop (𝓝 (M x))) := by
  classical
  have hbdd (q : RationalRadius) : BddAbove (range fun n ↦ A n (q : ℝ)) := by
    obtain ⟨C, hC⟩ := hbound (q : ℝ) q.property
    exact (Filter.isBoundedUnder_of_eventually_le hC).bddAbove_range
  choose B hB using hbdd
  let K : Set (RationalRadius → ℝ) := pi univ fun q ↦ Icc 0 (B q)
  have hK : IsCompact K := isCompact_univ_pi fun _q ↦ isCompact_Icc
  let u : ℕ → (RationalRadius → ℝ) := fun n q ↦ A n (q : ℝ)
  have hu (n : ℕ) : u n ∈ K := by
    intro q _hq
    exact ⟨hnonneg n (q : ℝ) q.property, hB q ⟨n, rfl⟩⟩
  obtain ⟨L, hLK, φ, hφ, hLu⟩ := hK.tendsto_subseq hu
  have hlim (q : RationalRadius) :
      Tendsto (fun n ↦ A (φ n) (q : ℝ)) atTop (𝓝 (L q)) := by
    simpa only [u, Function.comp_def] using
      (continuous_apply q).continuousAt.tendsto.comp hLu
  have hL0 (q : RationalRadius) : 0 ≤ L q := (hLK q (mem_univ q)).1
  have hLmono : Monotone L := by
    intro q r hqr
    exact le_of_tendsto_of_tendsto' (hlim q) (hlim r) fun n ↦
      hmono (φ n) q.property r.property (Rat.cast_le.mpr hqr)
  refine ⟨φ, L, regularize L, hφ, hlim, hLmono, hL0,
    regularize_mono L hL0, zero_le_regularize L hL0,
    regularize_rightContinuous L hL0, ?_⟩
  intro x hx
  apply tendsto_order.2
  constructor
  · intro a ha
    have hev : ∀ᶠ y in 𝓝[<] x, a < regularize L y :=
      (hx.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds ha)
    obtain ⟨y, hay, hyx⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨p, hyp, hpx⟩ := exists_rat_btwn (show (y : ℝ) < x from hyx)
    let p' : RationalRadius :=
      ⟨p, ⟨y.property.1.trans hyp, hpx.trans x.property.2⟩⟩
    have haLp : a < L p' := hay.trans_le (regularize_le L hL0 y hyp)
    filter_upwards [(hlim p').eventually (Ioi_mem_nhds haLp)] with n hn
    exact hn.trans_le (hmono (φ n) p'.property x.property hpx.le)
  · intro b hb
    have hb' : sInf (L '' {q : RationalRadius | (x : ℝ) < (q : ℝ)}) < b := hb
    obtain ⟨z, hz, hzb⟩ := exists_lt_of_csInf_lt
      ((rational_above_nonempty x).image L) hb'
    rcases hz with ⟨q, hq, rfl⟩
    filter_upwards [(hlim q).eventually (Iio_mem_nhds hzb)] with n hn
    exact (hmono (φ n) x.property q.property hq.le).trans_lt hn

end Burning.PriceDiagonal
