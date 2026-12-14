/-
The short-core deep-set argument of V3, Appendix B.3.

The component geometry is formulated for finite spans.  The selection and
outside-mass statements use an explicit family of components, avoiding any
choice of a measurable enumeration of connected components.
-/
module

public import Burning.Explicit.LengthCore
public import Burning.Explicit.CoreDirectionMass
public import Burning.Explicit.DeepSetGeometry
public import Burning.Explicit.ShortCoreIntegral
public import Burning.Explicit.PriceSlack
public import Burning.Explicit.TwoBallMargin
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section

namespace Burning.ShortCoreDeepSets

open Set Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

/-- The points of a component at depth at least `1 - τ` from its attachment. -/
def deepSet {X : Type*} [PseudoMetricSpace X] (U : Set X) (o : X) (τ : ℝ) : Set X :=
  {z | z ∈ U ∧ 1 - τ ≤ dist o z}

/-- The scale condition on the deficit gives the small price error at every
radius used below. -/
private theorem scaled_defect_le {L δ τ r : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hscale : δ ≤ (τ / 4) ^ 2 * L)
    (hr : 0 < 1 - r) (hτr : τ / 4 ≤ 1 - r) :
    δ / (L * (1 - r)) ≤ τ / 4 := by
  rw [div_le_iff₀ (mul_pos hL hr)]
  have hfac : (τ / 4) ^ 2 ≤ (τ / 4) * (1 - r) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfac hL.le
  nlinarith only [hscale, hmul]

/-- The pointwise upper price estimate supplied by the quadratic primitive
bound. -/
private theorem price_upper {M : ℝ → ℝ} {L δ r : ℝ}
    (hM : Monotone M) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hquad : (1 - δ / L) * r ^ 2 ≤ PriceCalculus.primitive M r)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    M r ≤ 1 + r + δ / (L * (1 - r)) :=
  PriceSlack.price_le_one_add hM hr hL hδ hbudget hquad

/-- Everything outside the deep sets, including the core, lies in the ball
of radius `1 - 3h`, where `τ = 4h`. -/
theorem outside_deepSets_subset_closedBall
    {X ι : Type*} [MetricSpace X] {S C : Set X} (U : ι → Set X) (o : ι → X)
    {c : X} {τ : ℝ} (hc : c ∈ C) (ho : ∀ i, o i ∈ C)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y < τ / 4)
    (_hτ : 0 < τ) (hτsmall : τ ≤ 1) (hS : S ⊆ C ∪ ⋃ i, U i) :
    S \ ⋃ i, deepSet (U i) (o i) τ ⊆ closedBall c (1 - 3 * τ / 4) := by
  intro z hz
  rw [mem_closedBall]
  rcases hS hz.1 with hzC | hzU
  · have hdist : dist z c < τ / 4 := hdiam z hzC c hc
    linarith
  obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
  have hznot : z ∉ deepSet (U i) (o i) τ := by
    intro hzdeep
    exact hz.2 (mem_iUnion.mpr ⟨i, hzdeep⟩)
  have hdepth : dist (o i) z < 1 - τ := by
    by_contra! h
    exact hznot ⟨hzi, h⟩
  calc
    dist z c ≤ dist z (o i) + dist (o i) c := dist_triangle _ _ _
    _ ≤ (1 - τ) + τ / 4 := by
      rw [dist_comm z (o i)]
      exact (add_lt_add hdepth (hdiam (o i) (ho i) c hc)).le
    _ ≤ 1 - 3 * τ / 4 := by ring_nf; linarith

/-- The pointwise ball price bounds the mass outside all deep sets by two. -/
theorem outside_deepSets_mass_le_two
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] (σ : Measure X)
    [IsFiniteMeasure σ] {S C : Set X} (U : ι → Set X) (o : ι → X)
    {c : X} {τ L δ : ℝ} {M : ℝ → ℝ}
    (hc : c ∈ C) (ho : ∀ i, o i ∈ C)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y < τ / 4)
    (hτ : 0 < τ) (hτsmall : τ ≤ 1) (hS : S ⊆ C ∪ ⋃ i, U i)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hscale : δ ≤ (τ / 4) ^ 2 * L)
    (hM : Monotone M)
    (hprice : σ.real (closedBall c (1 - 3 * τ / 4)) ≤ M (1 - 3 * τ / 4))
    (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hquad : (1 - δ / L) * (1 - 3 * τ / 4) ^ 2 ≤
      PriceCalculus.primitive M (1 - 3 * τ / 4)) :
    σ.real (S \ ⋃ i, deepSet (U i) (o i) τ) ≤ 2 := by
  let r := 1 - 3 * τ / 4
  have hr : r ∈ Ioo (0 : ℝ) 1 := by dsimp [r]; constructor <;> linarith
  have hdef : δ / (L * (1 - r)) ≤ τ / 4 := by
    apply scaled_defect_le hL hτ hscale (sub_pos.mpr hr.2)
    dsimp [r]
    linarith
  have hu := price_upper hM hL hδ hbudget hquad hr
  calc
    σ.real (S \ ⋃ i, deepSet (U i) (o i) τ) ≤ σ.real (closedBall c r) :=
      measureReal_mono (outside_deepSets_subset_closedBall U o hc ho hdiam hτ hτsmall hS)
    _ ≤ M r := hprice
    _ ≤ 1 + r + δ / (L * (1 - r)) := hu
    _ ≤ 2 := by dsimp [r] at hdef ⊢; linarith

/-- If every deep set misses the `(1-τ)` proportion of its component length,
the outside-mass allowance contradicts the total mass when `τL ≥ 4`. -/
theorem exists_deepSet_mass
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (σ : Measure X) [IsFiniteMeasure σ] (Y U : ι → Set X) (a : ι → ℝ)
    {P : Set X} {L τ δ : ℝ}
    (hY : ∀ i, MeasurableSet (Y i)) (hYU : ∀ i, Y i ⊆ U i)
    (hUP : ∀ i, U i ⊆ P) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hLsum : ∑ i, a i = L) (hmass : L - δ ≤ σ.real P)
    (houtside : σ.real (P \ ⋃ i, Y i) ≤ 2)
    (hδ : δ < 2) (hτL : 4 ≤ τ * L) :
    ∃ i, (1 - τ) * a i ≤ σ.real (Y i) := by
  classical
  have hYdisj : Pairwise (Function.onFun Disjoint Y) := by
    intro i j hij
    exact (hdisj hij).mono (hYU i) (hYU j)
  have hYunion : σ.real (⋃ i, Y i) = ∑ i, σ.real (Y i) :=
    measureReal_iUnion_fintype hYdisj hY
  have hsplit : σ.real P = (∑ i, σ.real (Y i)) + σ.real (P \ ⋃ i, Y i) := by
    rw [← hYunion]
    have h := measureReal_add_sdiff (μ := σ) (t := P) (MeasurableSet.iUnion hY)
    rw [union_eq_self_of_subset_left (iUnion_subset fun i => (hYU i).trans (hUP i))] at h
    exact h.symm
  by_contra! h
  have hsum : (∑ i, σ.real (Y i)) ≤ (1 - τ) * L := by
    calc
      _ ≤ ∑ i, (1 - τ) * a i := Finset.sum_le_sum fun i _ => (h i).le
      _ = _ := by rw [← Finset.mul_sum, hLsum]
  linarith

/-- Convert the checked length-core component estimate to a real length. -/
theorem lengthCore_exterior_length_le_two
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (h : TreeMetric X) {S : Set X} (hS : IsCompact S)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, segment a b ⊆ S) {L : ℝ}
    (hL : RealTree.lengthMeasure X S = .ofReal L) (h2 : 2 ≤ L)
    {r x : X} (hr : r ∈ lengthCore S L) (hx : x ∈ S \ lengthCore S L) :
    (RealTree.lengthMeasure X (connectedComponentIn (S \ lengthCore S L) x)).toReal ≤ 2 := by
  have hle := measure_connectedComponentIn_lengthCore_compl_le h hS hconv hL h2 hr hx
  have hfin : RealTree.lengthMeasure X (connectedComponentIn (S \ lengthCore S L) x) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := RealTree.lengthMeasure X S)
    · rw [hL]
      exact ENNReal.ofReal_ne_top
    · exact measure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset)
  have hreal := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hle
  simpa using hreal

private theorem posPart_intervalIntegrable (M : ℝ → ℝ) (hM : Monotone M) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ max (1 - M s) 0) volume a b := by
  have hsub : IntervalIntegrable (fun s ↦ 1 - M s) volume a b :=
    intervalIntegrable_const.sub hM.intervalIntegrable
  exact ⟨hsub.1.pos_part, hsub.2.pos_part⟩

private theorem integral_posPart_le_const (M : ℝ → ℝ) (hM : Monotone M) {a b c : ℝ}
    (hab : a ≤ b) (hbound : ∀ s ∈ Ioo a b, max (1 - M s) 0 ≤ c) :
    (∫ s in a..b, max (1 - M s) 0) ≤ (b - a) * c := by
  calc
    (∫ s in a..b, max (1 - M s) 0) ≤ ∫ _s in a..b, c :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab
        (posPart_intervalIntegrable M hM a b) intervalIntegrable_const hbound
    _ = (b - a) * c := by simp

/-- The checked scalar integral with the global primitive budget in place of
an additional pointwise `M ≤ 1` assumption. -/
private theorem shortCore_bounds_of_budget (M : ℝ → ℝ) {J τ m : ℝ}
    (hM : Monotone M) (hM_nonneg : ∀ s, 0 ≤ M s)
    (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hτ : 0 ≤ τ)
    (hm : 1 + J - 3 * τ ≤ m)
    (hhalf : ∀ s ∈ Ioo (0 : ℝ) 1, 8 * τ < s → m / 2 ≤ M s)
    (hfull : ∀ s ∈ Ioo (0 : ℝ) 1, J < s → m ≤ M s) :
    J * (1 - J) / 2 ≤ 10 * τ ∧
      (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * τ := by
  have hJ_bound : J * (1 - J) / 2 ≤ 10 * τ := by
    by_cases hlarge : 1 ≤ 8 * τ
    · nlinarith [mul_nonneg hJ0 (sub_nonneg.mpr hJ1)]
    have hr1 : 8 * τ ≤ 1 := le_of_not_ge hlarge
    by_cases hJsmall : J ≤ 8 * τ
    · nlinarith [mul_nonneg hJ0 (sub_nonneg.mpr hJ1)]
    have hrJ : 8 * τ ≤ J := le_of_not_ge hJsmall
    have hinitial : 0 ≤ ∫ s in (0 : ℝ)..(8 * τ), M s :=
      intervalIntegral.integral_nonneg_of_forall (by positivity) fun s ↦ hM_nonneg s
    have hmiddle : (J - 8 * τ) * (m / 2) ≤ ∫ s in (8 * τ)..J, M s := by
      calc
        (J - 8 * τ) * (m / 2) = ∫ _s in (8 * τ)..J, m / 2 := by simp; ring
        _ ≤ ∫ s in (8 * τ)..J, M s :=
          intervalIntegral.integral_mono_on_of_le_Ioo hrJ intervalIntegrable_const
            hM.intervalIntegrable fun s hs ↦ hhalf s
              ⟨(by positivity : (0 : ℝ) ≤ 8 * τ).trans_lt hs.1, hs.2.trans_le hJ1⟩ hs.1
    have hlast : (1 - J) * m ≤ ∫ s in J..1, M s := by
      calc
        (1 - J) * m = ∫ _s in J..1, m := by simp
        _ ≤ ∫ s in J..1, M s :=
          intervalIntegral.integral_mono_on_of_le_Ioo hJ1 intervalIntegrable_const
            hM.intervalIntegrable fun s hs ↦ hfull s ⟨hJ0.trans_lt hs.1, hs.2⟩ hs.1
    have hsplit_middle :
        (∫ s in (0 : ℝ)..(8 * τ), M s) + (∫ s in (8 * τ)..J, M s) =
          ∫ s in (0 : ℝ)..J, M s :=
      intervalIntegral.integral_add_adjacent_intervals
        hM.intervalIntegrable hM.intervalIntegrable
    have hsplit_last :
        (∫ s in (0 : ℝ)..J, M s) + (∫ s in J..1, M s) =
          ∫ s in (0 : ℝ)..1, M s :=
      intervalIntegral.integral_add_adjacent_intervals
        hM.intervalIntegrable hM.intervalIntegrable
    change (∫ s in (0 : ℝ)..1, M s) ≤ 1 at hbudget
    have hcoarse : (8 * τ - J) * (m / 2) + (1 - 8 * τ) * m ≤ 1 := by
      have hmid_coef := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (J - 8 * τ) / 2)
      have hlast_coef := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hJ1)
      nlinarith
    have hτfactor : 0 ≤ τ * (3 - 5 * J / 2 + 12 * τ) := by
      apply mul_nonneg hτ
      nlinarith
    nlinarith
  refine ⟨hJ_bound, ?_⟩
  have hone : ∀ s, max (1 - M s) 0 ≤ 1 := by
    intro s
    exact max_le (by linarith [hM_nonneg s]) zero_le_one
  by_cases hlarge : 1 ≤ 8 * τ
  · have hbound : (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ (1 - 0) * 1 :=
      integral_posPart_le_const M hM zero_le_one fun s _hs ↦ hone s
    norm_num at hbound
    linarith
  have hr1 : 8 * τ ≤ 1 := le_of_not_ge hlarge
  have hr0 : 0 ≤ 8 * τ := by positivity
  by_cases hJsmall : J ≤ 8 * τ
  · have hfirst : (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) ≤
        (8 * τ - 0) * 1 :=
      integral_posPart_le_const M hM hr0 fun s _hs ↦ hone s
    have hlast : (∫ s in (8 * τ)..1, max (1 - M s) 0) ≤
        (1 - 8 * τ) * (3 * τ) := by
      apply integral_posPart_le_const M hM hr1
      intro s hs
      have hsJ : J < s := hJsmall.trans_lt hs.1
      have hdefect : 1 - M s ≤ 3 * τ := by
        have := hfull s ⟨(by positivity : (0 : ℝ) ≤ 8 * τ).trans_lt hs.1, hs.2⟩ hsJ
        linarith
      exact max_le hdefect (by linarith)
    have hsplit :
        (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) +
            (∫ s in (8 * τ)..1, max (1 - M s) 0) =
          ∫ s in (0 : ℝ)..1, max (1 - M s) 0 :=
      intervalIntegral.integral_add_adjacent_intervals
        (posPart_intervalIntegrable M hM 0 (8 * τ))
        (posPart_intervalIntegrable M hM (8 * τ) 1)
    nlinarith [sq_nonneg τ]
  have hrJ : 8 * τ ≤ J := le_of_not_ge hJsmall
  have hfirst : (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) ≤
      (8 * τ - 0) * 1 :=
    integral_posPart_le_const M hM hr0 fun s _hs ↦ hone s
  have hmiddle : (∫ s in (8 * τ)..J, max (1 - M s) 0) ≤
      (J - 8 * τ) * ((1 - J + 3 * τ) / 2) := by
    apply integral_posPart_le_const M hM hrJ
    intro s hs
    have hdefect : 1 - M s ≤ (1 - J + 3 * τ) / 2 := by
      have := hhalf s ⟨(by positivity : (0 : ℝ) ≤ 8 * τ).trans_lt hs.1, hs.2.trans_le hJ1⟩ hs.1
      linarith
    exact max_le hdefect (by linarith)
  have hlast : (∫ s in J..1, max (1 - M s) 0) ≤ (1 - J) * (3 * τ) := by
    apply integral_posPart_le_const M hM hJ1
    intro s hs
    have hdefect : 1 - M s ≤ 3 * τ := by
      have := hfull s ⟨hJ0.trans_lt hs.1, hs.2⟩ hs.1
      linarith
    exact max_le hdefect (by linarith)
  have hsplit_middle :
      (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) +
          (∫ s in (8 * τ)..J, max (1 - M s) 0) =
        ∫ s in (0 : ℝ)..J, max (1 - M s) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (posPart_intervalIntegrable M hM 0 (8 * τ))
      (posPart_intervalIntegrable M hM (8 * τ) J)
  have hsplit_last :
      (∫ s in (0 : ℝ)..J, max (1 - M s) 0) +
          (∫ s in J..1, max (1 - M s) 0) =
        ∫ s in (0 : ℝ)..1, max (1 - M s) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (posPart_intervalIntegrable M hM 0 J)
      (posPart_intervalIntegrable M hM J 1)
  have hB0 : 0 ≤ (1 - J + 3 * τ) / 2 := by linarith
  have hrelax : 0 ≤ 8 * τ * ((1 - J + 3 * τ) / 2) + 3 * J * τ := by
    positivity
  have hJτ : J * τ ≤ τ := by nlinarith
  nlinarith

/-- If the diameter radius exceeds one, only the half-mass interval is
needed. -/
private theorem shortCore_large_radius_integral (M : ℝ → ℝ) {J τ m : ℝ}
    (hM : Monotone M) (hM_nonneg : ∀ s, 0 ≤ M s) (hJ : 1 < J) (hτ : 0 ≤ τ)
    (hm : 1 + J - 3 * τ ≤ m)
    (hhalf : ∀ s ∈ Ioo (0 : ℝ) 1, 8 * τ < s → m / 2 ≤ M s) :
    (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * τ := by
  have hone : ∀ s, max (1 - M s) 0 ≤ 1 := by
    intro s
    exact max_le (by linarith [hM_nonneg s]) zero_le_one
  by_cases hlarge : 1 ≤ 8 * τ
  · have hbound : (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ (1 - 0) * 1 :=
      integral_posPart_le_const M hM zero_le_one fun s _hs ↦ hone s
    norm_num at hbound
    linarith
  have hr1 : 8 * τ ≤ 1 := le_of_not_ge hlarge
  have hr0 : 0 ≤ 8 * τ := by positivity
  have hfirst : (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) ≤
      (8 * τ - 0) * 1 := integral_posPart_le_const M hM hr0 fun s _hs ↦ hone s
  have hlast : (∫ s in (8 * τ)..1, max (1 - M s) 0) ≤
      (1 - 8 * τ) * (3 * τ / 2) := by
    apply integral_posPart_le_const M hM hr1
    intro s hs
    have h := hhalf s ⟨(by positivity : (0 : ℝ) ≤ 8 * τ).trans_lt hs.1, hs.2⟩ hs.1
    have hdefect : 1 - M s ≤ 3 * τ / 2 := by linarith
    exact max_le hdefect (by linarith)
  have hsplit :
      (∫ s in (0 : ℝ)..(8 * τ), max (1 - M s) 0) +
          (∫ s in (8 * τ)..1, max (1 - M s) 0) =
        ∫ s in (0 : ℝ)..1, max (1 - M s) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (posPart_intervalIntegrable M hM 0 (8 * τ))
      (posPart_intervalIntegrable M hM (8 * τ) 1)
  nlinarith [sq_nonneg τ]

/-- Geometric short-core conclusion for a selected nonempty compact deep set
in a finite component.  No short-core price estimate is assumed: both ball
lower bounds come from `hprice`, and all upper prices come from `hquad`. -/
theorem shortCore_deepSet_conclusion
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tree : TreeMetric X) (σ : Measure X) [IsFiniteMeasure σ]
    {n : ℕ} (sample : Fin (n + 1) → X) {Y : Set X} {o : X}
    {τ L δ : ℝ} {M : ℝ → ℝ}
    (hYcompact : IsCompact Y) (hYne : Y.Nonempty) (hYsub : Y ⊆ span sample)
    (ho : o ∈ span sample) (hdeep : ∀ z ∈ Y, 1 - τ ≤ dist o z)
    (ha : spanLength sample ≤ 2) (hmass : (1 - τ) * spanLength sample ≤ σ.real Y)
    (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 4) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hscale : δ ≤ (τ / 4) ^ 2 * L)
    (hM : Monotone M) (hM_nonneg : ∀ s, 0 ≤ M s)
    (hprice : ∀ z ∈ span sample, ∀ s ∈ Ioo (0 : ℝ) 1,
      σ.real (closedBall z s) ≤ M s)
    (hbudget : PriceCalculus.primitive M 1 ≤ 1)
    (hquad : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - δ / L) * s ^ 2 ≤ PriceCalculus.primitive M s) :
    ∃ x ∈ Y, ∃ y ∈ Y, ∃ J : ℝ,
      dist x y = 2 * J ∧ 0 ≤ J ∧
      spanLength sample - (1 - τ) - J ≤ 4 * τ ∧
      Y ⊆ closedBall x (8 * τ) ∪ closedBall y (8 * τ) ∧
      J * (1 - J) / 2 ≤ 10 * τ ∧
      (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * τ := by
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hYcompact.prod hYcompact).exists_isMaxOn
    (hYne.prod hYne) (continuous_fst.dist continuous_snd).continuousOn
  have hdiam : ∀ u ∈ Y, ∀ v ∈ Y, dist u v ≤ dist x y := by
    intro u hu v hv
    exact hmax (show (u, v) ∈ Y ×ˢ Y from ⟨hu, hv⟩)
  let J := dist x y / 2
  have hJ : dist x y = 2 * J := by dsimp [J]; ring
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hxspan : x ∈ span sample := hYsub hxy.1
  have hyspan : y ∈ span sample := hYsub hxy.2
  obtain ⟨z, hzseg, hxz, hzy⟩ := exists_point_on_segment_at_dist tree
    (a := x) (b := y) (t := J) hJ0 (by rw [hJ]; linarith)
  have hzspan : z ∈ span sample :=
    RealTree.segment_subset_span tree.1 (fun u v => ((treeMetric_iff X).mp tree u v).1)
      sample hxspan hyspan hzseg
  have hzy' : dist z y = J := by rw [hJ] at hzy; linarith
  have hmidcover : Y ⊆ closedBall z J := by
    refine TwoBallMargin.subset_closedBall_midpoint tree hxy.1 hxy.2 hdiam ?_ ?_
    · calc
        dist x z = J := hxz
        _ = dist x y / 2 := by rw [hJ]; ring
    · calc
        dist z y = J := hzy'
        _ = dist x y / 2 := by rw [hJ]; ring
  have hlength : 1 + J - τ ≤ spanLength sample :=
    deepSet_one_add_radius_sub_le_spanLength tree sample ho hYsub hxy.1 hxy.2 hJ hdeep
  have hJupper : J ≤ 1 + τ := by linarith
  have hpriceUpper : ∀ r ∈ Ioo (0 : ℝ) 1,
      M r ≤ 1 + r + δ / (L * (1 - r)) := by
    intro r hr
    exact price_upper hM hL hδ hbudget (hquad r hr) hr
  have hmidmass (hJs : J ≤ 1 - τ) : σ.real Y ≤ 1 + J + τ := by
    by_cases hJzero : J = 0
    · apply le_of_forall_pos_le_add
      intro ε hε
      let r := min (1 / 2 : ℝ) (ε / 2)
      have hr0 : 0 < r := by dsimp [r]; positivity
      have hr1 : r < 1 := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
      have hcover : Y ⊆ closedBall z r :=
        hmidcover.trans (closedBall_subset_closedBall (by rw [hJzero]; exact hr0.le))
      have hdef : δ / (L * (1 - r)) ≤ τ / 4 := by
        apply scaled_defect_le hL hτ hscale (sub_pos.mpr hr1)
        have hrhalf : r ≤ 1 / 2 := min_le_left _ _
        linarith
      calc
        σ.real Y ≤ σ.real (closedBall z r) := measureReal_mono hcover
        _ ≤ M r := hprice z hzspan r ⟨hr0, hr1⟩
        _ ≤ 1 + r + δ / (L * (1 - r)) := hpriceUpper r ⟨hr0, hr1⟩
        _ ≤ 1 + J + τ + ε := by
          rw [hJzero]
          have hrε : r ≤ ε / 2 := min_le_right _ _
          linarith
    · have hJpos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJzero)
      have hJr : J ∈ Ioo (0 : ℝ) 1 := ⟨hJpos, by linarith⟩
      have hdef : δ / (L * (1 - J)) ≤ τ / 4 := by
        apply scaled_defect_le hL hτ hscale (sub_pos.mpr hJr.2)
        linarith
      calc
        σ.real Y ≤ σ.real (closedBall z J) := measureReal_mono hmidcover
        _ ≤ M J := hprice z hzspan J hJr
        _ ≤ 1 + J + δ / (L * (1 - J)) := hpriceUpper J hJr
        _ ≤ 1 + J + τ := by linarith
  have hslack : spanLength sample - (1 - τ) - J ≤ 4 * τ := by
    by_cases hJs : J ≤ 1 - τ
    · have hmp := hmass.trans (hmidmass hJs)
      by_contra! hbad
      have hb : 0 < 1 - τ := by linarith
      have hmul := mul_lt_mul_of_pos_left (show 1 + J + 3 * τ < spanLength sample by linarith) hb
      have hnon : 0 ≤ τ * (1 - J - 3 * τ) := mul_nonneg hτ.le (by linarith)
      nlinarith only [hmp, hmul, hnon]
    · linarith
  have hcover : Y ⊆ closedBall x (8 * τ) ∪ closedBall y (8 * τ) :=
    deepSet_subset_two_closedBalls tree sample ho hYsub hxy.1 hxy.2 hJ hdeep hslack
  have hm : 1 + J - 3 * τ ≤ σ.real Y := by
    have hmul := mul_le_mul_of_nonneg_left hlength (by linarith : 0 ≤ 1 - τ)
    have hnon : 0 ≤ τ * (1 - J + τ) := mul_nonneg hτ.le (by linarith)
    nlinarith only [hmass, hmul, hnon]
  have hhalf : ∀ s ∈ Ioo (0 : ℝ) 1, 8 * τ < s → σ.real Y / 2 ≤ M s := by
    intro s hs hrs
    have hxball : σ.real (closedBall x (8 * τ)) ≤ M s :=
      (measureReal_mono (closedBall_subset_closedBall hrs.le)).trans (hprice x hxspan s hs)
    have hyball : σ.real (closedBall y (8 * τ)) ≤ M s :=
      (measureReal_mono (closedBall_subset_closedBall hrs.le)).trans (hprice y hyspan s hs)
    have hu := measureReal_union_le (μ := σ) (closedBall x (8 * τ)) (closedBall y (8 * τ))
    have hyu : σ.real Y ≤ σ.real (closedBall x (8 * τ) ∪ closedBall y (8 * τ)) :=
      measureReal_mono hcover
    linarith
  have hfull : ∀ s ∈ Ioo (0 : ℝ) 1, J < s → σ.real Y ≤ M s := by
    intro s hs hJs
    calc
      σ.real Y ≤ σ.real (closedBall z J) := measureReal_mono hmidcover
      _ ≤ σ.real (closedBall z s) := measureReal_mono (closedBall_subset_closedBall hJs.le)
      _ ≤ M s := hprice z hzspan s hs
  refine ⟨x, hxy.1, y, hxy.2, J, hJ, hJ0, hslack, hcover, ?_⟩
  by_cases hJ1 : J ≤ 1
  · exact shortCore_bounds_of_budget M hM hM_nonneg hbudget hJ0 hJ1 hτ.le hm hhalf hfull
  · have hJlarge : 1 < J := lt_of_not_ge hJ1
    constructor
    · nlinarith [mul_nonneg hJ0 (by linarith : 0 ≤ J - 1)]
    · exact shortCore_large_radius_integral M hM hM_nonneg hJlarge hτ.le hm hhalf

/-- The checked scalar interface can be used directly when its stronger
pointwise unit-price hypothesis is available. -/
theorem shortCore_checked_integral (M : ℝ → ℝ) {J τ m : ℝ}
    (hM : Monotone M) (hM_nonneg : ∀ s, 0 ≤ M s)
    (hM_le_one : ∀ s ∈ Ioo (0 : ℝ) 1, M s ≤ 1)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hτ : 0 ≤ τ)
    (hm : 1 + J - 3 * τ ≤ m)
    (hhalf : ∀ s, 8 * τ < s → m / 2 ≤ M s)
    (hfull : ∀ s, J < s → m ≤ M s) :
    J * (1 - J) / 2 ≤ 10 * τ ∧
      (∫ s in (0 : ℝ)..1, max (1 - M s) 0) ≤ 24 * τ :=
  ShortCoreIntegral.shortCore_bounds M hM hM_nonneg hM_le_one hJ0 hJ1 hτ hm hhalf hfull

end Burning.ShortCoreDeepSets
