module

public import Burning.Length
public import Burning.FiniteGeometry
public import Burning.PriceCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

namespace Burning.CompactMassBound

open Set Filter MeasureTheory BGW.ContinuumTrees
open Burning Burning.PriceCalculus
open scoped Topology

universe u

/-- The finite atomic mass estimate. The ambient measure is carried by a finite
set of atoms inside the finite span, and the price is integrable up to the
radius in question. -/
@[expose] def FiniteAtomicEstimate {X : Type u} [MetricSpace X] [MeasurableSpace X] : Prop :=
  ∀ (M : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → X) (ν : Measure X) [IsFiniteMeasure ν]
    (atoms : Finset X) {r : ℝ},
    (↑atoms : Set X) ⊆ span x → ν (↑atoms : Set X)ᶜ = 0 →
    0 < r → 2 * r ≤ spanLength x → IntervalIntegrable M volume 0 r →
    (∀ y ∈ span x, ∀ s ∈ Ioo 0 r, (ν (Metric.closedBall y s)).toReal ≤ M s) →
    (ν univ).toReal * r ^ 2 ≤ spanLength x * primitive M r

private noncomputable def snapToNet {X : Type*} [MetricSpace X] (ξ : ℝ) (base : X)
    (centres : List X) (w : X) : X := by
  classical
  exact match centres with
  | [] => base
  | c :: tail => if w ∈ Metric.ball c ξ then c else snapToNet ξ base tail w

private theorem measurable_snapToNet {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ξ : ℝ) (base : X) (centres : List X) : Measurable (snapToNet ξ base centres) := by
  classical
  induction centres with
  | nil => exact measurable_const
  | cons c tail ih =>
    have heq : snapToNet ξ base (c :: tail) =
        (fun w => if dist w c < ξ then c else snapToNet ξ base tail w) := by
      funext w
      simp only [snapToNet, Metric.mem_ball]
    rw [heq]
    exact Measurable.ite (Metric.isOpen_ball (x := c) (ε := ξ)).measurableSet
      (measurable_const (a := c)) ih


private theorem snapToNet_mem {X : Type*} [MetricSpace X] (ξ : ℝ) (base : X)
    (centres : List X) (y : X) : snapToNet ξ base centres y ∈ base :: centres := by
  classical
  induction centres with
  | nil => simp [snapToNet]
  | cons c tail ih =>
    by_cases h : y ∈ Metric.ball c ξ
    · simp [snapToNet, h]
    · rw [snapToNet, ite_eq_right h]
      rcases List.mem_cons.mp ih with hc | ht
      · exact List.mem_cons.mpr (Or.inl hc)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem _ ht))

private theorem snapToNet_dist {X : Type*} [MetricSpace X] (ξ : ℝ) (base : X)
    (centres : List X) {y : X} (h : ∃ c ∈ centres, y ∈ Metric.ball c ξ) :
    dist y (snapToNet ξ base centres y) ≤ ξ := by
  classical
  induction centres with
  | nil => simp at h
  | cons c tail ih =>
    by_cases hc : y ∈ Metric.ball c ξ
    · simpa only [snapToNet, ite_eq_left hc] using (Metric.mem_ball.mp hc).le
    · rw [snapToNet, ite_eq_right hc]
      refine ih ?_
      obtain ⟨d, hd, hyd⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact False.elim (hc hyd)
      · exact ⟨d, hd, hyd⟩

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [BorelSpace X]

/-- At a fixed smaller radius, adjoin a near-maximizing sample to a finite net and apply the finite
estimate to the measure pushed onto the finite net. -/
private theorem shifted_bound {M : ℝ → ℝ} (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ]
    (hprice : ∀ x s, s ∈ Ioo 0 1 → (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hfinite : FiniteAtomicEstimate (X := X)) {L r' ξ : ℝ} (hLength : LengthLE (univ : Set X) L)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume)
    (hr' : 0 < r') (hξ : 0 < ξ) (hrξ : r' + ξ < 1)
    {m : ℕ} (y : Fin (m + 1) → X) (hy : 2 * r' ≤ spanLength y) :
    (σ univ).toReal * r' ^ 2 ≤
      L * (primitive M (r' + ξ) - primitive M ξ) := by
  classical
  obtain ⟨t, -, ht, hcover⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls hξ
  let base : X := Classical.choice inferInstance
  let u := insert base ht.toFinset
  have hu : 0 < u.card := Finset.card_pos.mpr ⟨base, Finset.mem_insert_self _ _⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  let a : Fin (n + 1) → X := fun i => (u.equivFin.symm (Fin.cast hn.symm i)).val
  have hau : (u : Set X) ⊆ span a := by
    intro w hw
    let i := Fin.cast hn (u.equivFin ⟨w, hw⟩)
    have hi : a i = w := by simp [a, i]
    exact hi ▸ RealTree.sample_mem_span a i
  let z := Fin.append a y
  have haz (i : Fin (n + 1)) : a i ∈ span z := by
    rw [← Fin.append_left a y i]
    exact RealTree.sample_mem_span z _
  have hyz (i : Fin (m + 1)) : y i ∈ span z := by
    rw [← Fin.append_right a y i]
    exact RealTree.sample_mem_span z _
  have hay : spanLength y ≤ spanLength z :=
    ((lengthLE_span_iff h z (spanLength z)).mpr le_rfl) m y hyz
  have hzL : spanLength z ≤ L := hLength (n + 1 + m) z (fun _ => mem_univ _)
  let p := snapToNet ξ base u.toList
  have hp : Measurable p := measurable_snapToNet ξ base u.toList
  have huSpan : (↑u : Set X) ⊆ span z := by
    intro w hw
    let i := Fin.cast hn (u.equivFin ⟨w, hw⟩)
    have hi : a i = w := by simp [a, i]
    exact hi ▸ haz i
  have hp_move (w : X) : dist w (p w) ≤ ξ := by
    obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hcover (mem_univ w))
    have hcu : c ∈ u := Finset.mem_insert_of_mem (ht.mem_toFinset.mpr hc)
    exact snapToNet_dist ξ base u.toList ⟨c, Finset.mem_toList.mpr hcu, hwc⟩
  let ν := Measure.map p σ
  have hνmass : (ν univ).toReal = (σ univ).toReal := by
    dsimp only [ν]
    rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
  have hνsupport : ν (↑u : Set X)ᶜ = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply hp u.finite_toSet.measurableSet.compl]
    have hpre : p ⁻¹' (↑u : Set X)ᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      apply hw
      rcases List.mem_cons.mp (snapToNet_mem ξ base u.toList w) with hb | ht
      · change p w = base at hb
        rw [hb]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_toList.mp ht
    rw [hpre, measure_empty]
  have hνprice : ∀ q ∈ span z, ∀ s ∈ Ioo 0 r',
      (ν (Metric.closedBall q s)).toReal ≤ M (s + ξ) := by
    intro q hq s hs
    have hpre : p ⁻¹' Metric.closedBall q s ⊆ Metric.closedBall q (s + ξ) := by
      intro w hw
      change p w ∈ Metric.closedBall q s at hw
      rw [Metric.mem_closedBall] at hw ⊢
      calc
        dist w q ≤ dist w (p w) + dist (p w) q := dist_triangle w (p w) q
        _ ≤ ξ + s := add_le_add (hp_move w) hw
        _ = s + ξ := add_comm _ _
    dsimp only [ν]
    rw [Measure.map_apply hp Metric.isClosed_closedBall.measurableSet]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre)).trans
      (hprice q (s + ξ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hMnonneg (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 ≤ M s :=
    ENNReal.toReal_nonneg.trans (hprice base s hs)
  have hξ1 : ξ < 1 := by linarith
  have h0 : IntervalIntegrable M volume 0 ξ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hξ.le).mpr
      (hInt.mono_set (Ioo_subset_Ioo_right hξ1.le))
  have h1 : IntervalIntegrable M volume ξ (r' + ξ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (hInt.mono_set fun s hs => ⟨by linarith [hs.1], hs.2.trans hrξ⟩)
  have hintShift : IntervalIntegrable (fun s => M (s + ξ)) volume 0 r' := by
    simpa only [sub_self, add_sub_cancel_right] using h1.comp_add_right ξ
  have hfin := hfinite (fun s => M (s + ξ)) z ν u huSpan hνsupport hr' (hy.trans hay) hintShift hνprice
  rw [hνmass] at hfin
  have hshift : primitive (fun s => M (s + ξ)) r' =
      primitive M (r' + ξ) - primitive M ξ := by
    dsimp only [primitive]
    rw [intervalIntegral.integral_comp_add_right]
    simp only [zero_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1]
    ring
  rw [hshift] at hfin
  have hint : 0 ≤ primitive M (r' + ξ) - primitive M ξ := by
    rw [← hshift]
    exact intervalIntegral.integral_nonneg hr'.le fun s hs =>
      hMnonneg (s + ξ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hfin.trans (mul_le_mul_of_nonneg_right hzL hint)

/-- The compact extension of the finite mass estimate. `hmax` records the near-maximizing finite
samples implicit in taking `L` to be the length (the supremum of finite-span lengths). -/
theorem mass_bound_of_finite {M : ℝ → ℝ} (h : TreeMetric X)
    (σ : Measure X) [IsFiniteMeasure σ]
    (hprice : ∀ x s, s ∈ Ioo 0 1 → (σ (Metric.closedBall x s)).toReal ≤ M s)
    (hInt : IntegrableOn M (Ioo (0 : ℝ) 1) volume) (hfinite : FiniteAtomicEstimate (X := X))
    {L r : ℝ} (hLength : LengthLE (univ : Set X) L)
    (hmax : ∀ a < L, ∃ (n : ℕ) (x : Fin (n + 1) → X), a < spanLength x)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrL : 2 * r ≤ L) :
    (σ univ).toReal * r ^ 2 ≤ L * primitive M r := by
  have hinterval : IntervalIntegrable M volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt
  have hIcc : IntegrableOn M (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hinterval
  have hF : ContinuousOn (primitive M) (Icc 0 1) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := M) (μ := volume)
      (by simpa only [uIcc_of_le zero_le_one] using hIcc)
    change ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, M t) (Icc 0 1)
    simpa only [uIcc_of_le zero_le_one] using hcont
  have hsmaller (q : ℝ) (hq : q ∈ Ioo 0 r) :
      (σ univ).toReal * q ^ 2 ≤ L * primitive M q := by
    obtain ⟨m, y, hy⟩ := hmax (2 * q) (by linarith [hq.1, hq.2])
    have hF0 : Tendsto (primitive M) (𝓝[>] 0) (𝓝 (primitive M 0)) := by
      exact ((continuousWithinAt_Icc_iff_Ici zero_lt_one).mp
        (hF 0 ⟨le_rfl, zero_le_one⟩)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hFq : Tendsto (fun ξ : ℝ => primitive M (q + ξ)) (𝓝[>] 0)
        (𝓝 (primitive M q)) := by
      have hc : ContinuousAt (primitive M) q :=
        (hF q ⟨hq.1.le, hq.2.le.trans hr1⟩).continuousAt
          (Icc_mem_nhds hq.1 (hq.2.trans_le hr1))
      have hadd_top : Tendsto (fun ξ : ℝ => q + ξ) (𝓝 0) (𝓝 (q + 0)) :=
        tendsto_const_nhds.add tendsto_id
      have hadd : Tendsto (fun ξ : ℝ => q + ξ) (𝓝[>] 0) (𝓝 q) := by
        simpa only [add_zero] using hadd_top.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp hadd
    have hlim : Tendsto (fun ξ : ℝ =>
        L * (primitive M (q + ξ) - primitive M ξ)) (𝓝[>] 0)
        (𝓝 (L * primitive M q)) := by
      convert tendsto_const_nhds.mul (hFq.sub hF0) using 1
      simp [primitive]
    apply ge_of_tendsto hlim
    have hlt : Iio (1 - q) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hq.2, hr1]))
    filter_upwards [self_mem_nhdsWithin, hlt] with ξ hξ hξlt
    exact shifted_bound h σ hprice hfinite hLength hInt hq.1 hξ
      (by have hξlt' : ξ < 1 - q := hξlt; linarith) y hy.le
  have hsquare : Tendsto (fun q : ℝ => (σ univ).toReal * q ^ 2) (𝓝[<] r)
      (𝓝 ((σ univ).toReal * r ^ 2)) := by
    simpa only [id_eq] using
      (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have hFr : Tendsto (primitive M) (𝓝[Ioo 0 r] r) (𝓝 (primitive M r)) :=
    (hF r ⟨hr.le, hr1⟩).mono fun q hq => ⟨hq.1.le, hq.2.le.trans hr1⟩
  rw [nhdsWithin_Ioo_eq_nhdsLT hr] at hFr
  have hRlim : Tendsto (fun q => L * primitive M q) (𝓝[<] r)
      (𝓝 (L * primitive M r)) := tendsto_const_nhds.mul hFr
  apply le_of_tendsto_of_tendsto hsquare hRlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with q hqr hq
  exact hsmaller q ⟨hq, hqr⟩

end Burning.CompactMassBound
