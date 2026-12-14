module

public import Burning.TreeBridge
public import Mathlib.MeasureTheory.Measure.Portmanteau

public section

namespace Burning

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Weak convergence of finite measures gives the open-set Portmanteau estimate,
including varying total masses. Mathlib exposes the corresponding estimate for
probability measures; normalization and convergence of mass give the finite version. -/
theorem le_liminf_measure_open_of_tendsto_finite {Ω ι : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {μ : FiniteMeasure Ω} {μs : ι → FiniteMeasure Ω}
    (μs_lim : Tendsto μs l (𝓝 μ)) {G : Set Ω} (G_open : IsOpen G) :
    (μ : Measure Ω) G ≤ l.liminf fun i => (μs i : Measure Ω) G := by
  by_cases hμ : μ = 0
  · subst μ
    simp
  have hnorm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto μs_lim hμ) G_open
  have hmass : Tendsto (fun i => ((μs i).mass : ℝ≥0∞)) l (𝓝 (μ.mass : ℝ≥0∞)) :=
    ENNReal.tendsto_coe.mpr μs_lim.mass
  calc
    (μ : Measure Ω) G = (μ.mass : ℝ≥0∞) * (μ.normalize : Measure Ω) G := by
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure G,
        ← μ.normalize.ennreal_coeFn_eq_coeFn_toMeasure G, μ.self_eq_mass_mul_normalize,
        ENNReal.coe_mul]
    _ ≤ (μ.mass : ℝ≥0∞) * l.liminf (fun i => ((μs i).normalize : Measure Ω) G) :=
      by gcongr
    _ = (l.liminf fun i => ((μs i).mass : ℝ≥0∞)) *
        l.liminf (fun i => ((μs i).normalize : Measure Ω) G) := by rw [hmass.liminf_eq]
    _ ≤ l.liminf (fun i => ((μs i).mass : ℝ≥0∞) * ((μs i).normalize : Measure Ω) G) :=
      ENNReal.le_liminf_mul
    _ = l.liminf fun i => (μs i : Measure Ω) G := by
      congr 1
      ext i
      rw [← (μs i).ennreal_coeFn_eq_coeFn_toMeasure G,
        ← (μs i).normalize.ennreal_coeFn_eq_coeFn_toMeasure G,
        (μs i).self_eq_mass_mul_normalize, ENNReal.coe_mul]

/-- The numerical exclusion used before applying the mass bound in §4.4.
The one-ball alternative is incompatible with `16 < B ≤ L_*`. -/
theorem two_lt_length_of_mass_packing {B LStar L : ℝ}
    (hB : 16 < B) (hBL : B ≤ LStar) (hpack : LStar ≤ 2 * max 1 (4 * L)) :
    2 < L := by
  rcases le_total 1 (4 * L) with h | h
  · rw [max_eq_right h] at hpack
    nlinarith
  · rw [max_eq_left h] at hpack
    nlinarith

/-- The mass--length squeeze at `r = 1` in §4.4.
Here `massBound` is the conclusion of the mass-bound lemma and `packing`
combines the half-radius packing bound with `M (1/2) ≤ 2`. -/
theorem mass_length_squeeze {B LStar L I : ℝ}
    (hB : 16 < B) (hBL : B ≤ LStar) (hpack : LStar ≤ 2 * max 1 (4 * L))
    (hmass : LStar ≤ L * I) (hI : I ≤ 1) (hlength : L ≤ LStar) :
    L = LStar ∧ B ≤ L ∧ I = 1 := by
  have hL : 2 < L := two_lt_length_of_mass_packing hB hBL hpack
  have hLI : L * I ≤ L := by nlinarith
  have hEq : L = LStar := le_antisymm hlength (by linarith)
  subst LStar
  have hI0 : 0 ≤ I := by nlinarith
  refine ⟨rfl, hBL, ?_⟩
  by_contra hne
  have : I < 1 := lt_of_le_of_ne hI hne
  nlinarith

/-- Positive slack turns a uniform one-sided distance error into an inclusion
of the limit closed ball in the approximating open balls. -/
theorem eventually_closedBall_preimage_subset_ball {ι Θ X : Type*} {Y : ι → Type*}
    [MetricSpace X] [∀ i, MetricSpace (Y i)]
    {l : Filter ι} {q : ∀ i, Θ → Y i} {x : Θ → X} {t : Θ} {ε r u : ℝ}
    (hru : r + ε < u)
    (happrox : ∀ᶠ i in l, ∀ s y, dist (q i s) (q i y) ≤ dist (x s) (x y) + ε) :
    ∀ᶠ i in l, x ⁻¹' Metric.closedBall (x t) r ⊆ q i ⁻¹' Metric.ball (q i t) u := by
  filter_upwards [happrox] with i hi y hy
  have hy' : dist (x y) (x t) ≤ r := by
    simpa only [mem_preimage, Metric.mem_closedBall, dist_comm (x t) (x y)] using hy
  simp only [mem_preimage, Metric.mem_ball]
  calc
    dist (q i y) (q i t) ≤ dist (x y) (x t) + ε := hi y t
    _ ≤ r + ε := add_le_add hy' (le_refl ε)
    _ < u := hru

/-- The non-strict companion for an open source ball and a closed target ball. -/
theorem eventually_ball_preimage_subset_closedBall {ι Θ X : Type*} {Y : ι → Type*}
    [MetricSpace X] [∀ i, MetricSpace (Y i)]
    {l : Filter ι} {q : ∀ i, Θ → Y i} {x : Θ → X} {t : Θ} {ε r u : ℝ}
    (hru : r + ε ≤ u)
    (happrox : ∀ᶠ i in l, ∀ s y, dist (q i s) (q i y) ≤ dist (x s) (x y) + ε) :
    ∀ᶠ i in l, x ⁻¹' Metric.ball (x t) r ⊆ q i ⁻¹' Metric.closedBall (q i t) u := by
  filter_upwards [happrox] with i hi y hy
  have hy' : dist (x y) (x t) < r := by
    simpa only [mem_preimage, Metric.mem_ball, dist_comm (x t) (x y)] using hy
  simp only [mem_preimage, Metric.mem_closedBall]
  calc
    dist (q i y) (q i t) ≤ dist (x y) (x t) + ε := hi y t
    _ ≤ r + ε := add_le_add hy'.le (le_refl ε)
    _ ≤ u := hru

/-- §4.4 ball transfer. The intermediate open ball `u` supplies the slack used
both by Portmanteau and by the eventual metric approximation. -/
theorem map_closedBall_le_liminf_approx_closedBall {ι Θ X : Type*} {Y : ι → Type*}
    [Nonempty Θ] [MetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [∀ i, MetricSpace (Y i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ν : FiniteMeasure Θ} {νs : ι → FiniteMeasure Θ} (νs_lim : Tendsto νs l (𝓝 ν))
    {q : ∀ i, Θ → Y i} {x : Θ → X} (hx : Continuous x) {t : Θ} {r u v : ℝ}
    (hru : r < u) (_huv : u < v)
    (happrox : ∀ᶠ i in l, ∀ s y,
      dist (q i s) (q i y) ≤ dist (x s) (x y) + (v - u)) :
    Measure.map x (ν : Measure Θ) (Metric.closedBall (x t) r) ≤
      l.liminf fun i => (νs i : Measure Θ) (q i ⁻¹' Metric.closedBall (q i t) v) := by
  have hopen : IsOpen (x ⁻¹' Metric.ball (x t) u) := Metric.isOpen_ball.preimage hx
  have hport := le_liminf_measure_open_of_tendsto_finite νs_lim hopen
  have hsub : ∀ᶠ i in l, x ⁻¹' Metric.ball (x t) u ⊆
      q i ⁻¹' Metric.closedBall (q i t) v := by
    have hε : u + (v - u) ≤ v := by simp
    exact eventually_ball_preimage_subset_closedBall hε happrox
  calc
    Measure.map x (ν : Measure Θ) (Metric.closedBall (x t) r) =
        (ν : Measure Θ) (x ⁻¹' Metric.closedBall (x t) r) :=
      Measure.map_apply hx.measurable Metric.isClosed_closedBall.measurableSet
    _ ≤ (ν : Measure Θ) (x ⁻¹' Metric.ball (x t) u) :=
      measure_mono (preimage_mono (Metric.closedBall_subset_ball hru))
    _ ≤ l.liminf (fun i => (νs i : Measure Θ) (x ⁻¹' Metric.ball (x t) u)) := hport
    _ ≤ l.liminf fun i => (νs i : Measure Θ) (q i ⁻¹' Metric.closedBall (q i t) v) :=
      liminf_le_liminf (hsub.mono fun i hi => measure_mono hi)

/-- With a convergent price bound, `map_closedBall_le_liminf_approx_closedBall`
gives the advertised closed-ball estimate for the pushed-forward limit measure. -/
theorem map_closedBall_le_of_tendsto_price {ι Θ X : Type*} {Y : ι → Type*}
    [Nonempty Θ] [MetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [∀ i, MetricSpace (Y i)]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ν : FiniteMeasure Θ} {νs : ι → FiniteMeasure Θ} (νs_lim : Tendsto νs l (𝓝 ν))
    {q : ∀ i, Θ → Y i} {x : Θ → X} (hx : Continuous x) {t : Θ} {r u v : ℝ}
    (hru : r < u) (huv : u < v)
    (happrox : ∀ᶠ i in l, ∀ s y,
      dist (q i s) (q i y) ≤ dist (x s) (x y) + (v - u))
    {price : ι → ℝ≥0∞} {limit : ℝ≥0∞}
    (hprice : ∀ᶠ i in l, (νs i : Measure Θ) (q i ⁻¹' Metric.closedBall (q i t) v) ≤ price i)
    (hlim : Tendsto price l (𝓝 limit)) :
    Measure.map x (ν : Measure Θ) (Metric.closedBall (x t) r) ≤ limit := by
  calc
    Measure.map x (ν : Measure Θ) (Metric.closedBall (x t) r) ≤
        l.liminf fun i => (νs i : Measure Θ) (q i ⁻¹' Metric.closedBall (q i t) v) :=
      map_closedBall_le_liminf_approx_closedBall νs_lim hx hru huv happrox
    _ ≤ l.liminf price := liminf_le_liminf hprice
    _ = limit := hlim.liminf_eq

end Burning
