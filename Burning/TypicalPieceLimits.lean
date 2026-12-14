module

public import Burning.ContourPriceLimit
import Mathlib.Data.Fintype.EquivFin

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceCalculus PriceDiagonal
open scoped ENNReal Interval Topology

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- A typical mass and its bounded piece length have vanishing difference as
the capacity radius tends to one and the relative tolerance tends to zero. -/
theorem tendsto_mass_sub_length_of_typical {mass length tolerance radius : ℕ → ℝ}
    {C : ℝ} (hlen : ∀ i, length i ∈ Icc 0 C) (ht : Tendsto tolerance atTop (𝓝 0))
    (hr : Tendsto radius atTop (𝓝 1))
    (hLower : ∀ i, (1 - tolerance i) * (length i / radius i^2) ≤ mass i)
    (hUpper : ∀ i, mass i ≤ length i / radius i^2) :
    Tendsto (fun i => mass i - length i) atTop (𝓝 0) := by
  have hsmall_mul (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun i => length i * g i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun i => C * ‖g i‖) (fun i => norm_nonneg _) (fun i => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (hlen i).1]
      exact mul_le_mul_of_nonneg_right (hlen i).2 (norm_nonneg _)
    · simpa only [norm_zero, mul_zero] using hg.norm.const_mul C
  have hinv : Tendsto (fun i => 1 / radius i^2) atTop (𝓝 1) := by
    have hpow : Tendsto (fun i => radius i^2) atTop (𝓝 1) := by simpa using hr.pow 2
    simpa only [one_div, inv_one] using hpow.inv₀ one_ne_zero
  have hu : Tendsto (fun i => length i * (1 / radius i^2 - 1)) atTop (𝓝 0) :=
    hsmall_mul _ (by simpa only [sub_self] using hinv.sub_const 1)
  have htol : Tendsto (fun i => 1 - tolerance i) atTop (𝓝 1) := by
    simpa only [sub_zero] using ht.const_sub 1
  have hl : Tendsto (fun i => length i * ((1 - tolerance i) * (1 / radius i^2) - 1)) atTop (𝓝 0) :=
    hsmall_mul _ (by simpa only [mul_one, sub_self] using (htol.mul hinv).sub_const 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i => ?_) (fun i => ?_)
  · have hh := sub_le_sub_right (hLower i) (length i)
    convert hh using 1
    ring
  · have hh := sub_le_sub_right (hUpper i) (length i)
    convert hh using 1
    ring

/-- A sequence of typical finite pieces has a subsequential limit of its
limiting length, classified by the common limiting price. -/
theorem exists_classified_piece_limit
    {m : ℕ → ℕ} (tree : ∀ i, TreeMetric (X i)) (sample : ∀ i, Fin (m i + 1) → X i)
    {B : ℝ} (hB : 16 < B) (hlo : ∀ i, B ≤ spanLength (sample i))
    {cap : NNReal} (hcap : ∀ i, 2 * spanLength (sample i) ≤ (cap : ℝ))
    {J : ℕ → Type*} [∀ i, Fintype (J i)]
    (atom : ∀ i, J i → X i) (weight : ∀ i, J i → NNReal)
    (hatom : ∀ i j, atom i j ∈ span (sample i)) {massCap : NNReal}
    (hMassCap : ∀ i, ∑ j, weight i j ≤ massCap)
    (herror : Tendsto (fun i => ((∑ j, weight i j : NNReal) : ℝ) - spanLength (sample i))
      atTop (𝓝 0))
    (A : ℕ → ℝ → ℝ) (M : Radius → ℝ) (hM : Monotone M) (hM0 : ∀ r, 0 ≤ M r)
    (hRight : ∀ r, ContinuousWithinAt M (Ici r) r)
    (hPriceLim : ∀ r : Radius, ContinuousAt M r → Tendsto (fun i => A i r) atTop (𝓝 (M r)))
    (hIntegral : IntervalIntegrable (extendOpenPrice M) volume 0 1)
    (hI1 : primitive (extendOpenPrice M) 1 ≤ 1)
    (hball : ∀ r : Radius, ∀ᶠ i in atTop, ∀ x ∈ span (sample i),
      (contourAtomicMeasure (atom i) (weight i)).toMeasure (closedBall x r) ≤ ENNReal.ofReal (A i r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ c : ContourPieceLimit (fun i => span (sample (φ i))) (fun i => spanLength (sample (φ i))),
        ((∀ r : Radius, M r = 2 * (r : ℝ)) ∧ 0 ≤ c.limitLength ∧
          ∃ e : Icc (0 : ℝ) c.limitLength → Coding.Space c.limitHeight,
            Isometry e ∧ Function.Surjective e) ∨
        ((∀ r : Radius, M r = 1) ∧
          ∃ q : ℕ, 0 < q ∧ c.limitLength = (q : ℝ) ∧
            ∃ tip : Fin q → Coding.Space c.limitHeight, ∀ i j, i ≠ j → dist (tip i) (tip j) = 2) := by
  obtain ⟨height, points, ν, g, μ, φ, L, hφ, himage, hmetric, hmap, hh, hμ, _, _, _, _,
    hL, hLI, hLength, hTotal⟩ :=
    exists_span_mass_contour_limit tree sample hlo hcap atom weight hatom hMassCap herror
  let c : ContourPieceLimit (fun i => span (sample (φ i))) (fun i => spanLength (sample (φ i))) :=
    ⟨height ∘ φ, fun i => points (φ i), g, L, fun i => himage (φ i),
      fun i => hmetric (φ i), hh, hL⟩
  refine ⟨φ, hφ, c, ?_⟩
  let σ : Measure (Coding.Space g) := Measure.map (Coding.projection g) (μ : Measure unitInterval)
  have hp : ClosedBallPrice σ (extendOpenPrice M) := by
    apply closedBallPrice_of_contour_limit (height ∘ φ) (fun i => points (φ i))
      (fun i => hmetric (φ i)) hh hμ (fun i => A (φ i)) M hM hM0 hRight
      (fun r hr => (hPriceLim r hr).comp hφ.tendsto_atTop)
    intro r
    filter_upwards [hφ.tendsto_atTop.eventually (hball r)] with i hi t
    rw [hmap i]
    exact hi _ ((himage (φ i)).subset (mem_range_self t))
  let : IsFiniteMeasure σ := inferInstanceAs (IsFiniteMeasure
    (Measure.map (Coding.projection g) (μ : Measure unitInterval)))
  let T := ContourCompactness.treeMetric_codingSpace g
  obtain ⟨hlen, _, hshape⟩ := mass_length_and_rigidity_of_price T σ hp
    (monotoneOn_extendOpenPrice hM) hIntegral hI1 hB hLI.1 hLength hTotal
  have hL0 : 0 ≤ L := by linarith [hLI.1]
  rcases hshape with ⟨⟨u, v, huv⟩, _, hprice⟩ | ⟨_, tips, htn, _, _, hsep, _, _, _, hcard, hprice⟩
  · left
    refine ⟨fun r => (extendOpenPrice_apply M r.property).symm.trans (hprice r r.property), hL0, ?_⟩
    have he : dist u v = L := by
      have hm := RealTree.lengthMeasure_segment T.1 ((treeMetric_iff _).mp T u v).1
      rw [← huv, hlen] at hm
      simpa only [ENNReal.toReal_ofReal hL0, ENNReal.toReal_ofReal dist_nonneg] using
        (congrArg ENNReal.toReal hm).symm
    change ∃ e : Icc (0 : ℝ) L → Coding.Space g, Isometry e ∧ Function.Surjective e
    rw [← he]
    exact exists_interval_isometry_of_univ_eq_segment T huv
  · right
    refine ⟨fun r => (extendOpenPrice_apply M r.property).symm.trans (hprice r r.property),
      tips.card, Finset.card_pos.mpr htn, ?_, ?_⟩
    · rw [hlen] at hcard
      simpa only [ENNReal.toReal_ofReal hL0, ENNReal.toReal_natCast] using congrArg ENNReal.toReal hcard
    · let e := tips.equivFin.symm
      exact ⟨fun i => (e i : Coding.Space g), fun i j hij =>
        hsep (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he)))⟩

/-- One subsequential limit fixes the common price and therefore the shape of
every subsequential limit. The resulting bounds hold uniformly over typical pieces. -/
theorem eventually_typical_shapes_of_common_price
    {I : ℕ → Type*} {Y : (n : ℕ) → I n → Type*} [∀ n j, MetricSpace (Y n j)]
    (piece : ∀ n j, Set (Y n j)) (length : ∀ n, I n → ℝ) (M : Radius → ℝ)
    (hne : ∀ᶠ n in atTop, Nonempty (I n))
    (hextract : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : (i : ℕ) → I (φ i),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ c : ContourPieceLimit (fun i => piece (φ (ψ i)) (p (ψ i)))
          (fun i => length (φ (ψ i)) (p (ψ i))),
        ((∀ r : Radius, M r = 2 * (r : ℝ)) ∧ 0 ≤ c.limitLength ∧
          ∃ e : Icc (0 : ℝ) c.limitLength → Coding.Space c.limitHeight,
            Isometry e ∧ Function.Surjective e) ∨
        ((∀ r : Radius, M r = 1) ∧
          ∃ q : ℕ, 0 < q ∧ c.limitLength = (q : ℝ) ∧
            ∃ tip : Fin q → Coding.Space c.limitHeight, ∀ i j, i ≠ j → dist (tip i) (tip j) = 2))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (∀ δ > 0, ∀ᶠ n in atTop, ∀ j, length n j - Metric.diam (piece n j) < δ) ∨
    (∀ᶠ n in atTop, ∀ j, ∃ marks : Finset (Y n j), (marks : Set (Y n j)) ⊆ piece n j ∧
      (1 - ε / 4) * length n j ≤ (marks.card : ℝ) ∧
      (marks : Set (Y n j)).Pairwise (fun a b => 2 - ε / 2 ≤ dist a b)) := by
  have different (hi : ∀ r : Radius, M r = 2 * (r : ℝ)) (hs : ∀ r : Radius, M r = 1) : False := by
    let r : Radius := ⟨1/4, by constructor <;> norm_num⟩
    have he := (hi r).symm.trans (hs r)
    norm_num [r] at he
  obtain ⟨φ, hφ, hφN⟩ := extraction_of_frequently_atTop hne.frequently
  obtain ⟨_, _, _, ⟨hi, _⟩ | ⟨hs, _⟩⟩ := hextract φ hφ fun i => Classical.choice (hφN i)
  · left
    intro δ hδ
    refine eventually_typical_interval_deficit piece length (fun ψ hψ p => ?_) hδ
    obtain ⟨θ, hθ, c, ⟨_, hc⟩ | ⟨hs, _⟩⟩ := hextract ψ hψ p
    · exact ⟨θ, hθ, c, hc⟩
    · exact (different hi hs).elim
  · right
    refine eventually_typical_star_marks piece length (fun ψ hψ p => ?_) hε hε₁
    obtain ⟨θ, hθ, c, ⟨hi, _⟩ | ⟨_, hc⟩⟩ := hextract ψ hψ p
    · exact (different hi hs).elim
    · exact ⟨θ, hθ, c, hc⟩

end Burning
