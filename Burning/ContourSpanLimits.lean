module

public import Burning.Geometry.Tour
public import Burning.ContourCompactness
public import Burning.Length
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

public section

namespace Burning

open Set Filter MeasureTheory BGW.ContinuumTrees BGW.MetricMeasure
open scoped Topology ENNReal

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]

/-- Same-time distances of actual finite spans transfer the limiting length
bound to the compact real tree coded by the limit height. -/
theorem lengthLE_coding_limit_of_span_contours {m : ℕ → ℕ}
    (tree : ∀ i, TreeMetric (X i)) (sample : ∀ i, Fin (m i + 1) → X i)
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (himage : ∀ i, Set.range (points i) = span (sample i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {limitHeight : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 limitHeight))
    {limitLength : ℝ} (hL : Tendsto (fun i => spanLength (sample i)) atTop (𝓝 limitLength)) :
    LengthLE (Set.univ : Set (Coding.Space limitHeight)) limitLength := by
  let Y (i : ℕ) := ↥(span (sample i))
  let : ∀ i, MetricSpace (Y i) := fun _ => inferInstanceAs (MetricSpace ↥(span (sample _)))
  let : ∀ i, CompactSpace (Y i) := fun i =>
    isCompact_iff_compactSpace.mp (RealTree.isCompact_span (tree i).1
      (fun a b => ((treeMetric_iff _).mp (tree i) a b).1) (sample i))
  have hconv i (a : X i) (ha : a ∈ span (sample i)) (b : X i) (hb : b ∈ span (sample i)) :
      RealTree.segment a b ⊆ span (sample i) :=
    RealTree.segment_subset_span (tree i).1
      (fun a b => ((treeMetric_iff _).mp (tree i) a b).1) (sample i) ha hb
  have htree i : TreeMetric (Y i) := treeMetric_subtype (tree i) (hconv i)
  have hbound i : LengthLE (Set.univ : Set (Y i)) (spanLength (sample i)) :=
    (lengthLE_subtype_iff (hconv i)).mpr ((lengthLE_span_iff (tree i) _ _).mpr le_rfl)
  refine lengthLE_of_matrix_limits (ContourCompactness.treeMetric_codingSpace limitHeight)
    htree hL hbound ?_
  intro n p
  have hSurj := Coding.projection_surjective limitHeight
  choose time htime using fun j => hSurj (p j)
  let inputs (i : ℕ) (j : Fin (n + 1)) : Y i :=
    ⟨points i (time j), (himage i).subset ⟨time j, rfl⟩⟩
  refine ⟨inputs, tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_⟩
  change Tendsto (fun i => dist (points i (time j)) (points i (time k))) atTop
    (𝓝 (dist (p j) (p k)))
  rw [← htime j, ← htime k, Coding.dist_projection]
  simpa only [hmetric] using ContourCompactness.tendsto_codingDist hh (time j) (time k)

omit [∀ i, CompactSpace (X i)] in
/-- The path maps of the original finite spans satisfy the metric
approximation needed to move the lifted measures to the limit. -/
theorem eventually_span_contour_distance_le
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {limitHeight : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 limitHeight))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s t,
      dist (points i s) (points i t) ≤
      dist (Coding.projection limitHeight s) (Coding.projection limitHeight t) + ε := by
  simpa only [Coding.dist_projection, hmetric] using
    ContourCompactness.eventually_dist_projection_le hh hε

/-- Uniformly bounded finite spans admit jointly convergent contour heights and
input lengths along a single subsequence. The limiting tree is the coded tree
of the limiting height, with length at most the limiting input length. -/
theorem exists_span_contour_subsequence {m : ℕ → ℕ}
    (tree : ∀ i, TreeMetric (X i)) (sample : ∀ i, Fin (m i + 1) → X i)
    {cap : NNReal} {lower : ℝ}
    (hlo : ∀ i, lower ≤ spanLength (sample i))
    (hcap : ∀ i, 2 * spanLength (sample i) ≤ (cap : ℝ)) :
    ∃ (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
      (limitHeight : C(unitInterval, ℝ)) (φ : ℕ → ℕ) (limitLength : ℝ),
      StrictMono φ ∧ (∀ i, Set.range (points i) = span (sample i)) ∧
      (∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t)) ∧
      Tendsto (height ∘ φ) atTop (𝓝 limitHeight) ∧
      (∀ t, 0 ≤ limitHeight t) ∧ limitHeight 0 = 0 ∧ limitHeight 1 = 0 ∧
      Tendsto (fun i => spanLength (sample (φ i))) atTop (𝓝 limitLength) ∧
      limitLength ∈ Icc lower ((cap : ℝ) / 2) ∧
      LengthLE (Set.univ : Set (Coding.Space limitHeight)) limitLength := by
  choose height points hLip hnonneg hzero hone himage hmetric using
    fun i => span_normalized_contour (tree i) (sample i) (hcap i)
  have hbound (i : ℕ) (t : unitInterval) : |height i t| ≤ (cap : ℝ) := by
    have h := (hLip i).dist_le_mul t 0
    rw [hzero i, Real.dist_eq, sub_zero] at h
    have hdist : dist t 0 ≤ (1 : ℝ) := by
      change dist t.val (0 : ℝ) ≤ 1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact t.property.2
    calc
      _ ≤ (cap : ℝ) * dist t (0 : unitInterval) := h
      _ ≤ (cap : ℝ) * 1 := mul_le_mul_of_nonneg_left hdist cap.property
      _ = _ := mul_one _
  obtain ⟨limitHeight, ψ, hψ, hheight⟩ :=
    ContourCompactness.exists_tendsto_subseq height (cap : ℝ) cap hbound hLip
  have hmem i : spanLength (sample (ψ i)) ∈ Icc lower ((cap : ℝ) / 2) :=
    ⟨hlo _, by linarith [hcap (ψ i)]⟩
  obtain ⟨limitLength, hlimitLength, χ, hχ, hlength⟩ := isCompact_Icc.tendsto_subseq hmem
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hheight' : Tendsto (height ∘ φ) atTop (𝓝 limitHeight) :=
    hheight.comp hχ.tendsto_atTop
  have hpointwise (t : unitInterval) :
      Tendsto (fun i => height (φ i) t) atTop (𝓝 (limitHeight t)) :=
    ((continuous_eval_const t).tendsto _).comp hheight'
  have hlimitNonneg (t : unitInterval) : 0 ≤ limitHeight t :=
    ge_of_tendsto (hpointwise t) (Eventually.of_forall fun i => hnonneg (φ i) t)
  have hlimitZero : limitHeight 0 = 0 := by
    apply tendsto_nhds_unique (hpointwise 0)
    simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hlimitOne : limitHeight 1 = 0 := by
    apply tendsto_nhds_unique (hpointwise 1)
    simpa only [hone] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  refine ⟨height, points, limitHeight, φ, limitLength, hφ, himage, hmetric, hheight',
    hlimitNonneg, hlimitZero, hlimitOne, hlength, hlimitLength, ?_⟩
  exact lengthLE_coding_limit_of_span_contours
    (fun i => tree (φ i)) (fun i => sample (φ i)) (height ∘ φ) (fun i => points (φ i))
    (fun i => himage (φ i)) (fun i => hmetric (φ i)) hheight' hlength

private noncomputable def contourDirac {Ω : Type*} [MeasurableSpace Ω] (x : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac x, inferInstance⟩

/-- A finite atomic measure with a nonnegative real weight at each indexed atom. -/
noncomputable def contourAtomicMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (atom : ι → Ω) (weight : ι → NNReal) : FiniteMeasure Ω :=
  ∑ i, weight i • contourDirac (atom i)

/-- Forgetting finiteness gives the sum of weighted Dirac measures. -/
theorem contourAtomicMeasure_toMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (atom : ι → Ω) (weight : ι → NNReal) :
    (contourAtomicMeasure atom weight).toMeasure = ∑ i, (weight i : ℝ≥0∞) • Measure.dirac (atom i) := by
  rw [contourAtomicMeasure, FiniteMeasure.toMeasure_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [FiniteMeasure.toMeasure_smul]
  rfl

/-- Mapping a finite atomic measure moves its indexed atoms and preserves their weights. -/
theorem contourAtomicMeasure_map {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype ι] {f : Ω → Ξ} (hf : Measurable f) (atom : ι → Ω) (weight : ι → NNReal) :
    (contourAtomicMeasure atom weight).map f = contourAtomicMeasure (f ∘ atom) weight := by
  let push := FiniteMeasure.mapHom hf
  change push (contourAtomicMeasure atom weight) = _
  simp only [contourAtomicMeasure, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_dirac' hf (atom i)

/-- The total mass of a finite atomic measure is the sum of its weights. -/
theorem contourAtomicMeasure_mass {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (atom : ι → Ω) (weight : ι → NNReal) :
    (contourAtomicMeasure atom weight).mass = ∑ i, weight i := by
  apply ENNReal.coe_inj.mp
  rw [FiniteMeasure.ennreal_mass, contourAtomicMeasure, FiniteMeasure.toMeasure_sum]
  rw [Measure.coe_finsetSum, Finset.sum_apply, ENNReal.ofNNReal_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [FiniteMeasure.toMeasure_smul]
  change ((weight i) • Measure.dirac (atom i)) univ = _
  simp

/-- Select one visit to each atom and lift exactly its mass through the
contour map. Multiple indices at the same atom remain separate summands. -/
theorem exists_contourAtomicMeasure_lift {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {path : unitInterval → Ω} (hpath : Measurable path) (atom : ι → Ω) (weight : ι → NNReal)
    (hvisit : ∀ i, atom i ∈ Set.range path) :
    ∃ ν : FiniteMeasure unitInterval, ν.map path = contourAtomicMeasure atom weight ∧
      ν.mass = ∑ i, weight i := by
  classical
  choose time htime using hvisit
  refine ⟨contourAtomicMeasure time weight, ?_, contourAtomicMeasure_mass time weight⟩
  let push := FiniteMeasure.mapHom hpath
  change push (contourAtomicMeasure time weight) = _
  simp only [contourAtomicMeasure, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply FiniteMeasure.toMeasure_injective
  change (Measure.dirac (time i)).map path = Measure.dirac (atom i)
  rw [Measure.map_dirac' hpath, htime]

/-- A sequence of finite measures on the fixed compact time interval with
uniformly bounded mass has a weakly convergent subsequence. -/
theorem exists_tendsto_subseq_interval_measure (ν : ℕ → FiniteMeasure unitInterval)
    {C : NNReal} (hC : ∀ i, (ν i).mass ≤ C) :
    ∃ μ : FiniteMeasure unitInterval, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧ μ.mass ≤ C := by
  let pair (i : ℕ) := ((ν i).mass, (ν i).normalize)
  have hcompact : IsCompact ((Icc 0 C) ×ˢ (Set.univ : Set (ProbabilityMeasure unitInterval))) :=
    isCompact_Icc.prod isCompact_univ
  have hpair (i : ℕ) : pair i ∈ (Icc 0 C) ×ˢ (Set.univ : Set (ProbabilityMeasure unitInterval)) :=
    ⟨⟨by positivity, hC i⟩, Set.mem_univ _⟩
  obtain ⟨limit, _hlimit, φ, hφ, hpairLim⟩ := hcompact.tendsto_subseq hpair
  let μ := limit.1 • limit.2.toFiniteMeasure
  have hmass := (continuous_fst.tendsto limit).comp hpairLim
  have hprob := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto limit.2
  have hfinite := hprob.comp ((continuous_snd.tendsto limit).comp hpairLim)
  have hμ : Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
    change Tendsto (fun i => ν (φ i)) atTop _
    convert hmass.smul hfinite using 1
    funext i
    exact (ν (φ i)).self_eq_mass_smul_normalize
  exact ⟨μ, φ, hφ, hμ, le_of_tendsto hμ.mass (Eventually.of_forall fun i => hC (φ i))⟩

omit [∀ i, CompactSpace (X i)] in
/-- Lift each finite collection of atoms to the contour's time interval,
then extract a weakly convergent subsequence of the lifts. -/
theorem exists_weak_subseq_of_contourAtomicMeasures
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {A : ℕ → Type*} [∀ i, Fintype (A i)]
    (points : ∀ i, C(unitInterval, X i)) (atom : ∀ i, A i → X i) (weight : ∀ i, A i → NNReal)
    (hvisit : ∀ i j, atom i j ∈ Set.range (points i)) {C : NNReal}
    (hC : ∀ i, ∑ j, weight i j ≤ C) :
    ∃ (ν : ℕ → FiniteMeasure unitInterval) (μ : FiniteMeasure unitInterval) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧ μ.mass ≤ C ∧
      (∀ i, (ν i).map (points i) = contourAtomicMeasure (atom i) (weight i)) ∧
      ∀ i, (ν i).mass = ∑ j, weight i j := by
  choose ν hmap hmass using fun i =>
    exists_contourAtomicMeasure_lift (points i).continuous.measurable (atom i) (weight i) (hvisit i)
  obtain ⟨μ, φ, hφ, hμ, hmassBound⟩ := exists_tendsto_subseq_interval_measure ν
    (fun i => (hmass i).trans_le (hC i))
  exact ⟨ν, μ, φ, hφ, hμ, hmassBound, hmap, hmass⟩

omit [∀ i, CompactSpace (X i)] in
/-- Pass an upper bound on the actual finite-span balls to a smaller closed
ball in the limit coded tree, through the common time interval. -/
theorem span_contour_limit_ball_bound
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {ν : ℕ → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (hμ : Tendsto ν atTop (𝓝 μ)) {r u v : ℝ} (hru : r < u) (huv : u < v)
    {price : ℕ → ℝ≥0∞} {limit : ℝ≥0∞} (hlim : Tendsto price atTop (𝓝 limit))
    (hbound : ∀ᶠ i in atTop, ∀ x : X i,
      ((ν i).map (points i)).toMeasure (Metric.closedBall x v) ≤ price i)
    (x : Coding.Space g) :
    Measure.map (Coding.projection g) (μ : Measure unitInterval) (Metric.closedBall x r) ≤ limit := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective g x
  have hprice : ∀ᶠ i in atTop,
      (ν i : Measure unitInterval) (points i ⁻¹' Metric.closedBall (points i t) v) ≤ price i := by
    filter_upwards [hbound] with i hi
    have h := hi (points i t)
    rw [FiniteMeasure.toMeasure_map,
      Measure.map_apply (points i).continuous.measurable Metric.isClosed_closedBall.measurableSet] at h
    exact h
  exact map_closedBall_le_of_tendsto_price hμ (Coding.continuous_projection g) hru huv
    (eventually_span_contour_distance_le height points hmetric hh (sub_pos.mpr huv)) hprice hlim

omit [∀ i, CompactSpace (X i)] in
/-- Bounds at a sequence of larger radii tending to the right-limit price
imply the bound for the desired closed ball. -/
theorem span_contour_limit_ball_bound_of_right_limits
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
    (hmetric : ∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t))
    {g : C(unitInterval, ℝ)} (hh : Tendsto height atTop (𝓝 g))
    {ν : ℕ → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (hμ : Tendsto ν atTop (𝓝 μ)) {r : ℝ} (radii : ℕ → ℝ)
    (hradii : ∀ j, r < radii j)
    (price : ℕ → ℕ → ℝ≥0∞) (limPrice : ℕ → ℝ≥0∞) {targetPrice : ℝ≥0∞}
    (hpriceLim : ∀ j, Tendsto (price j) atTop (𝓝 (limPrice j)))
    (htarget : Tendsto limPrice atTop (𝓝 targetPrice))
    (hbound : ∀ j, ∀ᶠ i in atTop, ∀ x : X i,
      ((ν i).map (points i)).toMeasure (Metric.closedBall x (radii j)) ≤ price j i)
    (x : Coding.Space g) :
    Measure.map (Coding.projection g) (μ : Measure unitInterval) (Metric.closedBall x r) ≤ targetPrice := by
  apply ge_of_tendsto' htarget
  intro j
  exact span_contour_limit_ball_bound height points hmetric hh hμ
    (r := r) (u := (r + radii j) / 2) (v := radii j) (by linarith [hradii j]) (by linarith [hradii j])
    (hpriceLim j) (hbound j) x

/-- Weak convergence retains total mass after pushing forward along the
limit contour. The input weights may differ from their span lengths by an
error tending to zero. -/
theorem contour_limit_total_mass {g : C(unitInterval, ℝ)}
    {ν : ℕ → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (hμ : Tendsto ν atTop (𝓝 μ)) {length : ℕ → ℝ} {limitLength : ℝ}
    (hL : Tendsto length atTop (𝓝 limitLength))
    (herror : Tendsto (fun i => ((ν i).mass : ℝ) - length i) atTop (𝓝 0)) :
    (Measure.map (Coding.projection g) (μ : Measure unitInterval) Set.univ).toReal = limitLength := by
  have hmass : Tendsto (fun i => ((ν i).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
  have hEq : (μ.mass : ℝ) - limitLength = 0 := tendsto_nhds_unique (hmass.sub hL) herror
  rw [Measure.map_apply (Coding.continuous_projection g).measurable MeasurableSet.univ,
    Set.preimage_univ, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  linarith

/-- Joint extraction for finite-span contours and their atomic masses.
The limit measure is concentrated on the limit coded tree and its total
mass is the limit of the input span lengths when the input mass error
tends to zero. -/
theorem exists_span_mass_contour_limit
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {m : ℕ → ℕ} (tree : ∀ i, TreeMetric (X i)) (sample : ∀ i, Fin (m i + 1) → X i)
    {cap : NNReal} {lower : ℝ}
    (hlo : ∀ i, lower ≤ spanLength (sample i))
    (hcap : ∀ i, 2 * spanLength (sample i) ≤ (cap : ℝ))
    {A : ℕ → Type*} [∀ i, Fintype (A i)]
    (atom : ∀ i, A i → X i) (weight : ∀ i, A i → NNReal)
    (hatom : ∀ i j, atom i j ∈ span (sample i)) {massCap : NNReal}
    (hMassCap : ∀ i, ∑ j, weight i j ≤ massCap)
    (herror : Tendsto (fun i => ((∑ j, weight i j : NNReal) : ℝ) - spanLength (sample i))
      atTop (𝓝 0)) :
    ∃ (height : ℕ → C(unitInterval, ℝ)) (points : ∀ i, C(unitInterval, X i))
      (ν : ℕ → FiniteMeasure unitInterval) (g : C(unitInterval, ℝ))
      (μ : FiniteMeasure unitInterval) (φ : ℕ → ℕ) (limitLength : ℝ),
      StrictMono φ ∧ (∀ i, Set.range (points i) = span (sample i)) ∧
      (∀ i s t, Coding.codingDist (height i) s t = dist (points i s) (points i t)) ∧
      (∀ i, (ν i).map (points (φ i)) = contourAtomicMeasure (atom (φ i)) (weight (φ i))) ∧
      Tendsto (height ∘ φ) atTop (𝓝 g) ∧ Tendsto ν atTop (𝓝 μ) ∧ μ.mass ≤ massCap ∧
      (∀ t, 0 ≤ g t) ∧ g 0 = 0 ∧ g 1 = 0 ∧
      Tendsto (fun i => spanLength (sample (φ i))) atTop (𝓝 limitLength) ∧
      limitLength ∈ Icc lower ((cap : ℝ) / 2) ∧
      LengthLE (Set.univ : Set (Coding.Space g)) limitLength ∧
      (Measure.map (Coding.projection g) (μ : Measure unitInterval) Set.univ).toReal = limitLength := by
  obtain ⟨height, points, g, ψ, limitLength, hψ, himage, hmetric, hheight, hnonneg,
    hzero, hone, hlength, hlimitLength, hlengthBound⟩ :=
    exists_span_contour_subsequence tree sample hlo hcap
  have hvisit (i : ℕ) (j : A (ψ i)) : atom (ψ i) j ∈ Set.range (points (ψ i)) := by
    rw [himage]
    exact hatom _ j
  obtain ⟨ν, μ, χ, hχ, hμ, hmassBound, hmap, hmass⟩ :=
    exists_weak_subseq_of_contourAtomicMeasures (fun i => points (ψ i))
      (fun i => atom (ψ i)) (fun i => weight (ψ i)) hvisit (fun i => hMassCap (ψ i))
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hlength' : Tendsto (fun i => spanLength (sample (φ i))) atTop (𝓝 limitLength) :=
    hlength.comp hχ.tendsto_atTop
  have herror' : Tendsto (fun i => ((ν (χ i)).mass : ℝ) - spanLength (sample (φ i)))
      atTop (𝓝 0) := by
    simp_rw [hmass]
    exact herror.comp hφ.tendsto_atTop
  refine ⟨height, points, ν ∘ χ, g, μ, φ, limitLength, hφ, himage, hmetric, ?_,
    hheight.comp hχ.tendsto_atTop, hμ, hmassBound, hnonneg, hzero, hone, hlength',
    hlimitLength, hlengthBound, ?_⟩
  · intro i
    exact hmap (χ i)
  · exact contour_limit_total_mass hμ hlength' herror'

/-- The length semicontinuity bound is tight when paired with the packing
estimate and the main mass inequality at radius one. The latter remains
an explicit hypothesis. -/
theorem contour_mass_length_equality {g : C(unitInterval, ℝ)}
    {μ : FiniteMeasure unitInterval} {B limitLength priceIntegral : ℝ}
    (hB : 16 < B) (hLower : B ≤ limitLength)
    (hTotal : (Measure.map (Coding.projection g) (μ : Measure unitInterval) Set.univ).toReal =
      limitLength)
    (hLength : LengthLE (Set.univ : Set (Coding.Space g)) limitLength)
    (hIntegral : priceIntegral ≤ 1) :
    let L := (RealTree.lengthMeasure (Coding.Space g) Set.univ).toReal
    (limitLength ≤ 2 * max 1 (4 * L)) →
    (2 < L → (Measure.map (Coding.projection g) (μ : Measure unitInterval) Set.univ).toReal ≤
      L * priceIntegral) →
    L = limitLength ∧ B ≤ L ∧ priceIntegral = 1 := by
  intro L hpack hMainBound
  have hnonneg : 0 ≤ limitLength := by linarith
  have hlen := (lengthLE_univ_iff_lengthMeasure
    (ContourCompactness.treeMetric_codingSpace g) hnonneg).mp hLength
  have hle : L ≤ limitLength := by
    change (RealTree.lengthMeasure (Coding.Space g) Set.univ).toReal ≤ _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen).trans_eq (ENNReal.toReal_ofReal hnonneg)
  have hgt := two_lt_length_of_mass_packing hB hLower hpack
  have hMass := hMainBound hgt
  rw [hTotal] at hMass
  exact mass_length_squeeze hB hLower hpack hMass hIntegral hle

end Burning
