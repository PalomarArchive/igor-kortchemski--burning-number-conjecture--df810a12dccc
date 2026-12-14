/-
Arzelà--Ascoli extraction for contour functions and convergence of their coded trees.
-/
module

public import Burning.ContourLimits
public import BGW.ContinuumTrees.CodingStability
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

public section

namespace Burning

open Set Filter
open scoped Topology BoundedContinuousFunction ENNReal NNReal

namespace ContourCompactness

/-- Arzelà--Ascoli for a sequence of uniformly bounded, uniformly Lipschitz
bounded continuous functions on the unit interval. -/
private theorem exists_tendsto_subseq_boundedContinuousFunction
    (f : ℕ → (unitInterval →ᵇ ℝ)) (B : ℝ) (K : ℝ≥0)
    (hbound : ∀ n s, |f n s| ≤ B) (hlip : ∀ n, LipschitzWith K (f n)) :
    ∃ g, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  let A : Set (unitInterval →ᵇ ℝ) := Set.range f
  have hrange : ∀ (a : unitInterval →ᵇ ℝ) (s : unitInterval),
      a ∈ A → a s ∈ Set.Icc (-B) B := by
    rintro a s ⟨n, rfl⟩
    exact abs_le.mp (hbound n s)
  have hequicontinuous : Equicontinuous ((↑) : A → unitInterval → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨a, n, rfl⟩
    exact hlip n
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc A
      hrange hequicontinuous
  obtain ⟨g, _hg, φ, hφ, hg⟩ := hcompact.tendsto_subseq fun n =>
    subset_closure ⟨n, rfl⟩
  exact ⟨g, φ, hφ, hg⟩

/-- A uniformly bounded and uniformly Lipschitz sequence of continuous height
functions on the unit interval has a uniformly convergent subsequence. -/
theorem exists_tendsto_subseq (f : ℕ → C(unitInterval, ℝ)) (B : ℝ) (K : ℝ≥0)
    (hbound : ∀ n s, |f n s| ≤ B) (hlip : ∀ n, LipschitzWith K (f n)) :
    ∃ g, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ
  obtain ⟨g, φ, hφ, hg⟩ := exists_tendsto_subseq_boundedContinuousFunction
    (fun n => e (f n)) B K (fun n s => hbound n s) (fun n => hlip n)
  refine ⟨e.symm g, φ, hφ, ?_⟩
  have h := (e.symm.continuous.tendsto g).comp hg
  simpa only [Function.comp_def, e.symm_apply_apply] using h

/-- The BGW coding distance depends continuously on its height function in the
uniform topology. -/
theorem tendsto_codingDist {ι : Type*} {l : Filter ι} {f : ι → C(unitInterval, ℝ)}
    {g : C(unitInterval, ℝ)} (hf : Tendsto f l (𝓝 g)) (s t : unitInterval) :
    Tendsto (fun n => BGW.ContinuumTrees.Coding.codingDist (f n) s t) l
      (𝓝 (BGW.ContinuumTrees.Coding.codingDist g s t)) := by
  have hcont : Continuous
      (fun h : C(unitInterval, ℝ) => BGW.ContinuumTrees.Coding.codingDist h s t) := by
    apply LipschitzWith.continuous
    apply LipschitzWith.of_dist_le_mul (K := 4)
    intro a b
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using
      BGW.ContinuumTrees.Coding.abs_codingDist_sub_le_norm a b s t
  exact hcont.continuousAt.tendsto.comp hf

/-- Distances between any two contour times converge in the associated BGW
real-tree quotients. -/
theorem tendsto_dist_projection {ι : Type*} {l : Filter ι} {f : ι → C(unitInterval, ℝ)}
    {g : C(unitInterval, ℝ)} (hf : Tendsto f l (𝓝 g)) (s t : unitInterval) :
    Tendsto (fun n => dist (BGW.ContinuumTrees.Coding.projection (f n) s)
      (BGW.ContinuumTrees.Coding.projection (f n) t)) l
      (𝓝 (dist (BGW.ContinuumTrees.Coding.projection g s)
        (BGW.ContinuumTrees.Coding.projection g t))) := by
  simpa only [BGW.ContinuumTrees.Coding.dist_projection] using tendsto_codingDist hf s t

/-- Uniform convergence gives convergence of every finite sampled distance
matrix in the coded real trees. -/
theorem tendsto_finiteSample_dist {ι : Type*} {l : Filter ι} {f : ι → C(unitInterval, ℝ)}
    {g : C(unitInterval, ℝ)} (hf : Tendsto f l (𝓝 g)) {m : ℕ}
    (τ : Fin m → unitInterval) :
    Tendsto (fun n (ij : Fin m × Fin m) =>
      dist (BGW.ContinuumTrees.Coding.projection (f n) (τ ij.1))
        (BGW.ContinuumTrees.Coding.projection (f n) (τ ij.2))) l
      (𝓝 (fun ij : Fin m × Fin m =>
        dist (BGW.ContinuumTrees.Coding.projection g (τ ij.1))
          (BGW.ContinuumTrees.Coding.projection g (τ ij.2)))) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨i, j⟩
  exact tendsto_dist_projection hf (τ i) (τ j)

/-- The exact four-times-uniform-norm one-sided distortion bound for BGW
quotient projections. -/
theorem dist_projection_le {f g : C(unitInterval, ℝ)} (s t : unitInterval) :
    dist (BGW.ContinuumTrees.Coding.projection f s)
      (BGW.ContinuumTrees.Coding.projection f t) ≤
    dist (BGW.ContinuumTrees.Coding.projection g s)
      (BGW.ContinuumTrees.Coding.projection g t) + 4 * dist f g := by
  have h := (le_abs_self (BGW.ContinuumTrees.Coding.codingDist f s t -
    BGW.ContinuumTrees.Coding.codingDist g s t)).trans
      (BGW.ContinuumTrees.Coding.abs_codingDist_sub_le_norm f g s t)
  simp only [BGW.ContinuumTrees.Coding.dist_projection, dist_eq_norm]
  linarith

/-- Eventually, common contour times provide the one-sided metric approximation
used by the Portmanteau transfer lemmas in `Burning.ContourLimits`. -/
theorem eventually_dist_projection_le {ι : Type*} {l : Filter ι}
    {f : ι → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (hf : Tendsto f l (𝓝 g))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ s t,
      dist (BGW.ContinuumTrees.Coding.projection (f n) s)
        (BGW.ContinuumTrees.Coding.projection (f n) t) ≤
      dist (BGW.ContinuumTrees.Coding.projection g s)
        (BGW.ContinuumTrees.Coding.projection g t) + ε := by
  have hclose : ∀ᶠ n in l, dist (f n) g < ε / 4 :=
    Metric.tendsto_nhds.mp hf (ε / 4) (by linarith)
  filter_upwards [hclose] with n hn s t
  calc
    _ ≤ dist (BGW.ContinuumTrees.Coding.projection g s)
        (BGW.ContinuumTrees.Coding.projection g t) + 4 * dist (f n) g :=
      dist_projection_le s t
    _ ≤ _ := by linarith

/-- Uniform contour convergence transfers to convergence of the BGW rooted
measured Gromov--Hausdorff trees. -/
theorem tendsto_rootedMeasuredGHSpace {ι : Type*} {l : Filter ι}
    {f : ι → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun n => BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (f n)) l
      (𝓝 (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace g)) :=
  BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.continuousAt.tendsto.comp hf

/-- The limit coded by any continuous height function is a compact real tree in
the `Burning.TreeMetric` interface. -/
theorem treeMetric_codingSpace (g : C(unitInterval, ℝ)) :
    TreeMetric (BGW.ContinuumTrees.Coding.Space g) :=
  (treeMetric_iff _).mpr (BGW.ContinuumTrees.Coding.isRealTree g)

end ContourCompactness
end Burning
