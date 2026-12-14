module

public import Burning.AssemblyThresholds
public import Burning.TypicalPieceLimits

@[expose] public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open PriceDiagonal
open RealTree (segment)
open scoped ENNReal

universe u

variable {f : ℕ → UncoveredPiece.{u}}
variable [∀ n, MeasurableSpace (f n).X] [∀ n, BorelSpace (f n).X]

/-- The normalized length and typicality inputs used to transfer subsequential
piece classifications to the original trees. -/
structure AssemblySequence (f : ℕ → UncoveredPiece.{u})
    [∀ n, MeasurableSpace (f n).X] [∀ n, BorelSpace (f n).X] where
  rank_large : ∀ n, 10^32 ≤ (f n).k
  parts : ∀ n, List (Set (f n).X)
  assembly : ∀ n, PointAssembly (parts n) (f n).carrier
  compact_convex : ∀ n, ∀ P ∈ parts n, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P
  finite_length : ∀ n, RealTree.lengthMeasure (f n).X (f n).carrier ≠ ∞
  part_positive : ∀ n, ∀ P ∈ parts n, RealTree.lengthMeasure (f n).X P ≠ 0
  count_le : ∀ n, ((parts n).length : ℝ) ≤ ((f n).k : ℝ) / 10^34
  typical : ∀ n, Finset (Fin (parts n).length)
  typical_length : ∀ᶠ n in atTop,
    (1 - 1 / 10^32 / 2 : ℝ) * (f n).k ≤
      ∑ i ∈ typical n, normalizedLength ((parts n).get i) (f n).k
  atypical_length : ∀ᶠ n in atTop,
    ∑ i ∈ (typical n)ᶜ, normalizedLength ((parts n).get i) (f n).k ≤ ((f n).k : ℝ) / 10^14

namespace AssemblySequence

theorem rank_pos (d : AssemblySequence f) (n : ℕ) : 0 < ((f n).k : ℝ) := by
  have hn := d.rank_large n
  exact_mod_cast (show 0 < (f n).k by omega)

/-- The normalized metric is the original distance divided by the rank. -/
@[instance_reducible] noncomputable def normalizedMetric (d : AssemblySequence f)
    (n : ℕ) : MetricSpace (f n).X :=
  scaledMetric (1 / ((f n).k : ℝ)) (one_div_pos.mpr (d.rank_pos n))

variable (d : AssemblySequence f)

/-- The selected typical pieces, each equipped with the metric divided by its rank,
have subsequential interval or star limits with one common price. -/
def HasClassifiedLimits (M : Radius → ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : (i : ℕ) → ↥(d.typical (φ i)),
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ c : @ContourPieceLimit (fun i => (f (φ (ψ i))).X)
          (fun i => d.normalizedMetric (φ (ψ i)))
          (fun i => (d.parts (φ (ψ i))).get (p (ψ i)))
          (fun i => normalizedLength ((d.parts (φ (ψ i))).get (p (ψ i))) (f (φ (ψ i))).k),
        let L := @ContourPieceLimit.limitLength _ (fun i => d.normalizedMetric (φ (ψ i))) _ _ c
        let g := @ContourPieceLimit.limitHeight _ (fun i => d.normalizedMetric (φ (ψ i))) _ _ c
        ((∀ r : Radius, M r = 2 * (r : ℝ)) ∧ 0 ≤ L ∧
          ∃ e : Icc (0 : ℝ) L → Coding.Space g,
            Isometry e ∧ Function.Surjective e) ∨
        ((∀ r : Radius, M r = 1) ∧
          ∃ q : ℕ, 0 < q ∧ L = (q : ℝ) ∧
            ∃ tip : Fin q → Coding.Space g,
              ∀ i j, i ≠ j → dist (tip i) (tip j) = 2)

/-- The classified limits imply the original few-leaf or many-marks alternative
for all sufficiently late members of the sequence. -/
theorem eventually_few_or_many {M : Radius → ℝ} (hlimit : d.HasClassifiedLimits M) :
    ∀ᶠ n in atTop, Few (f n).carrier (f n).k ∨ Many (f n).carrier (f n).k := by
  have hne : ∀ᶠ n in atTop, Nonempty ↥(d.typical n) := by
    filter_upwards [d.typical_length] with n hn
    by_cases h : (d.typical n).Nonempty
    · obtain ⟨i, hi⟩ := h
      exact ⟨⟨i, hi⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hn
      exact ((not_le_of_gt (mul_pos (by norm_num) (d.rank_pos n))) hn).elim
  let piece (n : ℕ) (i : ↥(d.typical n)) := (d.parts n).get (i : Fin (d.parts n).length)
  let length (n : ℕ) (i : ↥(d.typical n)) := normalizedLength (piece n i) (f n).k
  have hShapes := @eventually_typical_shapes_of_common_price _ _
    (fun n _ => d.normalizedMetric n) piece length M hne hlimit
    (ε := 1 / 10^32) (by norm_num) (by norm_num)
  rcases hShapes with hInterval | hStar
  · filter_upwards [hInterval 1 zero_lt_one, d.atypical_length] with n hn hbad
    left
    apply few_of_assembly_interval_deficit (f n).tree (d.assembly n) (d.compact_convex n)
      (d.finite_length n) (d.rank_large n) (d.count_le n) (d.typical n) ?_ hbad
    intro i hi
    have hb := hn ⟨i, hi⟩
    let P := (d.parts n).get i
    change normalizedLength P (f n).k - @diam (f n).X (d.normalizedMetric n).toPseudoMetricSpace P < 1 at hb
    unfold normalizedMetric at hb
    rw [diam_scaled_compact (d.compact_convex n P (List.get_mem _ _)).1
      ((d.assembly n).nonempty_of_mem P (List.get_mem _ _)), one_div_mul_eq_div] at hb
    exact hb
  · filter_upwards [hStar, d.typical_length] with n hn hgood
    right
    apply many_of_assembly_star_marks (f n).tree (d.assembly n) (d.compact_convex n)
      (d.part_positive n) (d.rank_large n) (d.count_le n) (d.typical n) hgood
    intro i hi
    obtain ⟨t, ht, hc, hsep⟩ := hn ⟨i, hi⟩
    refine ⟨t, ht, hc, fun x hx y hy hxy => ?_⟩
    have hb := hsep hx hy hxy
    change (2 - (1 / 10^32 : ℝ) / 2) ≤ @dist (f n).X (d.normalizedMetric n).toDist x y at hb
    unfold normalizedMetric at hb
    rw [dist_scaled, one_div_mul_eq_div] at hb
    exact (le_div_iff₀ (d.rank_pos n)).mp hb

end AssemblySequence

/-- Sequence extraction of normalized assemblies and classified typical limits
is sufficient for the uniform alternative. -/
theorem alternative_of_assembly_limits
    (hextract : ∀ F : ℕ → UncoveredPiece.{u}, Tendsto (fun n => (F n).k) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        letI : ∀ n, MeasurableSpace ((F ∘ φ) n).X := fun n => borel ((F ∘ φ) n).X
        letI : ∀ n, BorelSpace ((F ∘ φ) n).X := fun _ => ⟨rfl⟩
        ∃ d : AssemblySequence (F ∘ φ), ∃ M : Radius → ℝ, d.HasClassifiedLimits M) :
    Alternative.{u} := by
  apply alternative_of_eventual_shape
  intro F hF
  obtain ⟨φ, hφ, hdata⟩ := hextract F hF
  let : ∀ n, MeasurableSpace ((F ∘ φ) n).X := fun n => borel ((F ∘ φ) n).X
  let : ∀ n, BorelSpace ((F ∘ φ) n).X := fun _ => ⟨rfl⟩
  obtain ⟨d, _, hlimit⟩ := hdata
  exact ⟨φ, hφ, d.eventually_few_or_many hlimit⟩

end Burning
