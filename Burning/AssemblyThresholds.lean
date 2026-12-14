module

public import Burning.AssemblyAlternative

public section

namespace Burning

open Set Filter Metric MeasureTheory BGW.ContinuumTrees
open RealTree (segment)
open scoped ENNReal

universe u

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The uniform interval deficit and the negligible total atypical length give
the trimmed-core leaf bound at the thresholds used by the covering theorem. -/
theorem few_of_assembly_interval_deficit (h : TreeMetric X) {S : Set X}
    {parts : List (Set X)} (hasm : PointAssembly parts S)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P)
    (hfinite : RealTree.lengthMeasure X S ≠ ∞) {k : ℕ} (hk : 10^32 ≤ k)
    (hcount : (parts.length : ℝ) ≤ (k : ℝ) / 10^34)
    (large : Finset (Fin parts.length))
    (hdefect : ∀ i ∈ large, normalizedLength (parts.get i) k - diam (parts.get i) / k < 1)
    (hsmall : ∑ i ∈ largeᶜ, normalizedLength (parts.get i) k ≤ (k : ℝ) / 10^14) : Few S k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let d (i : Fin parts.length) := normalizedLength (parts.get i) k - diam (parts.get i) / k
  have hgood : ∑ i ∈ large, d i ≤ parts.length := by
    calc
      _ ≤ ∑ _i ∈ large, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hdefect i hi).le
      _ ≤ parts.length := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast ((Finset.card_le_univ large).trans_eq (Fintype.card_fin _))
  have hbad : ∑ i ∈ largeᶜ, d i ≤ (k : ℝ) / 10^14 :=
    (Finset.sum_le_sum fun i _ => sub_le_self _ (div_nonneg diam_nonneg hk0.le)).trans hsmall
  have hsum : ∑ i, d i ≤ (parts.length : ℝ) + (k : ℝ) / 10^14 := by
    rw [← Finset.sum_add_sum_compl large d]
    exact add_le_add hgood hbad
  obtain ⟨leaves', hLeaves, hLeafCount⟩ := assembly_core_bound h hasm hp hfinite hk0
  change (leaves'.card : ℝ) ≤ 2 * parts.length + 1024 * ∑ i, d i at hLeafCount
  have hc : (10^8 : ℝ) * (leaves'.card : ℝ) ≤ k := by linarith
  have hcNat : 10^8 * leaves'.card ≤ k := by exact_mod_cast hc
  refine ⟨leaves', hLeaves.symm.subset, ?_⟩
  rcases Nat.le_total 1 leaves'.card with he | he
  · rwa [max_eq_right he]
  · rw [max_eq_left he, mul_one]
    omega

/-- Typical star marks merge into the required global separated packing. -/
theorem many_of_assembly_star_marks (h : TreeMetric X) {S : Set X}
    {parts : List (Set X)} (hasm : PointAssembly parts S)
    (hp : ∀ P ∈ parts, IsCompact P ∧ ∀ x ∈ P, ∀ y ∈ P, segment x y ⊆ P)
    (hpos : ∀ P ∈ parts, RealTree.lengthMeasure X P ≠ 0)
    {k : ℕ} (hk : 10^32 ≤ k) (hcount : (parts.length : ℝ) ≤ (k : ℝ) / 10^34)
    (large : Finset (Fin parts.length))
    (hLength : (1 - 1 / 10^32 / 2 : ℝ) * k ≤ ∑ i ∈ large, normalizedLength (parts.get i) k)
    (hmarks : ∀ i ∈ large, ∃ t : Finset X, (↑t : Set X) ⊆ parts.get i ∧
      (1 - 1 / 10^32 / 4 : ℝ) * normalizedLength (parts.get i) k ≤ t.card ∧
      (↑t : Set X).Pairwise fun x y => (2 - 1 / 10^32 / 2 : ℝ) * k ≤ dist x y) :
    Many S k := by
  classical
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  choose m hm hcard hsep using hmarks
  let marks (i : Fin parts.length) := if hi : i ∈ large then m i hi else ∅
  let δ : ℝ := (2 - 1 / 10^32 / 2) * k
  have hδ : 0 < δ := mul_pos (by norm_num) hk0
  obtain ⟨t, ht, hsep', hcard'⟩ := exists_separated_along_assembly_indexed h hasm hp hpos marks hδ (by
    intro i
    by_cases hi : i ∈ large
    · simpa only [marks, dite_eq_left hi] using And.intro (hm i hi) (hsep i hi)
    · simp [marks, hi])
  have hsum : (1 - 1 / 10^32 / 4 : ℝ) * (∑ i ∈ large, normalizedLength (parts.get i) k) ≤
      ∑ i, ((marks i).card : ℝ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ large, ((marks i).card : ℝ) := Finset.sum_le_sum fun i hi => by
        simpa only [marks, dite_eq_left hi] using hcard i hi
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ large)
        (fun _ _ _ => Nat.cast_nonneg _)
  have hcardR : ∑ i, ((marks i).card : ℝ) ≤ (t.card : ℝ) + ((parts.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard'
  have hsub : ((parts.length - 1 : ℕ) : ℝ) ≤ (parts.length : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hineq := mul_le_mul_of_nonneg_left hLength (by norm_num : (0 : ℝ) ≤ 1 - 1 / 10^32 / 4)
  apply many_of_separated hk t ht
  · linarith
  · intro x hx y hy hxy
    exact (mul_le_mul_of_nonneg_right (by norm_num) hk0.le).trans (hsep' hx hy hxy)

/-- An eventual geometric obstruction for any extracted sequence proves the
uniform alternative. -/
theorem alternative_of_eventual_shape
    (classify : ∀ f : ℕ → UncoveredPiece.{u}, Tendsto (fun n => (f n).k) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
        Few (f (φ n)).carrier (f (φ n)).k ∨ Many (f (φ n)).carrier (f (φ n)).k) :
    Alternative.{u} := by
  by_contra hn
  obtain ⟨f, hf, hbad⟩ := exists_bad_piece_sequence hn
  obtain ⟨φ, _, hev⟩ := classify f hf
  obtain ⟨n, hn⟩ := hev.exists
  exact hn.elim (hbad (φ n)).1 (hbad (φ n)).2

end Burning
