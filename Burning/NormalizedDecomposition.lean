module

public import Burning.Scaling
public import Burning.TreeDecomposition
public import Burning.TreeNet
import Burning.Widths

public section

namespace Burning

open Set MeasureTheory BGW.ContinuumTrees
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Skeletal length in the distance normalization by the positive rank `k`. -/
@[expose] noncomputable def normalizedLength (S : Set X) (k : ℕ) : ℝ :=
  (RealTree.lengthMeasure X S).toReal / (k : ℝ)

variable [CompactSpace X]

theorem normalizedLength_span (h : TreeMetric X) {n : ℕ} (x : Fin (n + 1) → X)
    {k : ℕ} (hk : 0 < (k : ℝ)) :
    normalizedLength (span x) k =
      @spanLength X (scaledMetric (1 / (k : ℝ)) (one_div_pos.mpr hk)) n x := by
  have hnonneg : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
  rw [normalizedLength, length_span h, ENNReal.toReal_ofReal hnonneg, spanLength_scaled]
  ring

/-- If the normalized subtree length is at most `B`, sufficiently many of the prescribed
labels have radius at least half the normalized unit. -/
theorem covers_of_normalizedLength_bound (h : TreeMetric X) {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, RealTree.segment a b ⊆ S)
    {B : ℝ} (hB : 1 ≤ B) {k : ℕ} (hkB : 8 * B + 2 ≤ (k : ℝ))
    (hL : RealTree.lengthMeasure X S ≤ ENNReal.ofReal ((k : ℝ) * B)) : Covers S k := by
  have hk : 0 < (k : ℝ) := by linarith
  obtain ⟨t, htS, hnet, ht⟩ := exists_finset_subtree_net_card_le h hS hne hconv
    (by linarith : 0 < (k : ℝ) / 2) hL
  have hratio : 2 * ((k : ℝ) * B) / ((k : ℝ) / 2) = 4 * B := by
    apply (div_eq_iff (by positivity)).mpr
    ring
  rw [hratio, max_eq_right (by linarith : 1 ≤ 4 * B)] at ht
  apply covers_of_radius_budget hne (fun i : t => (i : X)) (fun _ => (k : ℝ) / 2)
  · exact fun i => htS i.property
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := hnet x hx
    exact ⟨⟨c, hc⟩, hcx⟩
  · intro _
    positivity
  · intro i
    simp only [le_refl, Finset.filter_true, Finset.card_univ, Fintype.card_coe]
    linarith

/-- An uncovered rank-`k` finite subtree has a one-point assembly into finite
pieces with normalized lengths in `[B, 3 * B]`, preserving normalized length.
The bound on the number of pieces and the bound on total normalized length
give `parts.length ≤ k / B`. -/
theorem exists_normalized_decomposition_of_uncovered
    (h : TreeMetric X) {S : Set X} {k : ℕ} (hp : Piece S k) (hnc : ¬ Covers S k)
    {B : ℝ} (hB : 1 ≤ B) (hkB : 8 * B + 2 ≤ (k : ℝ)) :
    ∃ parts : List (Set X), PointAssembly parts S ∧
      (∀ P ∈ parts, (∃ (n : ℕ) (y : Fin n → X), P = span y) ∧
        B ≤ normalizedLength P k ∧ normalizedLength P k ≤ 3 * B) ∧
      (parts.map (fun P => normalizedLength P k)).sum = normalizedLength S k ∧
      (parts.length : ℝ) * B ≤ normalizedLength S k ∧ normalizedLength S k ≤ (k : ℝ) := by
  obtain ⟨hne, ⟨n, x, rfl⟩, hL⟩ := hp
  obtain ⟨r, hr⟩ := hne
  cases n with
  | zero =>
      obtain ⟨i, _, _⟩ := mem_iUnion₂.mp hr
      exact Fin.elim0 i
  | succ n =>
      have hk : 0 < (k : ℝ) := by linarith
      have hB' : 0 < B := by linarith
      have hseg (a b : X) := ((treeMetric_iff X).mp h a b).1
      have hconv (a : X) (ha : a ∈ span x) (b : X) (hb : b ∈ span x) :
          RealTree.segment a b ⊆ span x := RealTree.segment_subset_span h.1 hseg x ha hb
      have hcomp : IsCompact (span x) := RealTree.isCompact_span h.1 hseg x
      have hfinite : RealTree.lengthMeasure X (span x) ≠ ∞ := by
        rw [length_span h]
        exact ENNReal.ofReal_ne_top
      have hbig : (k : ℝ) * B ≤ (RealTree.lengthMeasure X (span x)).toReal := by
        apply le_of_not_gt
        intro hsmall
        apply hnc
        refine covers_of_normalizedLength_bound h hcomp ⟨r, hr⟩ hconv hB hkB ?_
        rw [← ENNReal.ofReal_toReal hfinite]
        exact ENNReal.ofReal_le_ofReal hsmall.le
      obtain ⟨parts, hass, hs, hsum, hcount⟩ :=
        exists_finite_span_decomposition h x hr (mul_pos hk hB') hbig
      refine ⟨parts, hass, ?_, ?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨⟨y, hy⟩, hlo, hhi⟩ := hs P hP
        refine ⟨⟨_, y, hy⟩, (le_div_iff₀ hk).mpr ?_, (div_le_iff₀ hk).mpr ?_⟩
        · simpa only [mul_comm B (k : ℝ)] using hlo
        · change (RealTree.lengthMeasure X P).toReal ≤ 3 * B * (k : ℝ)
          exact hhi.trans_eq (show 3 * ((k : ℝ) * B) = 3 * B * (k : ℝ) by ring)
      · have hdiv (ps : List (Set X)) :
            (ps.map (fun P => (RealTree.lengthMeasure X P).toReal / (k : ℝ))).sum =
              (ps.map (fun P => (RealTree.lengthMeasure X P).toReal)).sum / (k : ℝ) := by
          induction ps with
          | nil => simp
          | cons P ps ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
        unfold normalizedLength
        rw [hdiv, hsum]
      · apply (le_div_iff₀ hk).mpr
        exact (show (parts.length : ℝ) * B * (k : ℝ) =
          (parts.length : ℝ) * ((k : ℝ) * B) by ring).trans_le hcount
      · apply (div_le_iff₀ hk).mpr
        have hn : 0 ≤ spanLength x := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
        rw [length_span h, ENNReal.toReal_ofReal hn, ← pow_two]
        exact hL n x (RealTree.sample_mem_span x)

end Burning
