module

public import Burning.Roadmap

public section

namespace Burning

open Set Filter
open scoped Topology

universe u

/-- An uncovered nonempty finite span, with its compact ambient real tree.
The ambient type may vary along a sequence. -/
structure UncoveredPiece where
  X : Type u
  [metric : MetricSpace X]
  [compact : CompactSpace X]
  k : ℕ
  carrier : Set X
  tree : TreeMetric X
  piece : Piece carrier k
  uncovered : ¬ Covers carrier k

attribute [instance] UncoveredPiece.metric UncoveredPiece.compact

/-- Failure of a uniform geometric alternative yields a sequence of
counterexamples whose ranks increase to infinity. -/
theorem exists_bad_piece_sequence (hn : ¬ Alternative.{u}) :
    ∃ f : ℕ → UncoveredPiece.{u}, Tendsto (fun n => (f n).k) atTop atTop ∧
      ∀ n, ¬ Few (f n).carrier (f n).k ∧ ¬ Many (f n).carrier (f n).k := by
  classical
  have one (n : ℕ) :
      ∃ p : UncoveredPiece.{u}, n ≤ p.k ∧ ¬ Few p.carrier p.k ∧ ¬ Many p.carrier p.k := by
    by_contra hnone
    apply hn
    refine ⟨n, ?_⟩
    intro k hk X m c hX S hpiece hncover
    by_contra! hbad
    exact hnone ⟨⟨X, k, S, hX, hpiece, hncover⟩, hk, hbad⟩
  choose f hge hbad using one
  exact ⟨f, tendsto_atTop_mono hge tendsto_id, hbad⟩

/-- The instance of the sequence alternative with the constants used in
the proof of Theorem 1.2 implies the uniform alternative in the roadmap. -/
theorem alternative_of_subsequence_classification
    (classify : ∀ f : ℕ → UncoveredPiece.{u},
      Tendsto (fun n => (f n).k) atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ((∃ e : ℕ → ℝ,
          Tendsto (fun n => e n / ((f (σ n)).k : ℝ)) atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∃ t : Finset (f (σ n)).X,
            leaves (core (f (σ n)).carrier (((f (σ n)).k : ℝ) / 1024)) ⊆ (↑t : Set (f (σ n)).X) ∧
            (↑(max 1 t.card) : ℝ) ≤ 2 * ((f (σ n)).k : ℝ) / 10^34 + e n) ∨
          ∀ᶠ n in atTop, ∃ t : Finset (f (σ n)).X,
            (↑t : Set (f (σ n)).X) ⊆ (f (σ n)).carrier ∧
            (1 - 1 / 10^32 : ℝ) * (f (σ n)).k ≤ t.card ∧
            (↑t : Set (f (σ n)).X).Pairwise fun x y => (2 - 1 / 10^32 : ℝ) * (f (σ n)).k ≤ dist x y)) :
    Alternative.{u} := by
  by_contra hn
  obtain ⟨f, hf, hbad⟩ := exists_bad_piece_sequence hn
  obtain ⟨σ, hσ, hshape⟩ := classify f hf
  have hlarge : ∀ᶠ n in atTop, 10^32 ≤ (f (σ n)).k :=
    (hf.comp hσ.tendsto_atTop).eventually_ge_atTop _
  rcases hshape with ⟨e, he, hfew⟩ | hmany
  · have hsmall : ∀ᶠ n in atTop, e n / ((f (σ n)).k : ℝ) < 1 / 10^9 :=
      he.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn, he', ⟨t, hmem, hcard⟩⟩ := (hlarge.and (hsmall.and hfew)).exists
    let k := (f (σ n)).k
    have hk : 0 < (k : ℝ) := by
      exact_mod_cast (show 0 < k by omega)
    have herror : e n < (1 / 10^9 : ℝ) * k := (div_lt_iff₀ hk).mp he'
    have hcard' : (10^8 : ℝ) * (↑(max 1 t.card) : ℝ) ≤ k := by
      change (↑(max 1 t.card) : ℝ) ≤ 2 * (k : ℝ) / 10^34 + e n at hcard
      linarith
    have hcardNat : 10^8 * max 1 t.card ≤ k := by exact_mod_cast hcard'
    exact (hbad (σ n)).1 ⟨t, hmem, hcardNat⟩
  · obtain ⟨n, hn, t, ht, hcard, hsep⟩ := (hlarge.and hmany).exists
    exact (hbad (σ n)).2 (many_of_separated hn t ht hcard hsep)

end Burning
