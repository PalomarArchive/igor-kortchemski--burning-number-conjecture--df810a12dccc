module

public import Burning

public section

namespace Burning

open Set
universe u

/-- Theorem 1.2. The prescribed half-integer radii cover every nonempty compact
real tree of length at most `k²`, above a uniform threshold on `k`. -/
theorem theorem_1_2 :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
      TreeMetric X → LengthLE (univ : Set X) ((k : ℝ)^2) → Covers (univ : Set X) k :=
  compact_of_cases alternative few_case many_case

/-- Theorem 1.1. Every sufficiently large finite connected graph admits a
burning sequence of length at most the ceiling of the square root of its order. -/
theorem theorem_1_1 :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → n₀ ≤ Fintype.card V →
      burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊ :=
  graph_target_of_compact_target theorem_1_2

end Burning
