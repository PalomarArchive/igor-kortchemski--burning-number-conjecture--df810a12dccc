module

public import Burning.Explicit.Main

public section

namespace Burning

open Set
universe u

/-- Theorem 1.2. For every `k ≥ 10^87`, a nonempty compact real tree of length
at most `k^2` is covered by closed balls of radii `j + 1/2` for `0 ≤ j < k`. -/
theorem theorem_1_2_explicit :
    ∀ k : ℕ, 10^87 ≤ k →
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
        TreeMetric X → LengthLE (univ : Set X) ((k : ℝ)^2) → Covers (univ : Set X) k :=
  compactExplicitTarget

/-- Theorem 1.1. Every finite connected graph on more than `(10^87 - 1)^2`
vertices admits a burning sequence of length at most the ceiling of the square
root of its order. -/
theorem theorem_1_1_explicit :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → (10^87 - 1)^2 < Fintype.card V →
      burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊ :=
  graphExplicitTarget

end Burning
