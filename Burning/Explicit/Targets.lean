module

public import Burning.Roadmap

@[expose] public section

namespace Burning

open Set
universe u

def CompactExplicitTarget : Prop :=
  ∀ k : ℕ, 10^87 ≤ k →
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
      TreeMetric X → LengthLE (univ : Set X) ((k : ℝ)^2) → Covers (univ : Set X) k

def GraphExplicitTarget : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.Connected → (10^87 - 1)^2 < Fintype.card V →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

variable {X : Type u} [MetricSpace X]

/-- The packing criterion of Proposition 1.4. The marks can be interior points. -/
def Many12 (S : Set X) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (t : Finset X), 1 ≤ d ∧ 10^12 * d ≤ k ∧ k ≤ t.card + d ∧
    (t : Set X) ⊆ S ∧
    (t : Set X).Pairwise fun x y => 2 * ((k : ℝ) - 1/2 - d) < dist x y

def FiniteExplicitTarget : Prop :=
  ∀ k : ℕ, 10^87 ≤ k → ∀ {X : Type u} [MetricSpace X] [CompactSpace X],
    TreeMetric X → ∀ S : Set X, Piece S k → Covers S k

end Burning
