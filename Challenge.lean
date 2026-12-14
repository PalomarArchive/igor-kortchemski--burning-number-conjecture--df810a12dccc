module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The burning number conjecture is true for sufficiently large graphs

This statement file records the two main theorems. The proof development is
in the Burning library.
-/

@[expose] public section

namespace Burning

open Set
universe u

/-- Ignition at time i, starting at zero. Reachability matters for graph distance.
The graph convention follows FormalConjectures/Paper/BurningNumberConjecture.lean. -/
def Ignitions {V : Type*} (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + i.val < k

noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, Ignitions G x}

/-- On compact metric spaces this characterizes the real trees. See TreeBridge. -/
def TreeMetric (X : Type*) [MetricSpace X] : Prop :=
  (∀ a b c d : X, dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)) ∧
  ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2

section Geometry

variable {X : Type*} [MetricSpace X]

def span {n : ℕ} (x : Fin n → X) : Set X :=
  ⋃ i, ⋃ j, {z | dist (x i) z + dist z (x j) = dist (x i) (x j)}

/-- Start at x 0 and add the length needed to attach each subsequent point. -/
noncomputable def spanLength {n : ℕ} (x : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, Metric.infDist (x i.succ)
    (span (Fin.take (i.val + 1) (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) x))

/-- The upper-bound formulation avoids taking the real supremum of an unbounded set. -/
def LengthLE (S : Set X) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n+1) → X), (∀ i, x i ∈ S) → spanLength x ≤ L

def Covers (S : Set X) (k : ℕ) : Prop :=
  ∃ c : Fin k → X, (∀ j, c j ∈ S) ∧ ∀ x ∈ S, ∃ j, dist (c j) x ≤ (j.val : ℝ) + 1/2

end Geometry

/-- Theorem 1.1. Every finite connected graph on more than `(10^87 - 1)^2`
vertices admits a burning sequence of length at most the ceiling of the square
root of its order. -/
theorem theorem_1_1_explicit :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → (10^87 - 1)^2 < Fintype.card V →
      burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊ := by
  sorry

/-- Theorem 1.2. For every `k ≥ 10^87`, a nonempty compact real tree of length
at most `k^2` is covered by closed balls of radii `j + 1/2` for `0 ≤ j < k`. -/
theorem theorem_1_2_explicit :
    ∀ k : ℕ, 10^87 ≤ k →
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
        TreeMetric X → LengthLE (univ : Set X) ((k : ℝ)^2) → Covers (univ : Set X) k := by
  sorry

end Burning
