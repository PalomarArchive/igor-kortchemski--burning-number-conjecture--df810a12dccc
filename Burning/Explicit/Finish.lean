module

public import Burning.Explicit.Reduction
public import Burning.Explicit.PackingCriterion
import Burning.FewCase

@[expose] public section

namespace Burning

universe u

/-- The finite-tree covering criterion of Proposition 1.4. -/
def ExplicitPackingCriterion : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] {S : Set X} {k : ℕ},
    TreeMetric X → Piece S k → Many12 S k → Covers S k

theorem explicitPackingCriterion : ExplicitPackingCriterion.{u} := by
  intro X _ _ S k htree hS hmany
  exact Explicit.covers_of_many12 htree hS hmany

/-- At the explicit rank, an uncovered piece satisfies one of the two
covering criteria. -/
def ExplicitGeometricAlternative : Prop :=
  ∀ (k : ℕ), 10^87 ≤ k →
    ∀ {X : Type u} [MetricSpace X] [CompactSpace X] {S : Set X},
      TreeMetric X → Piece S k → ¬ Covers S k → Few S k ∨ Many12 S k

/-- Both branches of the quantitative alternative give a prescribed cover. -/
theorem finite_explicit_of_alternative (hpack : ExplicitPackingCriterion.{u})
    (halt : ExplicitGeometricAlternative.{u}) : FiniteExplicitTarget.{u} := by
  intro k hk X _ _ htree S hS
  by_contra hno
  rcases halt k hk htree hS hno with hFew | hMany
  · have hkFew : 10^9 ≤ k := (by norm_num : 10^9 ≤ 10^87).trans hk
    exact hno (few_case k hkFew htree S hS hFew)
  · exact hno (hpack htree hS hMany)

/-- The finite explicit alternative and packing criterion imply the two
explicit targets, via the fixed-rank compactness and graph reductions. -/
theorem explicit_targets_of_alternative (hpack : ExplicitPackingCriterion.{0})
    (halt : ExplicitGeometricAlternative.{0}) :
    CompactExplicitTarget.{0} ∧ GraphExplicitTarget := by
  have hcompact := compact_explicit_of_finite (finite_explicit_of_alternative hpack halt)
  exact ⟨hcompact, graph_explicit_of_compact hcompact⟩

end Burning
