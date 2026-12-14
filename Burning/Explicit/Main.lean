module

public import Burning.Explicit.Finish
public import Burning.Explicit.Alternative
public import Burning.Explicit.PriceInputs
public import Burning.Explicit.RefinementAdapter

@[expose] public section

namespace Burning

universe u

/-- The explicit geometric alternative of Section 8, at every rank `k ≥ 10^87`. -/
theorem explicitGeometricAlternative : ExplicitGeometricAlternative.{u} :=
  explicitGeometricAlternative_of refinementInput priceLongInput priceShortInput

/-- The explicit compact-tree covering theorem. -/
theorem compactExplicitTarget : CompactExplicitTarget.{u} :=
  compact_explicit_of_finite
    (finite_explicit_of_alternative explicitPackingCriterion explicitGeometricAlternative)

/-- The explicit graph burning bound. -/
theorem graphExplicitTarget : GraphExplicitTarget :=
  graph_explicit_of_compact compactExplicitTarget.{0}

end Burning
