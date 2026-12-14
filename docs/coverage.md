# Correspondence with the manuscript

This record maps the numbered results of *The burning number conjecture is
true for sufficiently large graphs* (third version, with explicit thresholds)
to the Lean declarations that prove them. The exported results are
`Burning.theorem_1_1_explicit` and `Burning.theorem_1_2_explicit` in
[Solution.lean](../Solution.lean). The other results are proved inside the
library. Lean paths below are relative to [Burning](../Burning).

## Main results

| Manuscript | Lean | Status |
| --- | --- | --- |
| Theorem 1.1: every finite connected graph on $n>(10^{87}-1)^2$ vertices has $b(G)\le\lceil\sqrt n\rceil$ | `Burning.theorem_1_1_explicit` | proved as stated |
| Theorem 1.2: for $k\ge10^{87}$, a nonempty compact real tree of length at most $k^2$ is covered by closed balls $B(x_j,j+1/2)$, $0\le j<k$ | `Burning.theorem_1_2_explicit` | proved as stated |

**Encodings.** A compact metric space is a real tree when it satisfies the
four-point condition and has midpoints (`TreeMetric`); [TreeBridge](../Burning/TreeBridge.lean)
proves the equivalence with the unique-arc definition. The length bound
$\ell(T)\le k^2$ is stated for the subtree spanned by every finite tuple of
points (`LengthLE`), which avoids a real supremum. The burning number is the
least length of an ignition sequence, with ignition at step $i$ reaching
distance $k-1-i$ (`Ignitions`, `burningNumber`);
[GraphBasics](../Burning/GraphBasics.lean) relates it to labelled graph balls.

## Supporting results

| Manuscript | Lines | Lean | Status |
| --- | --- | --- | --- |
| Proposition 1.3 (few leaves after trimming) | 266–270 | `few_case` (FewCase.lean) | proved, for a finite span inside a compact tree |
| Proposition 1.4 (many distant points) | 272–277 | `Explicit.covers_of_many12` (Explicit/PackingCriterion.lean) | proved as stated |
| Lemma 2.1 (projection, balls, Helly) | 339–345 | `lipschitz_treeProjection`, `exists_closedBall_of_pairwise_dist_le`, `finite_closedBall_helly` (FiniteGeometry.lean) | proved, one declaration per clause |
| Lemma 2.2 (leaves of a trimmed core) | 370–381 | `finite_leaves_trimmed_core_of_diameter_proximity` (Explicit/TrimmedLeaves.lean) | proved in a slightly stronger form |
| Lemma 3.1 (mass bound) | 416–424 | `mass_bound_of_finite` (CompactMassBound.lean), `mass_bound_subtree_of_finiteAtomic` (MassLengthBridge.lean) | proved for finite measures on compact subtrees |
| Lemma 3.2 (splitting into two balls) | 447–456 | `finite_span_two_ball_of_split` (TwoBallTree.lean) | proved in a slightly stronger form |
| Lemma 4.1 (nets and decomposition) | 473–480 | `exists_finset_subtree_net_card_le` (TreeNet.lean), `exists_finite_span_decomposition` (TreeDecomposition.lean) | proved as stated |
| Lemma 4.2 (local integrality) | 509–513 | `exists_closedBall_cover_mixture` (Geometry/BallTraceIntegrality.lean) | proved as stated |
| Lemma 4.3 (common price) | 541–561 | `exists_commonContourPrice_of_uniformMesh_infeasible` (Explicit/CommonPrice.lean); at the constants of §8, `MeshDecomposition.exists_priceCertificate` | proved |
| Lemma 6.1 (sites) | 959–974 | five theorems in Geometry/TerminalBranches.lean | proved clause by clause |
| Lemma 6.2 (remainder) | 1010–1017 | `lengthLE_points_above_depth` (Geometry/TerminalBranches.lean) | proved as stated |
| Lemma 6.3 (odd widths) | 1033–1047 | `chargedOddWidthAssignment` (SeparatedProof.lean) | (6.3) proved; the point of (6.4) is obtained by Helly inside `covers_span_of_separated_leaves_and_split` |
| Lemma 6.4 (separated leaves) | 1115–1119 | `covers_span_of_separated_leaves` (SeparatedProof.lean) | proved as stated |
| Lemma A.1 (simultaneous tails) | 2162–2180 | `exists_length_halving_induction`, `exists_rounding_after_count_reduction` (Explicit/RoundingInduction.lean) | proved inside `MeshDecomposition.covers_of_fractionalCover`, for pieces of one ambient tree |
| Lemma B.1 (length core) | 2284–2291 | Explicit/LengthCore.lean, `lengthCore_direction_mass_bounds` (Explicit/CoreDirectionMass.lean) | proved clause by clause |
| Lemma B.2 (long core) | 2315–2319 | `PriceLong.price_long` (Explicit/PriceLong.lean) | proved as stated |
| Lemma B.3 (short core) | 2495–2504 | `PriceShort.price_short` (Explicit/PriceShort.lean) | proved as stated |

## The proof of the explicit bound

[Explicit/Main.lean](../Burning/Explicit/Main.lean) assembles the proof. It
follows the section "An explicit bound for the covering theorem" in order.

1. **Fixed mesh (§8.1).** An uncovered finite tree is cut into pieces of
   rescaled length in $[B,3B]$ with $B=10^{15}$ and demand nets of mesh
   $z=10^{-52}$ (`exists_meshDecomposition`). Lemma A.1 rounds a feasible
   fractional cover to an actual cover (`covers_of_fractionalCover`), so the
   fractional system is infeasible, and Lemma 4.3 gives a common price.
2. **Refinement (§8.2).** Atypical pieces of length greater than 24 are cut
   at a length centroid for 87 levels, keeping one typical piece of length at
   least $B$ (`RefinementTree.eightySeven_refinement_of_price`).
3. **Long core (§8.3).** If some typical length core has diameter at least
   $10^{-7}$, Lemma B.2 bounds the price, every typical piece lies near a
   diameter, and Lemma 2.2 bounds the leaves of the trimmed core; Proposition
   1.3 then gives a cover.
4. **Short cores (§8.4).** Otherwise Lemmas B.2 and B.3 bound the price on
   both sides, the deep sets of each typical piece carry at least
   $(1-50\tau)L-5$ separated marks, and merging along the assembly gives the
   hypothesis of Proposition 1.4.

`explicitGeometricAlternative_of` (Explicit/Alternative.lean) proves this
alternative from three inputs, which state §8.2 and Lemmas B.2 and B.3;
`refinementInput`, `priceLongInput` and `priceShortInput` prove them.

**Differences from the written proof.** Lemma A.1 is not stated as a separate
theorem. Its two inductions are proved for finitely many pieces of one tree,
which is the case used in §8.1. The reduction to $Q$ active pieces halves the
number of active pieces repeatedly instead of taking one extreme point, with
the same final error bound. Section 8 and Appendix B are proved at the
manuscript's constants. The remarks that both bounds are sharp, for paths and
for intervals (lines 121–122 and 152–159), are not formalized.

## Verification

The checks below were run in December 2026 on commit
[2905fd4](https://github.com/igor-kortchemski/burning-number-conjecture/tree/2905fd414644a9abb7c9de07cd2faa5d148fcb27),
with Lean 4.35.0 and the pinned Mathlib and random-trees revisions. Later
commits change documentation only.

- `lake build --wfail Burning Solution` succeeded with no warnings.
  `lake build Challenge` elaborated both statements with their two
  intentional placeholders. The same builds and Comparator run also passed
  in a fresh clone.
- `lake comparator` matched `Burning.theorem_1_1_explicit` and
  `Burning.theorem_1_2_explicit` between [Challenge.lean](../Challenge.lean)
  and [Solution.lean](../Solution.lean), and Lean's kernel accepted the
  solution.
- Both theorems use only the axioms `propext`, `Classical.choice` and
  `Quot.sound`. The library contains no `sorry`, `admit`, axiom declaration
  or `native_decide`.
- The repository's GitHub CI built the project
  ([run 49318970623](https://github.com/igor-kortchemski/burning-number-conjecture/actions/runs/49318970623)).
- The submitter's run of the full Palomar mechanical preflight passed
  ([run 49325590010](https://github.com/igor-kortchemski/burning-number-conjecture/actions/runs/49325590010)):
  Comparator with Lean's kernel, and the con-ron and nanoda kernels, accepted
  both theorems. This run is predictive; it is distinct from Palomar's own
  verification of a submitted commit.
- An independent statement review compared both theorems with the
  manuscript, including the boundary cases $n=(10^{87}-1)^2$, which is
  excluded, and $k=10^{87}$, which is included. A separate coverage review
  matched the numbered results above. The author approved the two statements.
