# The burning number conjecture is true for sufficiently large graphs

A Lean 4 formalization of the two main results of the manuscript *The burning
number conjecture is true for sufficiently large graphs*
([hexagon:2612.02066](https://hexagonmath.org/2612.02066v1)), in its version
with explicit thresholds. **Both theorems are proved. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the
Challenge.**

Links: [statements](Challenge.lean) · [proofs](Solution.lean) ·
[correspondence with the manuscript](docs/coverage.md) · [verification](#build-and-verify).

## Statements

| Manuscript | Statement | Lean |
| --- | --- | --- |
| Theorem 1.1 | Every finite connected graph on $n>(10^{87}-1)^2$ vertices has burning number at most $\lceil\sqrt n\rceil$. | `Burning.theorem_1_1_explicit` |
| Theorem 1.2 | For every integer $k\ge10^{87}$, every nonempty compact real tree of length at most $k^2$ is covered by closed balls $B(x_j,j+1/2)$, $0\le j<k$. | `Burning.theorem_1_2_explicit` |

The burning number conjecture of Bonato, Janssen and Roshanbin asserts the
bound of Theorem 1.1 for every connected graph; the bound is attained by paths.
Theorem 1.1 proves it for all graphs with more than $(10^{87}-1)^2$ vertices.

The Lean statements encode a compact real tree by the four-point condition
and the existence of midpoints, and its length by the lengths of the subtrees
spanned by finitely many points. The burning number is the least length of an
ignition sequence, the fire started at step $i$ spreading for $k-1-i$ further
steps. [The correspondence record](docs/coverage.md) explains these encodings,
maps the 19 numbered results of the manuscript to their Lean proofs, and lists
the differences from the written proof.

## The proof

The library follows the manuscript. Theorem 1.1 is reduced to Theorem 1.2 by
realizing a spanning tree of the graph as a metric tree, and Theorem 1.2 to
finite trees by compactness. An uncovered finite tree yields, through a
fractional cover at a fixed mesh and the simultaneous rounding of Appendix A,
one common price for all its pieces. The price estimates of Appendix B then
force either few leaves after trimming (Proposition 1.3) or many distant points
(Proposition 1.4), and each gives a cover.

The proof starts at [Burning.lean](Burning.lean). The explicit argument of
Section 8 and Appendices A and B is in [Burning/Explicit](Burning/Explicit),
assembled in [Main.lean](Burning/Explicit/Main.lean).

## Build and verify

With the pinned Lean toolchain installed, run:

```sh
lake exe cache get
lake build --wfail Burning Solution
lake build Challenge
lake comparator
```

The Challenge states the two theorems with intentional placeholders, imports
only Mathlib, and is not imported by the proofs. Comparator checks that the
Solution proves the same statements, with the same definitions, using only
the permitted axioms ([comparator.json](comparator.json)). The checks run on
this candidate are recorded in the [verification record](docs/coverage.md#verification).

## Dependencies and license

The project uses Lean 4.35.0, Mathlib and the
[random-trees library](https://github.com/igor-kortchemski/random-trees-lean),
each pinned in [lake-manifest.json](lake-manifest.json). The code is released
under the [Apache License 2.0](LICENSE). The manuscript is not part of this
repository.

## Authorship

Formalized by Igor Kortchemski with AI agents. Codex, Kimi K3.1 Pro and
GPT-6.2 Sol wrote the proofs. Claude Code coordinated the campaign and audited
the results, Gemini Carbon reviewed the statements, and GPT-6.2 Sol audited
them independently. The author approved the two statements.
