# The burning number conjecture for sufficiently large graphs

A Lean 4 formalization of the eventual exact burning bound for finite connected
graphs and the corresponding covering theorem for compact real trees.

The two main results are in [Solution.lean](Solution.lean). The
[proof correspondence](docs/coverage.md) maps the construction to the manuscript.

## Statements

| Manuscript | Statement | Proof status |
| --- | --- | --- |
| Theorem 1.1 | Every sufficiently large connected graph with $n$ vertices has burning number at most $\lceil\sqrt{n}\rceil$. | `Burning.theorem_1_1` |
| Theorem 1.2 | For all sufficiently large $k$, a nonempty compact real tree of length at most $k^2$ is covered by one closed ball of radius $j+1/2$ for each $0\le j<k$. | `Burning.theorem_1_2` |

The [Challenge](Challenge.lean) contains the two statements. The proof library
starts at [Burning.lean](Burning.lean).

## Build

With the pinned Lean toolchain installed, run the following commands.

```sh
lake exe cache get
lake build Burning Solution
lake build Challenge
lake comparator
```

The Challenge contains two intentional statement placeholders. Comparator checks
the corresponding Solution declarations and their axiom dependencies. The local
build and kernel checks are documented in the [verification record](docs/coverage.md#verification).
The Palomar full preflight is configured as a manually dispatched GitHub workflow.
