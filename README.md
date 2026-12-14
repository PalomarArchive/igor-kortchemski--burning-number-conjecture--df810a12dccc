# The burning number conjecture for sufficiently large graphs

A Lean 4 formalization of the eventual exact burning bound for finite connected
graphs and the corresponding covering theorem for compact real trees.

The local candidate proves the graph-to-tree reduction, the eventual geometric
alternative, and the few-leaf covering case. The compact real-tree theorem and
its graph corollary still require the many-mark covering case. The
[proof correspondence](docs/coverage.md) records the verified components.

## Statements

| Manuscript | Statement | Proof status |
| --- | --- | --- |
| Theorem 1.1 | Every sufficiently large connected graph with $n$ vertices has burning number at most $\lceil\sqrt{n}\rceil$. | Reduced to Theorem 1.2 |
| Theorem 1.2 | For all sufficiently large $k$, a nonempty compact real tree of length at most $k^2$ is covered by one closed ball of radius $j+1/2$ for each $0\le j<k$. | Many-mark case pending |

The [Challenge](Challenge.lean) contains the two statements. The proof library
starts at [Burning.lean](Burning.lean).

## Build

With the pinned Lean toolchain installed, run the following commands.

```sh
lake exe cache get
lake build Burning Solution
lake build Challenge
```

The Challenge target contains two intentional statement placeholders. The draft
Comparator configuration selects those statements and requires the completed
proofs in the Solution.
