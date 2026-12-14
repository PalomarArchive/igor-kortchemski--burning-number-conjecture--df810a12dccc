# The burning number conjecture for sufficiently large graphs

A Lean 4 development for the eventual exact burning bound on finite connected
graphs and the corresponding covering theorem for compact real trees.

**Draft status.** The library proves the finite graph-tree realization and
reduces the graph theorem to the compact real-tree theorem. The compact
real-tree proof still requires the eventual geometric alternative and the two
covering cases. See the [mathematical correspondence](docs/coverage.md).

## Results

| Manuscript | Statement | Proof status |
| --- | --- | --- |
| Theorem 1.1 | The burning number of every sufficiently large connected graph with (n) vertices is at most (lceilsqrt nceil). | Reduced to Theorem 1.2 |
| Theorem 1.2 | For all sufficiently large (k), a nonempty compact real tree of length at most (k^2) is covered by one closed ball of radius (j+1/2) for each (0 leq j < k). | Open |

The [Challenge](Challenge.lean) gives the two statements. The proof development
starts at [Burning.lean](Burning.lean).

## Build

With the pinned Lean toolchain installed, run:

```sh
lake exe cache get
lake build
```

The Challenge is a separate target with two statement placeholders. The draft
Comparator configuration selects those statements. Both need corresponding
proofs in the Solution before Comparator can pass.
