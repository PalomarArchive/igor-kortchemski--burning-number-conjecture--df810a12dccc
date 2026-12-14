# Proof correspondence

- Theorem 1.1. The graph-to-real-tree construction and rounding of centres
  establish `Burning.graph_target_of_compact_target`. Its hypothesis is the
  full compact-tree theorem.
- Theorem 1.2. `Burning.compact_of_cases` derives the target from an eventual
  geometric alternative and two finite-tree covering results.
- Proposition 1.4 supplies the geometric alternative. Its compactness,
  rounding, and concentration argument is still open.
- Propositions 1.5 and 1.6 are the covering cases. Supporting arguments are in
  the library. Neither proposition has a complete Lean proof.

## Checked proof components

- The finite-span split lemma constructs its one-ball and two-ball covering families.
- Finite column-cover integrality, sparse deterministic mixture rounding,
  tail-count matching, and the geometric enlargement of net covers are
  formalized with their explicit hypotheses.
- The balanced bounded-length decomposition, exact contour coding, and
  passage of finite measures and distances to a contour limit are formalized.
  The equality criterion for mass and length in the limit is formalized.
- The finite atomic mass estimate and its extension to compact subtrees
  are formalized. Positive first contact forces a finite unit star.
- The cut partition and the length savings in Section 5.1 are formalized,
  along with a single shallow sweep step in either direction.
- The terminal branches and the residual depth estimate in Lemmas 6.1 and
  6.2 are formalized.
