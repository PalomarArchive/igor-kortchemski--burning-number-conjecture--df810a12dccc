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
  The exact mass/length identity still uses the explicit mass inequality.
- The lower-scale recursion, compact-to-atomic mass reduction, and the
  strict-contact classification are developed in separate modules. Their
  remaining obligations are tracked by the theorem dependencies.
