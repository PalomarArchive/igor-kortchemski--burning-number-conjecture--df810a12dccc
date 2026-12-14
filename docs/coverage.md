# Proof correspondence

- Theorem 1.1. The graph-to-real-tree construction and rounding of centres
  establish `Burning.graph_target_of_compact_target`. Its hypothesis is the
  full compact-tree theorem.
- Theorem 1.2. `Burning.compact_of_cases` derives the target from an eventual
  geometric alternative and two finite-tree covering results.
- Proposition 1.4 supplies the geometric alternative. Its compactness,
  rounding, and concentration argument is still open.
- Proposition 1.5 is proved by `Burning.few_case`.
- Proposition 1.6 is still open. Supporting geometry, radius assignments,
  and the separated-leaf reduction are in the library.

## Checked proof components

- The finite-span split lemma constructs its one-ball and two-ball covering families.
- Finite column-cover integrality, sparse deterministic mixture rounding,
  tail-count matching, and the geometric enlargement of net covers are
  formalized with their explicit hypotheses.
- The balanced bounded-length decomposition, exact contour coding, and
  passage of finite measures and distances to a contour limit are formalized.
  The equality criterion for mass and length in the limit is formalized.
- The finite atomic mass estimate and its extension to compact subtrees
  are formalized. The compact rigidity theorem classifies every qualifying
  price and measure as the interval or finite unit-star case.
- The cut partition and the length savings in Section 5.1 are formalized,
  along with the two-direction shallow sweep, overlap estimates, and
  long-walk or small-ball reduction for each final component.
- The terminal branches and the residual depth estimate in Lemmas 6.1 and
  6.2 are formalized. The separated-leaf proof uses the charged branch
  split, with the combinatorial width assignment and the geometric cover
  verified against that interface.
- A sequence sharing one price and satisfying the typical-piece limit
  condition meets the original interval or star alternative.
