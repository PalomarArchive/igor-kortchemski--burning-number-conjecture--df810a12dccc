# Proof correspondence

- Theorem 1.1 is proved by `Burning.theorem_1_1`. The graph-to-real-tree
  construction and rounding of centres establish
  `Burning.graph_target_of_compact_target`, which applies Theorem 1.2.
- Theorem 1.2 is proved by `Burning.theorem_1_2`. The compactness argument
  `Burning.compact_of_cases` combines the eventual geometric alternative and
  the two finite-tree covering results.
- `Burning.alternative` proves the specialization of Proposition 1.4 used in
  Theorem 1.2, with $\epsilon=10^{-32}$ and $B=10^{34}$. It gives both the
  few-leaf and large-packing conclusions at the required thresholds.
- Proposition 1.5 is proved by `Burning.few_case`.
- Proposition 1.6 is proved by `Burning.many_case`. It builds the raised tree
  from extremal packings, handles the regular and zero-defect allocations and
  projects the resulting labelled cover onto the original tree.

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
  6.2 are formalized. Lean checks the charged branch split, the odd-width
  assignment, and the final geometric cover for strictly separated leaves.
- In Section 7, Lean checks the append-set budget, the central exception
  assignment, the disjoint triple supply, the initial allocations, and the
  ordering of the final groups. The final assembly accounts for every label.
- A sequence sharing one price and satisfying the typical-piece limit
  condition meets the original interval or star alternative.

## Verification

The December 2026 local checks covered
`155796048ca137b41d7660393265e474537e2435` with Lean 4.35.0. The strict Lake
build completed 9,286 jobs. The separate Challenge build elaborated both
statement declarations with its two intentional placeholders.

Lean's Comparator matched `Burning.theorem_1_1` and `Burning.theorem_1_2`
using the local Challenge and Solution exports. Lean replayed the proof export
in its kernel. The bundled NanoDa and con-ron checkers also accepted that export
in offline Linux sandboxes. An audit of 4,088 development declarations found
zero nonstandard axiom uses. The main proofs use `propext`, `Classical.choice`,
and `Quot.sound`.

Two independent agents provisionally approved the correspondence of the main
statements to the manuscript before final proof assembly. Human ratification
and the full Palomar preflight on a public submission commit are pending.
