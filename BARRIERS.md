# Formalization Status (`AbsenceSystemsCharacteriseTypeTotalColouringNear`)

**Remaining barriers: 1, a cited theorem. It is a hypothesis of 1 of the 6 compared theorems. The other 5
have no external hypothesis.**

`Challenge.lean` is the specification and contains 6 proof placeholders. `Solution.lean` imports the proved
library. The library uses neither `sorry` nor `native_decide`, and `Verify.lean` reports only `propext`,
`Classical.choice` and `Quot.sound` for the 6 compared theorems.

| # | Compared theorem | Status | Hypotheses |
|---|---|---|---|
| 1 | `near_complete_bipartite_colouring` | proved under the hypothesis | `ThreeDimensionalMatchingHard` |
| 2 | `type_one_or_two` | proved | none |
| 3 | `shortfall_eq_sum` | proved | none |
| 4 | `packing_of_type_one` | proved | none |
| 5 | `square_free_type_two_examples` | proved | none |
| 6 | `half_deficiency_type_two_examples` | proved | none |

## Closed: the cited theorem `TripartiteTriangleDecomposition`

This was a hypothesis and is now proved, as `tripartiteTriangleDecomposition` in `TriangleDecomposition.lean`,
from `BKLOT.cor16_ablp`: Corollary 1.6 of the paper below for triangles, with the fractional threshold
`0.769 - 1/20000` in Traverso Gianini’s Lean proof of the result of Allsop, Bowtell, Lesgourgues and Petrova (arXiv:2609.37877, Theorem 1.3, which states a positive margin),
which is below `24/25`. The Lean proof of `BKLOT.cor16_ablp` is by Juan Pablo Traverso Gianini, Apache-2.0,
and its files are included in the folders `BKLOT`, `PartiteFractional`, `ErdosPaperI` and `LeanPool` (see
"Included public proof" in `README.md`).

- **Statement:** for every `γ > 0` there is an `m₀` such that, for all `m ≥ m₀`, a graph with three parts of size
  `m` and no edge inside a part has a decomposition into triangles if every vertex has equally many neighbours
  in the two other parts, and at least `(24/25 + γ) m` in each of them.
- **Citation:** Theorem 1.2(i) in B. Barber, D. Kühn, A. Lo, D. Osthus and A. Taylor, *Clique decompositions of
  multipartite graphs and completion of Latin squares*, [arXiv:1603.01043](https://arxiv.org/abs/1603.01043),
  for triangles.
- **What is proved here:** the theorem itself, in `TriangleDecomposition.lean` with the included files, and the
  passage from it to the palette theorem (1), in `Triangles.lean` and `Palette.lean`. All other parts use it
  through part (1) only.

## The cited hypothesis `ThreeDimensionalMatchingHard`

- **Class:** `external_literature_not_in_mathlib`.
- **Statement:** deciding whether a set of triples in the product of three sets of size `q` contains `q` triples,
  no two of which agree in a coordinate, is NP-hard under polynomial-time many-one reductions.
- **Citation:** problem [SP1], THREE-DIMENSIONAL MATCHING, in M. R. Garey and D. S. Johnson, *Computers and
  Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979.
- **Why it is not proved here:** Mathlib has no complexity classes and no NP-complete problem. A proof needs the
  Cook–Levin theorem for the Turing machines of Mathlib and the reductions from satisfiability.
- **What is proved here:** the reductions from three-dimensional matching, in the `Hardness` and `Regular`
  files, with their polynomial running time, and the membership in NP. The NP-hardness in clauses (5c) and (6b)
  uses this hypothesis, and no other clause does.

## Prior work

Hilton covers the full-degree case, Chen and coauthors the regular gap-two test, Hughes the square-free two-factor obstruction, Wu and Peng the sublinear regular gap, and Černý, Horňák and Soták the complete bipartite observability values. See README.md, Prior Work and Antecedents, for sources and the prescribed-palette comparison with Chen, Folz and Shan. These results impose no further external premise.

## Outside the compared statements

- Clause (3) gives the test by directed graphs only when all vertices of `A` have degree `D = |A|` and
  `|B| = |A| + 1`. For the other graphs with these side sizes and this maximum degree it gives no such test, and
  clause (2) still applies.
- The number `n₀` is `max(10¹², 2 m_T(0.008))`, where `m_T(0.008)` is the least number `m₀` that the cited
  theorem on triangle decompositions allows for `γ = 0.008`. No numerical value or bound for `m_T(0.008)` is
  given here.
