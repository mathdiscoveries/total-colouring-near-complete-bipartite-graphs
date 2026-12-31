# Total colouring of near-complete bipartite graphs (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

All graphs are finite and simple, and a bipartite graph `G` has two named nonempty sides `A` and `B`.
`D` is the maximum degree, `N` is the size of the larger side, and `J` is the bipartite complement: the
same sides and exactly the missing cross edges. A *total colouring* gives colours to the vertices and
the edges so that adjacent vertices, edges that share a vertex, and an edge and its ends have different
colours. `χ''(G)` is the least number of colours. `G` is *Type 1* if `χ''(G) = D + 1` and *Type 2* if
`χ''(G) = D + 2`. `G` is *near-complete* if every vertex is adjacent to at least `1 - 10⁻⁵` of the
opposite side.

An *absence system* consists of a set `P(v)` of `D + 1 - deg(v)` of the `D + 1` colours for every vertex
`v` and a proper vertex colouring `f` with `f(v)` in `P(v)`, such that every colour lies outside `P(v)` for
equally many vertices `v` of the two sides. No edge colouring is part of it. The main statement says that a
near-complete bipartite graph with `N ≥ n₀` is Type 1 exactly when it has an absence system.

## Scope and Verified Claims

The library imported by `Solution.lean` proves **6 of 6** compared theorems. The proofs have no `sorry`
or `native_decide` and use only `propext`, `Classical.choice` and `Quot.sound`. The specification in
`Challenge.lean` uses 6 `sorry` placeholders, and `comparator.json` selects the 6 theorems.

`near_complete_bipartite_colouring` has one hypothesis from the literature, `ThreeDimensionalMatchingHard`.
The theorem on triangle decompositions, `TripartiteTriangleDecomposition`, is proved as
`tripartiteTriangleDecomposition` from the included public Lean proof described under "Included public
proof" below. The other 5 theorems have no external hypothesis.

1. `near_complete_bipartite_colouring`. If the NP-hardness of three-dimensional matching (the hypothesis ThreeDimensionalMatchingHard) holds, then parts (1) to (7) hold with n_0 = max(10^12, 2 m_T), where m_T is the least number m_0 such that the conclusion of the theorem on triangle decompositions (TripartiteTriangleDecomposition, proved here) holds for gamma = 0.008 and all part sizes m >= m_0, for bipartite graphs G with nonempty sides of sizes a and b, N = max(a, b), maximum degree D and bipartite complement J, with N >= n_0 in every statement about all graphs. (1) If all degrees are at least 0.99 N, D <= q <= 1.01 N, and the sets P(v) of q - deg(v) of the q colours leave equally many vertices on the two sides to every colour, with at most N/70 vertices per side missing a colour outside a set of at most N/1000 exceptional colours, and with each exceptional colour left to no vertex or to at least N/20 vertices per side, then G has a proper edge colouring in which P(v) is exactly the set of colours absent at v. In the other parts G is near-complete, except for the first statement of (6b). (2) G is Type 1 if it has an absence system and Type 2 otherwise. (3) If a < b then G is Type 1, unless b = a+1 and D = a. In that case, if all vertices of A have degree D, then G is Type 1 exactly when a loopless digraph on B with no repeated arcs has out-degree and in-degree at each y equal to the number of non-neighbours of y in A; both outcomes occur for arbitrarily large N. (4) and (5a) For a = b = n with shortfall d = nD - e(G): D <= n-2 and d >= n-D-1 give Type 1; for D <= n-2 and d <= n-D-2 a Type 1 graph has disjoint K_{s_i,s_i} in J with the sum of the s_i - 1 at least n-D-1-d, and for D <= n-2 and J without 4-cycles Type 1 is equivalent to d >= n-D-1; for D = n Type 1 is equivalent to e(J) + nu(J) >= n; d >= n gives Type 1; for D = n-1, deficiencies of at most d/2 give Type 1. The examples of (4b) and (5b) exist for all large n, and no constant above 1/2 suffices in (5a). (5c) Deciding Type 1 is NP-complete for equal sides n >= n_0 and D = n-1, also when J has no cycle shorter than 10 and at most two vertices of degree above 3, and also when J has no cycle shorter than 10 and exactly two vertices of degree above 3. (6a) For every fixed h other than 1 it is in P for D = n-h. (6b) If J is k-regular with k <= n/100, then the total chromatic number is n-k+1 exactly when the vertices can be partitioned into at most n-k+1 sets that each induce a K_{s,s} with s >= 1 in J; for every real t with 0 < t < 1 deciding Type 1 is NP-complete when J is k-regular with k <= n^t. (7) The least number of colours of a proper edge colouring in which all vertices see different colour sets is the least k with binomial(k, j) >= n_j for all j, where n_j counts the vertices of degree j; for 2 <= a < 0.995 b it is D if exactly one vertex has degree D, and D+1 otherwise.
2. `type_one_or_two`. For every bipartite graph with nonempty sides the total chromatic number is D+1 or D+2, and if it is D+1 then the graph has an absence system.
3. `shortfall_eq_sum`. For a bipartite graph with sides of equal size n, the shortfall nD - e(G) is the sum of the deficiencies D - deg(v) over A, and also over B.
4. `packing_of_type_one`. For a bipartite graph with sides of equal size n and total chromatic number D+1, J contains pairwise vertex-disjoint K_{s_i,s_i} with s_i >= 2 and with the sum of the s_i - 1 at least n-D-1-d, where d is the shortfall and a negative number is read as 0.
5. `square_free_type_two_examples`. For every h >= 2 and all large n (depending on h) there is a near-complete graph with sides of size n, D = n-h, shortfall h-2, no 4-cycle in J and total chromatic number D+2.
6. `half_deficiency_type_two_examples`. For every even d >= 6 and all large n (depending on d) there is a near-complete graph with sides of size n, D = n-1 and shortfall d, in which one vertex has deficiency d/2+3, all others have deficiency at most d/2, and the total chromatic number is D+2.

The remaining hypothesis is a published theorem that is not proved here. See `BARRIERS.md`.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `AbsenceSystemsCharacteriseTypeTotalColouringNear/`: the library. The files below are in this folder.
- `Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Main.lean`: the whole result, `type_one_or_two` and `shortfall_eq_sum`.
- `Basic.lean`, `System.lean`, `Classes.lean`: degrees, realisations as tables, the two types, and class
  systems, in which a vertex may have fewer colours than an absence system asks for.
- `Matching.lean`, `Assign.lean`: perfect matchings, edge colourings, zero-one matrices with given sums, and
  largest assignments with capacities.
- `TriangleDecomposition.lean`: the theorem on triangle decompositions, `tripartiteTriangleDecomposition`,
  from `BKLOT.cor16_ablp`.
- `Triangles.lean`, `Palette.lean`: part (1), from the theorem on triangle decompositions.
- `Equal.lean`: sufficiency in part (2) for equal sides.
- `Unequal.lean`, `UnequalClasses.lean`, `UnequalExchange.lean`, `UnequalFlip.lean`, `UnequalGap.lean`,
  `UnequalReserve.lean`, `UnequalRule.lean`, `UnequalSystem.lean`: parts (2) and (3) for unequal sides.
- `Directed.lean`, `DirectedExamples.lean`: the test by directed graphs in part (3), and its examples.
- `Counting.lean`: the counting of classes, and `packing_of_type_one`.
- `Gap.lean`, `GapAssign.lean`, `GapBase.lean`, `GapRegroup.lean`, `GapSupply.lean`: part (4a).
- `FullDegree.lean`, `FullDegreeHalf.lean`: parts (4c), (4d) and (5a).
- `Examples.lean`, `ExamplesStars.lean`: the examples of parts (4b) and (5b).
- `GraphCode.lean`, `Membership.lean`: bit strings of graphs, reductions, and membership in NP.
- `Hardness.lean`, `HardnessClass.lean`, `HardnessCode.lean`, `HardnessFactor.lean`, `HardnessGadget.lean`,
  `HardnessGraph.lean`, `HardnessLabels.lean`, `HardnessStars.lean`, `HardnessSystem.lean`: the reduction of
  part (5c).
- `Algorithm.lean`, `AlgorithmCertificate.lean`, `AlgorithmFull.lean`, `AlgorithmMatching.lean`,
  `AlgorithmSearch.lean`: the algorithm of part (6a).
- `Regular.lean`, `RegularBridge.lean`, `RegularBuild.lean`, `RegularCode.lean`, `RegularCopies.lean`,
  `RegularCore.lean`, `RegularCount.lean`, `RegularCriterion.lean`: part (6b), the criterion and the
  reduction.
- `Distinguishing.lean`, `DistinguishingCount.lean`, `DistinguishingDeal.lean`, `DistinguishingMiddle.lean`,
  `DistinguishingNear.lean`, `DistinguishingPotential.lean`, `DistinguishingSeparate.lean`,
  `DistinguishingSmall.lean`, `DistinguishingSwap.lean`: part (7).
- `TripleMatching.lean`: three-dimensional matching is in NP.
- `Toolkit/`: polynomial-time functions and the simulation of the Turing machines of Mathlib.
- `Verify.lean`, `Sanity.lean`, `SmallGraphs.lean`: printed axioms, tests of the definitions and
  hypotheses, and the small graphs that the tests use.

`Toolkit/Stack.lean`, `Toolkit/Tree.lean`, `Toolkit/Feasible.lean` and `Toolkit/Arith.lean` are adapted from the
package `DynamicFlows` by the same author (*Polynomial-time minimum cuts over all time with one capacity
change*). `Toolkit/Simulate.lean` and the reader of pairs of bit strings in `TripleMatching.lean` are adapted from
the package `TwoSidesColouringNumbersDeepen3` by the same author. `sources/lean-proof.md` lists where the Lean
proof departs from the written proof.

## Included public proof

The folders `BKLOT`, `PartiteFractional`, `ErdosPaperI` and `LeanPool` hold the Lean files that
`BKLOT.cor16_ablp` imports, from four Apache-2.0 packages by Juan Pablo Traverso Gianini. Each file keeps its
copyright header and has one added note naming its source and commit. The notes also identify
changes to implicit parameters and Mathlib imports, including the explicit import of `Mathlib.Combinatorics.SimpleGraph.DegreeSum`
in `BKLOT/Vendor/ATPLib/Internal/AX1/CoreGapRegularFamily.lean`.
Each folder also contains its package's `LICENSE` (Apache License 2.0). The four folders are declared as libraries in
`lakefile.toml`, with `autoImplicit` and `relaxedAutoImplicit` disabled throughout the package.

| Folder | Lean source files | Source (Apache-2.0) | Commit |
|---|---|---|---|
| `BKLOT` | 149 | https://github.com/jtraverso/triangle-decompositions-tripartite (archived as `PalomarArchive/jtraverso--triangle-decompositions-tripartite--9560d1b43409`) | `fd5c713e00cc` |
| `PartiteFractional` | 12 | https://github.com/jtraverso/fractional-triangle-decompositions-tripartite | `d2331132eac8` |
| `ErdosPaperI` | 1 | https://github.com/jtraverso/erdos81-fractional-split-profiles | `f8690bcba57b` |
| `LeanPool` | 1 | https://github.com/jtraverso/dross-fractional-triangle-decomposition | `7720b7b591e6` |

The upstream packages were written for Lean `v4.35.0-rc3`; here they build with this package's Lean `v4.35.0`
and Mathlib `v4.35.0`.

## Prior Work and Antecedents

- **Ben Barber, Daniela Kühn, Allan Lo, Deryk Osthus and Amelia Taylor**, *"Clique decompositions of multipartite graphs and completion of Latin squares"* (`https://arxiv.org/abs/1603.01043`) — Theorem 1.2(i) and Corollary 1.6. The case of triangles of Theorem 1.2(i) is TripartiteTriangleDecomposition. tripartiteTriangleDecomposition in TriangleDecomposition.lean proves it from Corollary 1.6 for triangles with the fractional threshold 0.769 - 1/20000, BKLOT.cor16_ablp, whose Lean proof by Juan Pablo Traverso Gianini is included in the folder BKLOT.
- **J. Allsop, C. Bowtell, T. Lesgourgues and K. Petrova**, *"Improved bounds on completion of partial Latin squares"* (`https://arxiv.org/abs/2609.37877`) — Theorem 1.3. The theorem states a positive margin below 0.769. Its Lean proof by Juan Pablo Traverso Gianini is included in the folders PartiteFractional, ErdosPaperI and LeanPool. That proof takes the margin to be 1/20000, giving the bound 0.769 - 1/20000 used by BKLOT.cor16_ablp.
- **Michael R. Garey and David S. Johnson**, *"Computers and Intractability: A Guide to the Theory of NP-Completeness"* (`https://zbmath.org/3639144`) — Appendix, problem [SP1], THREE-DIMENSIONAL MATCHING. The written proof cites the NP-completeness of THREE-DIMENSIONAL MATCHING. Its NP-hardness is the assumed hypothesis ThreeDimensionalMatchingHard, used for clauses (5c) and (6b) of near_complete_bipartite_colouring. It is not proved here. TripleSystem.inNP_hasMatching proves the membership in NP directly for the encoding by a table, and Sanity.npComplete_pos combines the two.
- **A. J. W. Hilton**, *"The total chromatic number of nearly complete bipartite graphs"* (`https://doi.org/10.1016/0095-8956(91)90085-X`) — Main theorem, as stated in zbMATH 24672; J. Combin. Theory Ser. B 52 (1991), 9-19. Hilton's theorem says that K_{n,n} minus the edges of J has total chromatic number n+2 if and only if e(J) + nu(J) <= n-1. For near-complete graphs with n >= n_0 and D = n, clause (4c) of near_complete_bipartite_colouring gives the equivalent criterion for Type 1 by another argument, and type_one_or_two passes from one type to the other. If D < n, both sides of the equivalence are false, since the total chromatic number is at most D+2 <= n+1 and e(J) >= n. The paper was read through its review only.
- **Peiwei Wu and Qian Peng**, *"Type 1 total coloring below half the order"* (`https://doi.org/10.5281/zenodo.24991019`) — Proposition 6.1 and Theorem 8.1. Proposition 6.1 is a criterion by partitions into balanced bicliques for regular bipartite components of degree m - o(m), and Theorem 8.1 gives the criterion e(J) + nu(J) >= d for independent shores of equal size m = d under the structural and small-error hypotheses (7) and (12). Clauses (6b) and (4c) of near_complete_bipartite_colouring prove such criteria by another argument, (6b) for k-regular J with k <= n/100.
- **Bor-Liang Chen, Lei Dong, Qi-Zhang Liu and Kuo-Ching Huang**, *"Total colorings of equibipartite graphs"* (`https://doi.org/10.1016/S0012-365X(98)00118-6`) — Main theorem, as stated in zbMATH 1321837; Discrete Math. 194 (1999), 59-65. For (n-2)-regular K_{n,n} minus the edges of J with n >= 5 the total chromatic number is n-1 if and only if J contains a 4-cycle. For n >= n_0, clause (4b) of near_complete_bipartite_colouring proves one direction by another argument: without a 4-cycle in J the graph is Type 2. The paper was read through its review only.
- **Tyler B. Hughes**, *"Partial Results on Total Coloring: Möbius Ladders, Prisms, Dense Bipartite Graphs, and Separating Families"* (`https://github.com/mathdiscoveries/vizing-total-coloring`) — VizingTotal.paper_twofactor and VizingTotal.paper_c2n. These theorems say that K_{n,n} minus a 2-factor without 4-cycles is Type 2. Theorems type_one_or_two and packing_of_type_one give this for every n by the counting of absence systems.
- **Ján Černý, Mirko Horňák and Roman Soták**, *"Observability of a graph"* (`https://dml.cz/handle/10338.dmlcz/136662`) — Theorem 2.5; Mathematica Slovaca 46 (1996), 21-31. The least number of colours of a vertex-distinguishing proper edge colouring is n+1 for K_{m,n} with 2 <= m < n and n+2 for K_{n,n}. For sides of size at least n_0, clause (7) of near_complete_bipartite_colouring proves by another argument that this number is the counting bound for every near-complete bipartite graph, and gives the value n+1 when 2 <= m < 0.995 n.
- **Guantao Chen, Frederic Folz and Songling Shan**, *"Sharp bounds for the Overfull Conjecture in graphs and multigraphs"* (`https://arxiv.org/abs/2611.32763`) — Theorem 5.1. Treats edge colourings with prescribed palettes under odd-walk, palette size, request count and uniform omission conditions. Clause (1) has other hypotheses, with explicit constants and exceptional colours.
- **Flora C. Bowditch and Peter J. Dukes**, *"Fractional triangle decompositions of dense 3-partite graphs"* (`https://arxiv.org/abs/1510.08998`) — Theorems 1.2 and 1.3. Context for the degree threshold of triangle decompositions of tripartite graphs.
- **Bor-Liang Chen, Chun-Kan Cheng, Hung-Lin Fu and Kuo-Ching Huang**, *"A study of the total chromatic number of equibipartite graphs"* (`https://doi.org/10.1016/S0012-365X(97)00160-X`) — As reported in zbMATH 1321837; Discrete Math. 184 (1998), 49-60. Context: a graph with D = n-1 that refutes a conjectured criterion by biconformability. The article was not read; this account follows the review.
- **A. G. Chetwynd and A. J. W. Hilton**, *"Some refinements of the total chromatic number conjecture"* (`https://zbmath.org/4108788`) — zbMATH 4108788; Congressus Numerantium 66 (1988), 195-216. Context: conjectures on Type 1 graphs, also for bipartite graphs. Read through its review only.
- **Colin J. H. McDiarmid and Abdón Sánchez-Arroyo**, *"Total colouring regular bipartite graphs is NP-hard"* (`https://doi.org/10.1016/0012-365X(92)00058-Y`) — Abstract; Discrete Math. 124 (1994), 155-162. A neighbouring question: the complexity for k-regular bipartite graphs with k >= 3 fixed. Clauses (5c) and (6b) concern near-complete graphs.
- **József Pintér**, *"Conformability is NP-complete, even on connected regular graphs"* (`https://arxiv.org/abs/2606.21534`) — Theorem 2. A neighbouring question: the complexity of conformability on regular graphs of odd order.
- **Luerbio Faria, Mauro Nigro and Diana Sasaki**, *"A polynomial-time algorithm for conformable coloring on regular bipartite and subcubic graphs"* (`https://doi.org/10.1016/j.disopt.2024.100865`) — Abstract; Discrete Optimization 55 (2025). A neighbouring question: conformable vertex colourings of regular bipartite graphs.
- **G. M. Hamilton, A. J. W. Hilton and H. R. F. Hind**, *"Totally Critical Even Order Graphs"* (`https://doi.org/10.1006/jctb.1999.1902`) — Abstract; J. Combin. Theory Ser. B 76 (1999), 262-279. Context on graphs that are critical for the total chromatic number.
- **A. C. Burris and R. H. Schelp**, *"Vertex-distinguishing proper edge-colorings"* (`https://doi.org/10.1002/(SICI)1097-0118(199710)26:2<73::AID-JGT2>3.0.CO;2-C`) — Abstract; J. Graph Theory 26 (1997), 73-82. Poses the question how far the least number of colours is from the counting bound k(G), and gives general upper bounds.
- **Yuping Gao, Songling Shan, Guanghui Wang and Yiming Zhou**, *"Vertex-distinguishing edge coloring of graphs"* (`https://arxiv.org/abs/2512.10827`) — Section 1, Theorems 1.2 and 1.3. Context: upper bounds in terms of k(G) for general and for regular graphs, and an account of earlier bounds.
- **P. N. Balister, A. Kostochka, Hao Li and R. H. Schelp**, *"Balanced edge colorings"* (`https://doi.org/10.1016/S0095-8956(03)00073-X`) — As reported in arXiv:2512.10827, Section 1; J. Combin. Theory Ser. B 90 (2004), 3-20. Context: the upper bound k(G)+1 under Δ(G) ≥ √(2|V(G)|) + 4 and δ(G) ≥ 5, as reported in the introduction of Gao et al. We read Gao et al. (arXiv:2512.10827v1) in full. Our account of Balanced edge colorings is secondary.
- **Cristina Bazgan, Amel Harkat-Benhamdine, Hao Li and Mariusz Woźniak**, *"A note on the vertex-distinguishing proper coloring of graphs with large minimum degree"* (`https://doi.org/10.1016/S0012-365X(00)00428-3`) — As reported by Gao and coauthors in arXiv:2512.10827; Discrete Math. 236 (2001), 37-42. Context: the upper bound D+5 for graphs admitting a vertex-distinguishing proper edge colouring and having minimum degree above a third of the order. This is a secondary account from Gao and coauthors.
- **M. Behzad, G. Chartrand and J. K. Cooper**, *"The Colour Numbers of Complete Graphs"* (`https://doi.org/10.1112/jlms/s1-42.1.226`) — As reported in arXiv:2612.00306. Context: the complete graph K_n is of Type 1 for odd n and of Type 2 for even n. This is a secondary account from Su and Zhu.
- **Rongjin Su and Enqiang Zhu**, *"Total chromatic numbers of line graphs of complete graphs and complete bipartite graphs"* (`https://arxiv.org/abs/2612.00306`) — arXiv version 1. Treats a neighbouring question: total colourings of line graphs. It is also the source of the account of Behzad, Chartrand and Cooper.
- **Jayabalan Geetha, Narayanan Narayanan and Kanagasabapathi Somasundaram**, *"Total colorings-a survey"* (`https://doi.org/10.1080/09728600.2023.2187960`) — Abstract; AKCE Int. J. Graphs Comb. 20 (2023), 339-351. A survey of total colouring.
- **Hian-Poh Yap**, *"Total Colourings of Graphs"* (`https://doi.org/10.1007/BFb0092895`) — Lecture Notes in Mathematics 1623 (1996). A monograph on total colouring.

## Novelty

The criterion of part (2) in its generality, the thresholds of parts (4a) and (5), the NP-completeness of part
(5c) for `D = n - 1` and the exact value of part (7) for near-complete bipartite graphs were not found in the
searches logged, which do not exclude an earlier source that they missed. Part (4c), the case `k = 2` of
part (6b) and the complete bipartite cases of part (7) recover known results, as listed above.

## Verification

```sh
lake exe cache get
lake build
lake env lean AbsenceSystemsCharacteriseTypeTotalColouringNear/Verify.lean
```

`Verify.lean` prints the axioms of library declarations, including the six compared theorems,
`tripartiteTriangleDecomposition` and `BKLOT.cor16_ablp`.

The recorded output of `Verify.lean` is `AbsenceSystemsCharacteriseTypeTotalColouringNear/axioms.out`. For
`BKLOT.TInput.zv_ge` it lists `propext` and `Quot.sound`. The sealed kernel replay of this library, made
separately for the companion paper, also lists `Classical.choice` for that theorem. Both sets lie within the
three permitted axioms `propext`, `Classical.choice` and `Quot.sound`.

Companion page: https://mathdiscoveries.org/results/total-colouring-near-complete-bipartite-graphs

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
