# Where the Lean proof departs from the written proof

`Main.lean` proves all seven parts of [target.md](target.md) in one theorem. It has one hypothesis:
`ThreeDimensionalMatchingHard`, the cited NP-hardness of three-dimensional matching. The cited theorem on
triangle decompositions, `TripartiteTriangleDecomposition`, is proved in `TriangleDecomposition.lean` from
`BKLOT.cor16_ablp`, the included Lean proof of Corollary 1.6 of Barber, Kühn, Lo, Osthus and Taylor with the
fractional threshold of Allsop, Bowtell, Lesgourgues and Petrova. The other compared theorems have no such
hypothesis. This file says which Lean theorem proves each lemma or separate argument
of [proof.md](proof.md), and where Lean uses another argument.

In the tables, "proved" means that Lean proves the step as written, up to the way it is stated.
"Replaced" means that Lean reaches the conclusion that the later steps need by another statement, which the
row describes. Names are given without their namespace inside the library, and each one means the theorem or
definition of that name in the file that the table gives for it. For example, `exists_matrix_dense` in the
table for part (7) is `Distinguishing.exists_matrix_dense`, and `check_iff` in the table for part (6a) is
`Algorithm.check_iff`.

## Tools (section "Setting and tools")

| Step of the written proof | Lean | How |
|---|---|---|
| Triangle decomposition at relative degree at least `24/25 + γ` for every `γ > 0`, sufficiently large equal parts and equal degrees into the two other parts at each vertex | `tripartiteTriangleDecomposition`, `degTo_eq`, `card_part_eq`, `card_part`, `isTriangleDecomposition_of` (`TriangleDecomposition.lean`), `BKLOT.cor16_ablp` (`BKLOT/Thm11.lean`) | proved by taking the positive gap from `769/1000 - 1/20000` to `24/25 + γ`. Distinct triangles intersect in at most one vertex, so each covered edge lies in exactly one triangle |
| Minimum number of unassigned vertices for capacities, as a maximum over sets | `exists_max_assignment`, `card_none_add_sum_load`, `card_closed` (`Assign.lean`) | replaced: a largest assignment comes with a set `S` that contains the unassigned elements and whose neighbours are filled to capacity from inside `S`. The formula with the maximum over all sets is not stated |
| A given assignment grows to a largest one without a loss in any load | `exists_max_assignment` | proved |
| Equal sides of size `s` and minimum degree above `s/2` give a perfect matching | `exists_equiv_of_dense` (`Matching.lean`) | proved, with "at most half of the other side is missed" as the condition |
| A bipartite graph of maximum degree `D` has a proper edge colouring with `D` colours | `exists_edge_colouring`, from `exists_perms_of_regular` (`Matching.lean`) | proved |
| `D + 1 ≤ χ''(G) ≤ D + 2` | `exists_colouring_add_two`, `chi_eq_or` (`System.lean`) | proved |
| Zero-one matrices, condition (F) | `exists_matrix` (`Matching.lean`) | the sufficiency of (F) is proved, by Hall's theorem on a graph with a pair of vertices for each allowed cell, and not by flows. The necessity of (F) is used nowhere and is not proved |
| Exact row sums when both totals agree | `exists_matrix_exact` (`Matching.lean`) | proved |
| The case `S ≥ M(2T + Y)` | `exists_matrix_dense` (`UnequalRule.lean`) | proved for the case that is used: each row has one forbidden cell |
| Cyclic dealing | `exists_cyclic_deal`, `card_residue` (`Matching.lean`) | proved |

## Part (1) (section 1)

| Step | Lean | How |
|---|---|---|
| The number `n₀ = max(10¹², 2 m_T(0.008))` | `paletteBound_of_threshold` (`Palette.lean`), `near_complete_bipartite_colouring` (`Main.lean`) | proved: the first gives part (1) for `N ≥ max(10¹², 2 m₀)` and every `m₀` with `TriangleThreshold 0.008 m₀`, and the second takes the least such `m₀` for `m_T(0.008)` |
| A triangle decomposition of the graph on `A`, `B`, `[q]` is the edge colouring that is asked for | `realises_of_dec` (`Palette.lean`) | proved |
| Removal of a vertex with a perfect matching between its two neighbourhoods | `exists_partner`, `even3_strip`, `dec_strip`, `St.remove` (`Triangles.lean`) | proved |
| Removal of all exceptional colours, then of vertices until the parts have equal size | `St.removeAll` (`Triangles.lean`), `paletteBound_of_threshold` (`Palette.lean`) | proved with other bookkeeping, see below |
| The table of bounds and the last application of the cited theorem | `St.finish`, `paletteBound_of_threshold` | proved with other bookkeeping, see below |

One lemma, `St.remove`, removes a vertex of any of the three parts. It bounds the number of non-neighbours
of a vertex in another part by the original number plus the number of removed vertices of the third part. The
bounds therefore refer to a fixed set `F` of vertices that stay to the end, and they do not have to be
updated after each removal.

## Part (2), equal sides, and parts (4c), (4d) (section 2)

| Step | Lean | How |
|---|---|---|
| A Type 1 graph has an absence system | `hasAbsenceSystem_of_chi`, `RealisesAbsences.balanced` (`System.lean`) | proved |
| A realised absence system gives a total colouring | `type_one_of_realised` (`System.lean`) | proved |
| Small columns | `exists_small`, with `card_large`, `not_units_both`, `not_all_own` (`Equal.lean`) | proved with other constants, see below |
| Sufficiency for equal sides | `type_one_of_absence_equal` (`Equal.lean`) | proved |
| An absence system gives a class system | `HasAbsenceSystem.hasClassSystem`, `HasClassSystem.normal` (`Classes.lean`) | proved |
| Supplies give a class system | `hasClassSystem_of_supplies`, with `exists_trim` (`Classes.lean`) | proved. The supplies may be larger than the excesses, and are cut down |
| A class system gives an absence system | `HasClassSystem.hasAbsenceSystem` (`Classes.lean`) | proved. The remaining units are used one pair at a time |
| (C), the count of the classes | `card_classes`, `sum_min_add_excess`, `sum_excess` (`Counting.lean`) | proved |
| (C), `e ≤ d` | `sum_holdA_le`, `sum_holdB_le` (`Counting.lean`) | proved |
| (C), `n - ν(J) ≤ e` | `exists_matching_in_classes`, `card_le_matchingNumber` (`FullDegree.lean`) | proved, and used in `le_of_hasClassSystem` |
| (4d) | `hasClassSystem_of_le_shortfall` (`FullDegree.lean`), `type_one_of_classSystem` (`Equal.lean`) | proved: the first gives a class system, and `Main.lean` gets Type 1 from it with the second. See below |
| (4c) | `hasClassSystem_of_full_degree`, `le_of_hasClassSystem` (`FullDegree.lean`), `type_one_iff_of_full_degree` (`Main.lean`) | proved: the first two are about class systems, and the third passes to `χ''(G)`. See below |

*Small columns.* A column is large if it has more than `n/70` elements, where the written proof uses
`4√ε n`, and the second threshold is `n/140`. As in the written proof, a system with the least sum of squares
has no large column. The last two exchanges of the written proof are one move on four vertices in Lean.

*Class systems.* In Lean a class system consists of a proper vertex colouring with colours from
`Fin (D + 1)` and, for every vertex, a set of at most `def(v)` further colours, such that every colour occurs
equally often on the two sides. The two supplies of the written proof are these sets.

*(4c) and (4d).* The class systems for (4d) and for the sufficiency in (4c) come from
`hasClassSystem_of_matching`: the classes are the edges of a matching of
`J`, `m_B` pure classes on `A` and `m_A` pure classes on `B`. For (4d) the matching is empty. There is no
cyclic dealing: `exists_deal` gives every vertex a set of labels, at most as many as its deficiency, and the
class sizes are at most the numbers of vertices that hold the labels.

## Part (4a), and the packing and the examples of (4b) (section 3)

| Step | Lean | How |
|---|---|---|
| (H), `h u ≤ d` | `exists_base` (`GapBase.lean`), the conclusion `u * h ≤ ∑ y, δY y` | proved, for a partition from a largest matching |
| The regions that alternating paths reach | `exists_regions` (`GapBase.lean`) | proved as far as it is used: two closed sets with no edge between them |
| Assignments with capacity two, the numbers `α` and `λ` left over | `exists_double` (`GapAssign.lean`) | proved with another capacity rule, see below |
| First fact, `α ≤ τ` and the case of equality | `exists_double`, the conclusion `0 < α → h + α ≤ u` | replaced by `α < τ` when `α > 0` under the other capacity rule |
| Second fact, (S) | `exists_double`, the last conclusion | proved, with any one vertex left out and not only `b_*` |
| The classes and their number | `exists_base` (`GapBase.lean`), `hasClassSystem_of_shortfall` (`Gap.lean`) | proved |
| The repair for odd `τ = α = λ` | none | excluded since odd `α` is positive and then `α < τ` |
| Regrouping three edges, or two edges into a `K_{2,2}` | `few_bad`, `Grouping.step`, `Grouping.iterate` (`GapRegroup.lean`) | proved, as one operation for both cases |
| The check of the two supplies | `exists_supply`, `hasClassSystem_of_shapes` (`GapSupply.lean`) | proved from (F) |
| (4b), the packing | `packing_of_type_one` (`Counting.lean`) | proved, without a density or size hypothesis |
| (4b), no 4-cycle | `SquareFree.packing_eq_zero` (`Counting.lean`) | proved |
| (4b), Type 1 without 4-cycles exactly for `d ≥ n - D - 1` | `near_complete_bipartite_colouring` (`Main.lean`) | proved there, from (4a) and the packing |
| (4b), the examples | `shifts_squareFree`, `card_shifts_left`, `card_shifts_right`, `square_free_type_two_examples` (`Examples.lean`) | proved |

*Capacities.* The written proof gives the vertex `b_*` of largest deficiency the capacity one and all other
receivers the capacity two. In Lean every receiver has the capacity two, except that a vertex whose
deficiency is the whole shortfall `d` has the capacity one. If vertices are left over, this gives
`h + α ≤ u`, which is `α < τ`, and the same on the other side.

*Regrouping.* Lean dissolves one edge `E` at a time: its end in `A` joins the class of `F` and its end in `B`
joins the class of `L`, where `F = L` is allowed. The counts of unavailable vertices have other constants: at
most `2h` classes are unavailable, and at most `8n/10⁵` vertices on each side have no choice.

*Examples of (4b).* The graphs are those of the written proof. That they have no 4-cycle follows from the
uniqueness of `2^j + 2^k = 2^l + 2^i`, in place of the 2-adic valuation of differences.

## Part (5a), and the examples of (5b) (section 4)

| Step | Lean | How |
|---|---|---|
| (5a), the classes | `hasClassSystem_of_half` (`FullDegreeHalf.lean`) | proved. The matching and `u ≤ d` come from `exists_max_assignment`, see below |
| (5a), the two supplies | `exists_half_supply` (`FullDegreeHalf.lean`) | proved from (F), with the case distinction of the written proof |
| (5b), the graph and its degrees | `card_starA`, `card_starB`, `half_deficiency_type_two_examples` (`ExamplesStars.lean`) | proved |
| (5b), no class system | `half_deficiency_type_two_examples` | proved |
| (5b), sharpness of the constant | `no_constant_above_half` (`ExamplesStars.lean`) | proved |

*Class system of (5a).* The inequality `u ≤ d` and the facts on augmenting paths are read off the closed set of
`exists_max_assignment`, in place of a Hall witness and a path of length three. Lean needs neither
near-completeness nor a bound on `n` for the class system.

*No class system in (5b).* Lean gets `e = d` by counting the stars that contain a class with vertices on both
sides, and not from `ν(J) = n - d`.

## Unequal sides, parts (2) and (3) (section 5)

| Step | Lean | How |
|---|---|---|
| A side without a vertex of maximum degree | `type_one_of_no_max_left`, `type_one_of_no_max_right` (`UnequalFlip.lean`) | proved |
| Exchange of the names of the sides | `flip_chi`, `HasAbsenceSystem.flip` (`UnequalFlip.lean`) | proved |
| Completion rule, the units on `A` | `exists_units` (`UnequalRule.lean`) | proved with another choice, see below |
| Completion rule, the units on `B` and the palette theorem | `type_one_of_numbered_classes`, `type_one_of_classes` (`UnequalSystem.lean`) | proved |
| `w ≥ 2` | `type_one_of_gap_two` (`UnequalClasses.lean`) | proved, see below |
| `w = 1`, `h ≥ 1`, the `2h` disjoint cherries | `exists_cherries` (`UnequalGap.lean`) | proved |
| `w = 1`, `h ≥ 1`, the classes | `type_one_of_gap_one` (`UnequalGap.lean`) | proved, with `λ ≤ d_A` from the closed set of `exists_max_assignment` |
| `w = 1`, `h = 0`, `d_A ≥ n/1000` | `type_one_of_many_units` (`UnequalClasses.lean`) | proved |
| `w = 1`, `h = 0`, `d_A < n/1000`, few large columns | `card_large_le` (`UnequalReserve.lean`) | proved with the bound 100 in place of 71 |
| At most one colour with a small support that is not empty | `two_absentA_le` (`UnequalExchange.lean`), `ExchangeSetup.realises` (`UnequalReserve.lean`) | proved: the first bounds the sum of two columns on `A`, and the proof of the second gets from it, with `d_A < n/1000`, that every other colour has a support of at least `N/20` |
| The exchange of units | `ExchangeSetup.exists_partner`, `ExchangeSetup.exists_clear` (`UnequalExchange.lean`) | proved |
| The reserved matching | `ExchangeSetup.realises` (`UnequalReserve.lean`) | proved |
| `w = 1`, `h = 0`, `d_A < n/1000`, conclusion | `type_one_of_few_units` (`UnequalReserve.lean`) | proved |
| The unconditional cases of (3) | `type_one_of_lt` (`Unequal.lean`) | proved |
| Sufficiency in (2) | `type_one_of_absence_lt`, `type_one_of_absence_gt` (`Unequal.lean`) | proved |
| The criterion (2) for all side sizes | `type_one_of_absence`, `type_one_iff` (`Main.lean`) | proved |
| The test by directed graphs | `hasMissingDigraph_of_absence`, `absence_of_hasMissingDigraph` (`Directed.lean`) | proved |
| Type 1 occurs | `exists_directed_type_one` (`DirectedExamples.lean`) | proved |
| Type 2 occurs | `exists_directed_type_two` (`DirectedExamples.lean`) | proved |

*Units on `A`.* The written proof deals the colours greedily and always takes a least used one. Lean takes,
among the choices in which every prescribed colour occurs, one with the least sum of the squares of the
numbers of occurrences. With `M = ⌊|B| / 10⁵⌋` this gives `(x_c - 1)(D - M) ≤ d_A` for the number `x_c` of
units of colour `c` on `A`.

*`w ≥ 2`.* The classes on `B` are the pairs of consecutive vertices, with one single vertex at the end if `|B|` is
odd, so that some of the `D + 1` colours may stay without a class. The written proof uses all of them.

*Few units.* If a colour has a small support that is not empty, every other colour is seen by at least
`N/20` vertices of `A`. Lean then applies the palette theorem with all large columns as exceptional colours.

## Part (5c) (section 6)

| Step | Lean | How |
|---|---|---|
| Membership in NP | `inNP_typeOneIn` (`Membership.lean`) | proved for every class of graphs. The certificate is a total colouring, written as a table of bits |
| Three-dimensional matching with every element in one to three triples | `gad` (`HardnessGadget.lean`), `triples_of_factor`, `factor_of_triples` (`HardnessFactor.lean`) | replaced: the graph itself has copies of the elements, see below |
| From triples to a graph with a cherry factor | `triples_of_factor`, `factor_of_triples` (`HardnessFactor.lean`) | proved for the graph with copies |
| Degrees at most three | `card_gad_le` (`HardnessGadget.lean`) | proved |
| No cycle shorter than ten | `ten_le_card` (`HardnessGadget.lean`), `ten_le_length` (`HardnessClass.lean`) | proved for the graph with copies |
| The second copy with sides interchanged | `rel` (`HardnessStars.lean`), `factor_of_copies` (`HardnessGraph.lean`) | proved, with the double cover of the graph, see below |
| Type 1 forces a cherry factor | `class_bound`, `supply_le`, `cherries_of_system` (`HardnessStars.lean`), `factor_of_classSystem` (`HardnessGraph.lean`) | proved, with one inequality for each class |
| A cherry factor gives a class system | `supply`, `card_cls` (`HardnessSystem.lean`), `classSystem_of_factor` (`HardnessGraph.lean`) | proved |
| The graph lies in the class | `sparseGapOne` (`HardnessClass.lean`), `sparseGapOne_graphOf` (`Hardness.lean`) | proved |
| The two centres have degree more than three in `J`, and no other vertex has | `ncard_hubs` (`HardnessClass.lean`), `three_lt_leafNum`, `sparseGapTwo_graphOf` (`Hardness.lean`) | proved for `q ≥ 1`. The empty instance is replaced first, see below |
| Polynomial size and time | `polyTime_reduce` (`HardnessCode.lean`), `reduce_encode`, `polyTime_reduceTwo`, `reduceTwo_encode` (`Hardness.lean`) | proved on the Turing machines of Mathlib |
| (5c) | `npComplete_fixedGapOne`, `npComplete_sparseGapOne`, `npComplete_sparseGapTwo` (`Hardness.lean`) | proved, the second sentence for at most two and for exactly two vertices of degree more than three |

*Copies of the elements.* The written proof first changes the instance so that every element lies in one to
three triples. Lean leaves the instance as it is and puts the copies into the graph. Every element has
`q² + 1` copies in a row, and a connector with one private leaf is joined to each two consecutive copies. In
a partition into cherries every connector takes one copy, so exactly one copy is left for a triple. The nine
vertices `a_i`, `l_i`, `c_i` are present for all `q³` possible triples, and `a_i` is joined to a copy of its
element only if the triple is given in the instance. For the classes `FixedGap n₀ 1` and `SparseGapOne n₀` no
case distinction for empty instances is needed. For `SparseGapTwo n₀`, `reduceTwo` first replaces the instance
with `q = 0`, which has a matching, by the instance with `q = 1` and its one triple (`hasMatching_nonemptyOf`),
because for `q = 0` each centre has only one leaf.

*The count.* The written proof bounds the number of classes through the numbers `Φ` and `z`. Lean proves one
inequality for each class, with equality at a class that meets the two copies of the graph only if this class
is a cherry there, and adds these inequalities. The bound `m/3 ≤ r` is used only for the converse, where
`card_le_spare` (`HardnessSystem.lean`) derives it from the partition into cherries.

*The graph `J`.* Both sides of `J` have the same labels, and a vertex of the gadget graph on one side is joined
to its neighbours on the other side. For a bipartite graph this is the same as adding a copy with the sides
interchanged. The number of isolated edges is `n₀ + 10⁵ (L + 1)` and not the least one that suffices.

*Cycles.* In any nonempty set of gadget vertices where each vertex has two distinct neighbours in the set,
the proof counts five vertices for each of two coordinates of one triple, giving at least ten in all. This replaces the
argument on the segments of a cycle between elements, and it also excludes 4-cycles.

## Part (6a) (section 7, "Fixed `h`")

| Step | Lean | How |
|---|---|---|
| A polynomial algorithm for perfect matchings | `hasPerfect_iff`, `polyTime_hasPerfect` (`AlgorithmMatching.lean`) | replaced: prices in place of augmenting paths, see below |
| `h = 0` | `decideFull_iff`, `polyTime_decideFull` (`AlgorithmFull.lean`) | replaced: one question about a perfect matching in an enlarged graph, see below |
| `h ≥ 2`, normal form of a class system with exactly `n - h + 1` classes | `exists_largest` (`AlgorithmCertificate.lean`) | replaced: a class system with the most nonempty classes, see below |
| The bound `20h²` for the vertices outside single edges | `sum_exceptional`, `exists_certificate` (`AlgorithmCertificate.lean`) | replaced by the bound `10h` on each side |
| Every success of the search gives a class system | `Certificate.hasClassSystem` (`AlgorithmCertificate.lean`) | proved |
| The search and its running time | `check_iff` (`AlgorithmSearch.lean`), `search_iff`, `polyTime_search` (`Algorithm.lean`) | proved. The units are part of the search, and (F) is not used |
| (6a) for `h ≠ 1` | `inP_typeOneIn` (`Algorithm.lean`) | proved |
| (6a) for `h = 1` | `npComplete_fixedGapOne` (`Hardness.lean`) | proved as (5c) |

*Perfect matchings.* While there are free vertices on the left, the first of them takes a cheapest neighbour on the
right, if it has a neighbour, and raises the price of this neighbour by one. If there is a perfect matching,
no price exceeds `n`, so `n² + 1` rounds suffice.

*`h = 0`.* The condition `n ≤ e(J) + ν(J)` holds exactly if the following graph has a perfect matching: `J`
with `e(J)` new vertices on each side, each joined to the whole opposite side.

*`h ≥ 2`.* The written proof splits single edges off until there are `n - h + 1` classes. In a class system with
the most nonempty classes, either every class has at most one vertex on some side or all colours are used, and
this gives the bound. The search goes through lists of at most `20h` pairs of a vertex and a colour, for the
exceptional classes and for the units on each side.

## Part (6b) (section 7, "Regular partition criterion" to "Regularisation and padding")

| Step | Lean | How |
|---|---|---|
| The criterion by partitions into sets that induce some `K_{s,s}` | `chi_eq_iff_balanced`, `hasBicliquePartition_iff`, `chi_eq_iff_partition` (`RegularCriterion.lean`) | proved |
| Without `K_{3,3}`: `k - 1` disjoint squares whose deletion leaves a perfect matching | `no_third` (`RegularCore.lean`) and the count by weights (`RegularCount.lean`) | replaced, see below |
| Independent sets in graphs of maximum degree three, with its paths | `npComplete_regularComplement` (`Regular.lean`) | replaced by a reduction directly from three-dimensional matching |
| Subdivision, four isolates, the red and blue incidences, the squares `C_v` | `Core`, `Adj` (`RegularCore.lean`) | replaced by an explicit graph, see below |
| Private partners and connector paths, the residual matchings | `pairing`, `repr`, `exists_balanced_of_matching` (`RegularBuild.lean`) | replaced by loops of a symmetric relation, see below |
| A `k`-regular bipartite graph without 4-cycles, with a prime from Bertrand's postulate | `Inc`, `inc_square` (`RegularCopies.lean`) | replaced by a graph without a prime, see below |
| Regularisation without new 4-cycles | `card_rel`, `rel_square` (`RegularCopies.lean`), `compl_deg` (`RegularBridge.lean`) | proved for this graph |
| Padding, and membership in the class | `graphOf_mem` (`Regular.lean`) | proved with a fixed number of copies, see below |
| Correctness of the reduction | `hasMatching_iff` (`Regular.lean`) | proved |
| Polynomial size and time | `graphCode_encode`, `polyTime_graphCode` (`Regular.lean`) | proved on the Turing machines of Mathlib |
| Membership in NP | `inNP_typeOneIn` (`Membership.lean`) | proved |

*The core.* Let the instance have triples over sets of size `q`. The core is a symmetric relation with loops
allowed. Each side of `J` is a copy of `Vert (Core q) R k`, which includes the core and `R` copies of the
regular graph per core vertex. For every possible triple `t` it has vertices
`s t i` with `i < 4`, which form a square, and `p t i b` with `b < 2`. Every value `x` of a coordinate has a vertex
`v i x`, where the third coordinate is used for `i = 2` and for `i = 3`. If `t` is given in the instance and `x`
is its coordinate `i`, then `s t i`, `v i x`, `p t i 0` and `p t i 1` form a square. One more vertex, with a loop,
covers the case `q = 0`. The loops at the vertices `p t i b` do the work of the private partners and of the
connector paths.

*The count.* Here `k = 2q³ + 6q + 1`. The vertices `s t i` have weight 1, the vertices `v i x` have weight 3 and
the others have weight 0. A partition into `n - k + 1` classes is possible only if all inequalities of a count
by these weights are equalities, and this gives a matching of the triples. The count replaces the criterion by
`k - 1` disjoint squares, which is not a separate theorem in Lean. The exclusion of `K_{3,3}` is replaced by
`no_third`: two different vertices of the core have at most two common neighbours.

*The regular graph.* Its vertices on each side are the pairs `(X, Y)` with `X < k` and `Y < k²`, and `(X, Y)` is
adjacent to `(X', Y')` if `Y + Y' ≡ X X'` modulo `k²`. Every vertex `c` of the core gets the same number of copies
of this graph. In `k - deg c` of them the edge between the two vertices `(0, 0)` is replaced by two edges to
the two copies of `c`, and the others are the padding. The number of copies is `n₀ + 10⁵ k + k^L` with `L ≥ 1/t`,
and not the least one that suffices. The perfect matching inside a copy is given by a formula.

## Part (7) (section 8)

| Step | Lean | How |
|---|---|---|
| The lower bound `k(G)` | `le_choose_of_distinguishing` (`DistinguishingCount.lean`) | proved |
| The case `n = 1` | `star` (`DistinguishingCount.lean`) | proved |
| `D ≤ k(G) ≤ D + 2` | `exists_countingBound` (`DistinguishingCount.lean`) | proved |
| The value of `k(G)` for `n < 0.995N` | `countingBound_eq` (`DistinguishingCount.lean`) | proved |
| The swap lemma with the condition (W) | `exists_swap`, `exists_swapped` (`DistinguishingSwap.lean`) | proved under a weaker size condition, see below |
| Nearly equal sizes: singletons, dealing and column targets | `exists_offset_deal`, `exists_singletons`, `exists_matrix_dense` (`DistinguishingDeal.lean`) | proved with simpler targets, see below |
| Nearly equal sizes: conclusion | `near` (`DistinguishingNear.lean`) | proved |
| Intermediate sizes: sets that separate the vertices of `B` | `exists_separating` (`DistinguishingSeparate.lean`) | replaced: explicit sets in place of random ones, see below |
| Intermediate sizes: the enlarged graph | `enlarge` (`DistinguishingSeparate.lean`), `middle` (`Distinguishing.lean`) | proved with simpler numbers, see below |
| Intermediate sizes: the absent sets | `exists_dealt_rows` (`DistinguishingMiddle.lean`) | proved |
| Intermediate sizes: restriction to `G` | `distinguishing_of_enlarged` (`DistinguishingMiddle.lean`) | proved |
| Small side: different sets on `A` and the colouring row by row | `exists_distinct_sets`, `exists_rows` (`DistinguishingPotential.lean`) | proved |
| Small side, `n² ≤ N/2`: exchanges | `exists_exchange`, `exists_injective_columns` (`DistinguishingSmall.lean`) | proved |
| Small side, `n² > N/2`: a fixed edge in a uniform perfect matching | `exists_disjoint_matchings` (`DistinguishingPotential.lean`) | replaced: disjoint perfect matchings, see below |
| Small side, `n² > N/2`: the bound for the number of hits and the union bound | `exists_small_potential`, `exists_rows` (`DistinguishingPotential.lean`), `pow_bound` (`DistinguishingSmall.lean`) | replaced by a potential, see below |
| Small side: conclusion | `small` (`DistinguishingSmall.lean`) | proved |
| All sizes, and the exchange of the sides | `distinguishing` (`Distinguishing.lean`) | proved |

*The swap lemma.* Let `S` be the total size of the pool, `M` a bound for the sizes of its rows, `T` a bound for the
occurrences of a colour in the pool, and `T₀` one for the occurrences in all rows, also outside the pool. Lean
asks for `S > 2MT + 2T₀T` and for at least two colours in every protected row of the pool. It sums
the number of possible exchanges over the whole pool, and does not exclude
rows with a large intersection first.

*Nearly equal sizes.* The colours of the singleton rows are consecutive, first those of `B` and then those of `A`.
The column targets on `B` are only bounded by the average plus 3, where the written proof distinguishes three
ranges. The matrix on `B` exists because the total is at least the largest row size times the largest target.
Lean first removes the equal pairs inside `A` and then all pairs that contain a large row of `B`.

*Separating sets.* For each binary digit of the number of a vertex, 201 sets of size `w` separate the vertices
with the digit 1 from those with the digit 0. This takes at most `N/10⁵` reserved colours, in place of
`⌈210 ln N⌉`, and no probability.

*The enlarged graph.* With `Δ = max(N - k, 0)` each vertex `b` misses exactly `z_b + Δ` new vertices, and cyclic
dealing spreads these evenly over the new vertices up to one. The numbers `ξ`, `Σ` and `s_b` of the written proof
are not needed.

*The potential.* The potential of a partial colouring is the sum of `2^|S(b) ∩ S(b')|` over all ordered pairs of
different vertices of `B`, where `S(b)` is the set of the colours seen at `b` so far. In each row Lean builds many
pairwise disjoint perfect matchings by Hall's theorem, and by averaging one of them multiplies the potential by
at most `27/20`. Two vertices of `B` with the same final set would make the potential larger than this allows.
This replaces the random matchings, the conditional probabilities and the union bound.

## The finite computations (section 9)

Section 9 of the written proof describes finite computer checks. By its first sentence no step of the proofs
uses them, and they have no part in the Lean package.
