All graphs are finite and simple. The two sides A and B of G are nonempty. Write |S| for cardinality, V(H) for the vertex set of a graph H, e(H) for its edge count and nu(H) for the largest number of pairwise vertex-disjoint edges. J has the same sides as G and precisely the missing cross edges. Write deg(v) for degree in G and D for its maximum. A k-regular graph has degree k everywhere. K_{s,t} has sides of positive integer sizes s,t and every cross edge. The index i ranges over a finite family of such subgraphs. Cycle lengths count edges. Opposite arcs in a directed graph are allowed.

For a positive integer q, [q] = {1,...,q}. A proper vertex colouring separates adjacent vertices, and a proper edge colouring separates edges sharing a vertex. A total colouring does both and separates each edge from each endpoint. Its minimum number of colours is chi''(G). Type 1 means chi''(G) = D + 1 and Type 2 means chi''(G) = D + 2. An incident edge colour is seen at its vertex and all other palette colours are absent. An absence system consists of sets P(v) contained in [D+1] of size D+1-deg(v) and a proper vertex colouring f with f(v) in P(v). For every c in [D+1], the numbers of vertices with c outside P(v) must be equal on A and B. No edge colouring is part of this definition.

For equal sides of size n write h = n-D and call d the shortfall on either side. The density hypothesis for (4)–(6) has one exception. The first sentence of (6b) uses just k <= n/100 in place of near-completeness. Deciding the type asks whether G is Type 1, with the stated graph restrictions promised and fixed parameters independent of the input. NP-completeness uses polynomial-time many-one reductions producing graphs in the specified class. In (7), j ranges over nonnegative integer degrees, n_j counts both sides together, k ranges over nonnegative integers and binomial(k,j) counts j-element subsets of [k], with [0] empty and the count zero for j > k. Distinctness compares every pair of different vertices, including across the sides.

Put eps = 10^(-5). There is an absolute integer n_0 such that the following hold. G is a bipartite graph with sides A, B, maximum degree D, N = max(|A|,|B|) >= n_0, and J is its bipartite complement. Call G near-complete if every vertex is adjacent to at least (1 - eps) of the opposite side.

(1) Palette theorem. Let every degree of G be at least 0.99N, let q be an integer with D <= q <= 1.01N, and give each vertex v a set P(v) of q - deg(v) colours from [q]. For a colour c let A_c, B_c be the sets of vertices v in A, B with c in P(v). Suppose |A| - |A_c| = |B| - |B_c| =: g_c for every c, and that |A_c|, |B_c| <= N/70 for all colours except at most N/1000, each exceptional colour having g_c = 0 or g_c >= N/20. Then G has a proper edge colouring with colours [q] in which P(v) is exactly the set of colours absent at v, for every v.

(2) Criterion. If G is near-complete, then chi''(G) = D + 1 if G has an absence system (see context), and chi''(G) = D + 2 otherwise.

(3) Unequal sides. Let G be near-complete with |A| < |B|. Then chi''(G) = D + 1, except possibly when |B| = |A| + 1 and D = |A|. In that case, if every vertex of A has degree D, let m_b be the number of non-neighbours of b in A. Then chi''(G) = D + 1 if and only if there is a directed graph on B, without loops or repeated arcs, in which every b has out-degree m_b and in-degree m_b. Both outcomes occur for arbitrarily large N.

In (4), (5), (6) let |A| = |B| = n, let G be near-complete, def(v) = D - deg(v), and d = nD - e(G), so d is the sum of def over A and also over B.

(4) Equal sides, D different from n - 1.
(4a) If D <= n - 2 and d >= n - D - 1, then chi''(G) = D + 1.
(4b) If D <= n - 2, d <= n - D - 2 and chi''(G) = D + 1, then J contains vertex-disjoint complete bipartite graphs K_{s_i,s_i}, s_i >= 2, with sum of (s_i - 1) at least n - D - 1 - d. Hence if D <= n - 2 and J has no 4-cycle, then chi''(G) = D + 1 if and only if d >= n - D - 1. For every fixed h >= 2 and all large n there is such a G with D = n - h, d = h - 2 and chi''(G) = D + 2.
(4c) If D = n, then chi''(G) = n + 1 if and only if e(J) + nu(J) >= n, where nu is the matching number.
(4d) For every D, d >= n implies chi''(G) = D + 1.

(5) The exceptional case D = n - 1.
(5a) If def(v) <= d/2 for every vertex v, then chi''(G) = D + 1.
(5b) The constant 1/2 is best possible: for every even d >= 6 and all n large in terms of d there is a near-complete G with D = n - 1 and shortfall d in which one vertex has def(v) = d/2 + 3, all others have def(v) <= d/2, and chi''(G) = D + 2.
(5c) Deciding whether chi''(G) = D + 1 is NP-complete for near-complete G with equal sides n and D = n - 1. It stays NP-complete when J has no cycle of length less than 10 and all but two vertices have degree at most 3 in J.

(6) Complexity dichotomy and regular graphs.
(6a) Fix an integer h >= 0 and consider near-complete G with equal sides n >= n_0 and D = n - h. If h is not 1, the type is computable in polynomial time. If h = 1, deciding it is NP-complete.
(6b) If J is k-regular, 0 <= k <= n/100, then chi''(G) = n - k + 1 if and only if V(J) can be partitioned into at most n - k + 1 sets each inducing some K_{s,s}, s >= 1, in J. For each fixed real t with 0 < t < 1, deciding the type for k-regular J with k <= n^t is NP-complete.

(7) Vertex-distinguishing edge colouring, all side sizes. Let G be near-complete, with no condition on |A|/|B|. Let n_j be the number of vertices of degree j and k(G) the least integer k with binomial(k, j) >= n_j for all j. Then the least number of colours in a proper edge colouring of G in which any two vertices see different colour sets is exactly k(G). If 2 <= |A| < 0.995|B|, this number is D when exactly one vertex has degree D, and D + 1 otherwise.
