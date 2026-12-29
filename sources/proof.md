# Colouring near-complete bipartite graphs

## Setting and tools

We prove (1)–(7) with \(\epsilon=10^{-5}\). Write \(G=(A,B;E)\), \(N=\max(|A|,|B|)\), \(D=\Delta(G)\), \(J=K_{|A|,|B|}-G\), and \(\delta_v=D-\deg_G v\). Near-completeness means \(\deg_J v\) is at most \(\epsilon\) times the opposite side size. We use it throughout except in (1) and the regular partition criterion of (6b), where the stated degree hypotheses suffice.

The external decomposition result we use is [Barber, Kühn, Lo, Osthus and Taylor, Theorem 1.2(i)](https://arxiv.org/pdf/1603.01043#page=2). For each \(\gamma>0\), a tripartite graph with parts of the same size \(m\ge m_T(\gamma)\) has an edge partition into triangles if every vertex has equally many neighbours in the other two parts and at least \((24/25+\gamma)m\) in each. These are precisely their divisibility and partite degree conditions. Fix
\[
 n_0=\max\{10^{12},2m_T(0.008)\}.
\]
We assume \(N\ge n_0\). This is an existence threshold. We need no effective estimate on \(m_T\).

For a palette \([q]=\{1,\ldots,q\}\) write \(A_c=\{a\in A:c\in P(a)\}\) and similarly for \(B_c\). Realisation means a proper edge colouring whose incident colour set at each vertex is exactly \([q]\setminus P(v)\). In a total colouring vertices are also properly coloured and each edge differs from both endpoints. We call \(\chi''(G)=D+1\) Type 1 and \(\chi''(G)=D+2\) Type 2.

Here are the elementary tools we use, with the forms needed below.

* In a bipartite graph from \(X\) to \(Y\) with integral capacities \(c_y\ge0\), the minimum number of unassigned vertices of \(X\) when assigning to neighbours is
\(\max_{S\subseteq X}(|S|-\sum_{y\in N(S)}c_y)\).
Indeed replace each \(y\) by \(c_y\) copies. The displayed maximum is necessary and adding that many universal right vertices suffices by Hall's theorem. A given assignment can grow to maximum size without decreasing any right load. In the copied graph, augment from an unmatched left vertex to an unused copy, reversing the matching along the path. Such a path exists whenever a larger matching exists, by considering alternating components of the symmetric difference. In particular, equal sides of size \(s\) and minimum degree \(>s/2\) give a perfect matching. Nonempty sets of size at most \(s/2\) expand and larger ones see the whole opposite side.
* A bipartite graph of maximum degree \(D\) has a proper \(D\)-edge colouring. Equalise the sides by adding isolated vertices, then pair the degree deficits across sides to obtain a \(D\)-regular multigraph. In any positive regular degree, edge counting gives Hall's condition. Remove perfect matchings successively and restrict back. Consequently \(D+1\le\chi''(G)\le D+2\), by looking at a maximum-degree vertex with its incident edges for the lower bound and using two fresh vertex colours for the upper bound.
* For binary matrices with allowed cells \(\Omega\), row capacities \(r_i\) and column targets \(t_j\), all nonnegative integers, feasibility is equivalent to
\[
 t(W)\le\sum_i\min(r_i,|\Omega_i\cap W|) \qquad\text{for every column set }W. \tag{F}
\]
Here sums over sets are denoted by parentheses and \(\Omega_i\) is row \(i\)'s allowed set. Use integral max-flow min-cut, with arcs from the source to rows of capacity \(r_i\), unit arcs for allowed cells and arcs of capacity \(t_j\) from columns to the sink. For a cut with rows \(X\) and columns outside \(W\) on the source side, the condition for full flow is \(t(W)\le r(\bar X)+|\Omega\cap(X\times W)|\). Minimising over \(X\) gives (F). When both totals equal \(S\), all row sums are exact, and the cuts read
\[
 r(X)+t(W)-S\le|\Omega\cap(X\times W)|.
\]
In particular if \(r_i\le M\) with \(M\) integral, \(t_j\le T\), at most one cell per row and at most \(Y\) per column are forbidden, then \(S\ge M(2T+Y)\) suffices. Indeed for \(x=|X|,y=|W|\) the right side is at least \(y(x-Y)\) and at least \(x(y-1)\). The former covers \(t(W)\) when \(x\ge T+Y\), the latter covers \(r(X)\) when \(y\ge M+1\). Otherwise \(r(X)+t(W)\le M(T+Y)+TM\le S\).
* On \(k\) colours, row sizes at most \(k\) with sum \(S\) can realise any prescribed column sums totalling \(S\) that differ by at most one. Order colours with larger targets first, cycle through this order and deal the next prescribed number to each row. There is no repeat within a row and the first \(S\bmod k\) columns get the extra occurrences.

## 1. Prescribed absences

Under (1) name the sides so that \(|B|=N\). Recall that \(\deg v\ge0.99N\), \(D\le q\le1.01N\), \(|P(v)|=q-\deg v\), and \(g_c=|A|-|A_c|=|B|-|B_c|\). There are at most \(N/1000\) designated exceptions, each with \(g_c=0\) or \(g_c\ge N/20\), and every other colour has both absence counts at most \(N/70\). Use parts \(A,B,C=[q]\), with \(G\) between \(A,B\) and \(vc\) present exactly when \(c\notin P(v)\). Each original vertex has \(\deg_G v\) neighbours in each other part, and each colour has \(g_c\) in both. A triangle decomposition gives the desired colouring by assigning the third vertex to each original edge. Each present vertex-colour edge is used exactly once, which gives both properness and the precise absent sets.

To remove a vertex \(x\), find a perfect matching between its two current neighbourhoods, save the triangles formed with \(x\), and delete \(x\) and those matching edges. An empty matching is allowed. Every neighbour loses one incident edge to each other part. Thus equality of the two counts persists.

First remove all designated exceptional colours. Earlier colour removals leave the next colour's neighbourhoods unchanged. For positive \(g_c\ge N/20\), each vertex of either neighbourhood misses at most \(0.01N+0.001N<g_c/2\) vertices of the other, from original nonedges and earlier matchings respectively. Hall gives the required matching.

Now \(|A|\ge0.99N\) and the number \(q_1\) of surviving colours is at least \(0.989N\). Reduce the parts in any order to \(m=\min(|A|,q_1)\). At most \(0.011N\) original vertices per side are removed, and at most \(0.02N\) further colours, since if any further colours go then \(m=|A|\ge0.99N\). Throughout this process a missing edge between surviving vertices is original or was deleted in a matching for a vertex of the third part. Thus the numbers missed per other part are bounded as follows.

| Vertex and opposite part | Bound |
|---|---|
| Original vertex toward the other original side | \((0.01+0.001+0.02)N\) |
| Original vertex toward colours | \((1.01-0.99+0.011)N\) |
| Remaining colour toward either side | \((1/70+0.011)N\) |

Each bound is at most \(0.031N\). Each current part has size at least \(0.989N\), so both neighbourhoods in any removal have common size at least \(0.958N\). Again the missing count is less than half that size. This justifies all removals inductively. At the end \(m\ge m_T(0.008)\) and the relative minimum degree into each other part is at least
\[
 1-0.031/0.989>0.968=24/25+0.008.
\]
Apply the cited theorem and restore the saved triangles. This proves (1).

## 2. Absence systems on equal sides

In any total colouring with \(q=D+1\), take \(f\) to be the vertex colouring and \(P(v)\) the colours absent on incident edges. Then \(f(v)\in P(v)\), \(|P(v)|=1+\delta_v\), and every colour is seen equally often on the two sides because its edges form a matching. Conversely any such system with proper \(f\) gives a total colouring once its absent sets are realised. Call \(f(v)\) the own colour and each further absence a unit. The vertices with a given own colour form its class.

Let \(|A|=|B|=n\), \(h=n-D\), and \(d=nD-e(G)\). Then \(\deg_J v=h+\delta_v\le\epsilon n\), and the units total \(d\) per side. Balance means \(z_c=|A_c|=|B_c|\), where \(A_c,B_c\) count all absences of \(c\).

**Small columns.** If a system exists, minimise \(\sum_c z_c^2\) over all systems. Write \(\beta=4\sqrt{\epsilon}<1/70\). Suppose \(z_c=z\ge\beta n\). Since \(\sum z_c=n+d\le n+\epsilon n^2\), fewer than \(0.001n\) columns have size at least \(z-1\) and fewer than \(0.0016n\) have size at least \(\beta n/2\), by division using \(n\ge10^{12}\).

If each side has a unit of colour \(c\), replace one on each by a common colour of size \(y\le z-2\) outside both vertices' sets. There are \(q\ge(1-\epsilon)n\) choices before excluding the large columns and at most \(2+2\epsilon n\) already held colours. Balance is unchanged and the change in the sum of squares is \(2(y-z+1)<0\). Thus on one side, say \(A\), all \(z\) absences are own colours. No \(b\) can have own colour \(c\), since it would have \(z>\epsilon n\) neighbours in \(J\). All \(B_c\) hold units of this colour.

For any colour \(i\) of size \(y<\beta n/2\) owning no vertex in \(B\), choose \(a\in A_c,b\in B_c\) both lacking \(i\) in their sets, possible since \(y<z\). Move \(c\) to \(i\) in both sets and change \(f(a)\) to \(i\). The enlarged class lies in \(A\), so this again saves \(2(z-y-1)>0\). Consequently every such small column owns a vertex in \(B\).

Let \(L<0.0016n\) count the other columns. At least \(q-(n-z+1)\ge(\beta-\epsilon)n\) colours own no vertex in \(A\). Among small columns at most \(n-(q-L)\le\epsilon n+L\) own two or more in \(B\). Hence more than \(\epsilon n+3\) small columns own only a single \(B\)-vertex and no \(A\)-vertex, since \((\beta-2\epsilon)n-2L>\epsilon n+3\).
Pick one, \(i\), owning \(b_i\), of size \(x\ge1\), and choose \(a_i\in A_i\), a unit holder. Pick another, \(j\), of size \(y\), outside \(P(a_i)\). Change \(f(b_i)\) to \(j\). If \(j\in P(b_i)\), this needs no set change and frees \(i\) for the preceding saving move. Otherwise replace \(i\) by \(j\) at both \(a_i,b_i\). This costs \(2(y-x+1)\), then the saving move into \(i\), now of size \(x-1\), costs \(2(x-z)\). It is still available because column \(c\) has not changed. The net change is negative. This contradiction proves \(z_c<\beta n\) for every colour.

Part (1) now applies without exceptions since \(\deg_G v\ge(1-\epsilon)n\) and \(q\le n+1\). This proves (2) for equal sides, including Type 2 in the absence of any system by necessity and the general upper bound.

**Partitions and supplies.** In a partition into at most \(q\) nonempty independent classes, let \(s,t\) count the two sides in a class. Its \(A\)-excess is \((s-t)_+\), its \(B\)-excess \((t-s)_+\). A \(B\)-supply gives each class as many distinct vertices of \(B\) outside that class as its \(A\)-excess, each \(b\) serving at most \(\delta_b\) classes. Define the \(A\)-supply by exchange of sides. Call a partition with both supplies a class system.

An absence system gives a class system. In fact if the class has \(x,y\) further unit holders on \(A,B\), then \(s+x=t+y\), so for \(s>t\) we may choose \(s-t\) of the \(y\) holders, and conversely for \(t>s\). Conversely number classes by distinct colours, start with own colours and give each supplier the colour of each class served. The exclusion and distinctness rules prevent repeats. Colour totals now agree across sides. Each side has supplied the common total excess \(e\), since \(\sum(s-t)=0\). Pair the remaining \(d-e\) units on either side arbitrarily across the sides. For each pair add a common colour outside the two current sets, possible since \(2+2\epsilon n<q\). This proves the equivalence with Type 1 in the present range.

Write \(q_A,q_B\) for the counts of pure (one-side) classes and \(g=\sum_{\rm mixed}(\min(s,t)-1)\) over classes meeting both sides. Then
\[
 \#\text{classes}=n-e-g+q_A+q_B,\qquad n-\nu(J)\le e\le d. \tag{C}
\]
Indeed \(\sum\min(s,t)=n-e\), and in every mixed class the induced \(K_{s,t}\) in \(J\) supplies a matching of size \(\min(s,t)\). The upper bound follows from supply capacity. Also, with \(u=n-\nu(J)\),
\[
 hu\le d. \tag{H}
\]
Take a Hall witness \(S\subseteq A\) with \(|S|-|N_J(S)|=u\). Its incident edge count lies between \(h|S|\) and \(h|N_J(S)|+d\).

**Large shortfall and full degree.** For (4d), if \(d\ge n\), take \(m=\lceil\epsilon n\rceil\). List any first \(n\) units of \(B\) in vertex order, keeping each vertex's units consecutive, and cycle through \(m\) labels. Each vertex receives distinct labels. Partition \(A\) into \(m\) pure classes whose sizes are the label counts, supplied by the corresponding holders. Repeat with sides reversed and fresh labels. There are \(2m\le q\) classes.

For (4c), \(h=0\) gives \(d=e(J)\), so necessity follows from (C). For sufficiency suppose \(n-d\le\nu(J)\) and \(d<n\), and take \(n-d\) matching edges as classes. If \(d=0\) this suffices. Otherwise write \(m_A,m_B\) for the side maxima of \(\delta_v=\deg_J v\). Their sum is at most \(d+1\) by counting the incident edges of the two maximisers with at most one overlap. Use all \(d\) units of \(B\) cyclically on \(m_B\) labels as above to partition the remaining \(d\) vertices of \(A\), and all \(A\)-units on \(m_A\) labels for \(B\). The count is at most \(n-d+d+1=n+1\). This also recovers the classical full-degree criterion within the present range.

## 3. Shortfall for \(h\ge2\)

For (4a) assume \(h-1\le d<n\), since (4d) covers larger \(d\). Fix a maximum matching \(M\) of \(J\), and vertices \(a_*,b_*\) maximising \(\delta\) on their respective sides.

Orient unmatched edges from \(A\) to \(B\) and matching edges backwards. Let \(A_1,B_1\) be reachable from unmatched \(A\)-vertices, and \(A_2,B_2\) reachable from unmatched \(B\)-vertices in the reverse orientation. These regions are disjoint, since otherwise there would be an augmenting path. We have \(N_J(A_1)=B_1\) since all nonmatching edges out of \(A_1\) lead there and any matched vertex there was reached through its partner. Each \(B_1\)-vertex is matched back into \(A_1\), so \(|A_1|=|B_1|+u\). Likewise \(N_J(B_2)=A_2\) and \(|B_2|=|A_2|+u\). All remaining vertices are matched among themselves.

Assign \(A_1\) to neighbours in \(B_1\) with capacity two except one at \(b_*\) if present. Start with \(M\) there and augment to maximum size, so each receiver has one or two assignees. Denote the number left over by \(\alpha\). Thus \(u-\alpha\) receivers have two assignees. Similarly assign \(B_2\) into \(A_2\), limiting \(a_*\) to one, with \(\lambda\) left over. Put \(\tau=u-h+1\).

We need two facts if \(\alpha>0\). Take a capacity witness \(S\subseteq A_1\), \(x=|N_J(S)|\ge h\), \(i=[b_*\in N_J(S)]\), so \(|S|=2x-i+\alpha\). Then
\[
 u\ge |S|-x=x-i+\alpha,\qquad \alpha\le\tau.
\]
If \(\alpha=\tau\), then \(x=h,i=1\) and \(S\) is completely joined to its neighbourhood by minimum degree. All \(\alpha\) leftovers must be in \(S\), and the neighbourhood is filled to capacity from \(S\), since that capacity is \(|S|-\alpha\). Secondly,
\[
 \sum_{b\ne b_*}\delta_b\ge\alpha+1. \tag{S}
\]
For \(i=1\), count at least \((h-1)|S|\) edges into \(N_J(S)\setminus\{b_*\}\). Subtracting \(h(x-1)\) leaves \((h-2)x+1+(h-1)\alpha\ge\alpha+1\). For \(i=0\), counting all edges from \(S\) gives at least \(h(|S|-x)=h(x+\alpha)\) in deficits there. Both facts also hold for \(\lambda>0\) with sides exchanged.

Make a class of each receiver and its assignees. Call a three-vertex star a cherry. Group each side's leftovers into pure pairs and at most one singleton. Use the matching outside the regions as single-edge classes. There are
\[
 n-u+\lceil\alpha/2\rceil+\lceil\lambda/2\rceil
\]
classes, and total excess \(u\) on each side. To meet \(n-h+1\) the two ceilings must sum to at most \(\tau\).

If either leftover count is positive, this holds when just one is positive by its bound. With both positive the only possible failure is odd \(\tau=\alpha=\lambda\), by bounding both ceilings by \(\lceil\tau/2\rceil\). In that case take the tight \(S\) above. Some receiver other than \(b_*\) in its neighbourhood has two assignees in \(S\), and \(b_*\) has one in \(S\). Form a \(K_{2,2}\) class from the two receivers and the first two assignees. Add the third assignee to the odd leftovers on \(A\), now all paired. This saves one class without changing total excess, as one cherry became balanced and one vertex became pure.

If both counts vanish and \(u<h-1\), we need \(h-1-u\) further savings. Initially the only classes other than edges are \(u\) cherries of each orientation, using \(3u\) vertices per side. Use only edge classes avoiding \(a_*,b_*\). At a step take three such available edges
\[
 E=a_E b_E,\quad F=a_F b_F,\quad L=a_L b_L
\]
with \(F,L\ne E\), \(a_E b_F,a_L b_E\in J\). If \(F\ne L\), add \(a_E\) to \(F\) and \(b_E\) to \(L\), eliminating \(E\). If \(F=L\), the four vertices of \(E,F\) form one \(K_{2,2}\) by the two cross edges. Both operations save one class, use at most three edges and increase each total excess by at most one.

Before each step at most \(3u+2+3(h-2-u)\le3h\) vertices per side are unavailable. For an available \(a_E\) to lack a choice of \(F\), all at least \(h-1\) nonpartner neighbours must be unavailable. The latter receive at most \(3h\epsilon n\) edges, blocking at most \(6\epsilon n\) choices. The same bound applies at \(b_E\). As \(n-3h>12\epsilon n\), an edge with both choices exists. This proves the count in all cases.

**Checking the two supplies.** Total excess per side is at most \(\max(u,h-1)\le d\) by (H). Positive \(A\)-excess columns are pure singles or cherries of demand one and pure pairs of demand two. No cherry of this orientation has centre \(b_*\), by its capacity and the exclusions during regrouping. In (F) the \(B\)-rows have capacities \(\delta_b\) and forbid their own class only. Thus \(b_*\) has no forbidden cell among these columns. Take \(y\ge1\) columns including \(z\) pure pairs, demanding \(y+z\). If the maximum capacity is below \(y\), all capacities contribute fully. Otherwise \(b_*\) contributes \(y\). For \(z>0\) we had \(\alpha>0\) and \(z\le(\alpha+1)/2\), including the odd repair. Another capacity at least \(y\) contributes at least \(y-1\ge z\) if \(z<y\), and \(y\) if \(z=y\) because pure \(A\)-classes forbid nothing in \(B\). If all other capacities are smaller, they contribute fully and (S) suffices. This verifies (F). For the \(A\)-supply interchange the sides and use \(\lambda,a_*\). The odd repair creates no new \(B\)-excess column. This completes (4a).

For (4b), Type 1 implies by (C) that
\(g\ge h-1-e+q_A+q_B\ge h-1-d\).
Take a balanced subgraph on \(\min(s,t)\) vertices per side from each mixed class with this minimum at least two. These are disjoint and give exactly \(g\) in the required sum. When \(d\le h-2\) at least one contains a square, proving the square-free criterion with (4a).

For fixed \(h\ge2\), take \(n\ge\max(n_0,10^5(h+1),2^{h+3})\), with sides copies of \(\mathbb Z/n\). Use all shifts \(s_i=2^i-1\), \(0\le i<h\), in \(J\), joining \(x\) to \(x+s_i\). Add \(h-2\) edges of shift \(s_h\) with distinct starting points. Degrees are \(h\) or \(h+1\) with exactly \(h-2\) increases per side. Distinct ordered pairs of different shifts have distinct differences modulo \(n\). For positive differences the smaller exponent is the 2-adic valuation, then the larger exponent is determined, and signed differences have magnitude \(<n/2\). Two common neighbours of distinct left vertices would give the same difference twice. Thus \(J\) is square-free, \(d=h-2\), and the criterion gives Type 2.

## 4. The threshold when \(h=1\)

Here \(u\le d\) by (H). For (5a) take a maximum matching as classes. If \(u=0\) we are done. Otherwise put \(r=\lfloor u/2\rfloor\). On each side pair \(2r\) unmatched vertices into pure classes. If \(u\) is odd, add the remaining unmatched \(a\) to a matching edge through any \(J\)-neighbour \(b'\), which exists by minimum degree and must be matched. Do likewise for the unmatched \(b\) on the other side. The two receiving edges are distinct, as a common edge would give a length-three augmenting path from \(a\) to \(b\). The count is \(n-u+2r\le n\), with excess \(u\) on each side.

For \(B\)-supply a set of \(y\ge1\) columns containing \(i\in\{0,1\}\) enlarged classes needs \(2y-i\). The only possible forbidden cell is at \(b'\) in the enlarged class. If every capacity is less than \(y\), (F) has right side \(d\ge u\). If two capacities reach \(y\), together they give at least \(2y-i\). With exactly one such capacity, it gives at least \(y-i\) and the rest give at least \(\lceil d/2\rceil\ge\lceil u/2\rceil\ge y\) by the hypothesis. The other supply has the identical bounds. This proves (5a).

For (5b) write \(d=2r,\ r\ge3\). In \(J\) take disjoint stars centred at \(b_1,b_2\) with \(r+4,r-2\) leaves, and two centred in \(A\) with \(r+1\) leaves each. Add \(n-d-4\) isolated edges. Each side has \(n\) vertices, minimum degree is one and the only possibly positive deficits are \(r+3,r-3\) on \(B\) and \(r,r\) on \(A\). These give the required maxima and sums, with near-completeness once \(n\ge10^5(r+4)\). This includes \(r=3\), when the second star has one leaf.

There is no square and \(\nu(J)=n-d\), one edge per component. Thus any class system would have \(g=0,e=d\) by (C) and exhaust both supplies. Vertex \(b_1\) would have to serve \(r+3\) different classes. Besides pure \(A\)-classes, at most the class of \(b_2\) can have positive \(A\)-excess and exclude \(b_1\), by the star components. Hence \(q_A\ge r+2\). Either \(A\)-centre must serve \(r\) classes with at most one mixed possibility, giving \(q_B\ge r-1\). Now (C) requires at least \(n+1\) classes, impossible. Taking \(r\) arbitrarily large gives ratios \(1/2+3/d\) approaching \(1/2\), proving sharpness.

## 5. Unequal sides and completion of (2) and (3)

Name the sides so that \(|A|=n<N=|B|\). If some side contains no maximum-degree vertex, properly edge-colour with \(D\) colours, give each vertex of that side a missing one, and give the other side colour \(D+1\). Thus suppose both sides attain \(D\). Write
\[
 w=N-n,\quad h=n-D,\quad d_A=\sum_{a\in A}\delta_a,\quad d_B=\sum_{b\in B}\delta_b.
\]
Then \((1-\epsilon)N\le D\le n\), \(w\le\epsilon N,\ h\le\epsilon n\), \(\deg_J a=w+h+\delta_a,\ \deg_J b=h+\delta_b\), and \(d_B=d_A+wD\). Put \(q=D+1\). For own classes of sizes \(s_c,t_c\) and counts \(x_c,y_c\) of units on \(A,B\) respectively, balance requires
\[
 y_c=s_c+x_c+w-t_c. \tag{U}
\]

**Completion rule.** Suppose we have independent classes labelled from \([q]\), allowing empty ones, with \(s_c\le2000,t_c\le2\). We may prescribe at most \(d_A\) distinct colours owning no \(A\)-vertex, each to occur as a unit at least once on \(A\). Put these on the first positions of a list of the \(A\)-units, in vertex order. For each remaining unit choose a least-used colour, counting only this second step, excluding the vertex's own and all its earlier colours. At least \(D-\epsilon N\ge0.9999N\) colours are available. Whenever a load reaches \(l\), at least \(0.9999N(l-1)\) earlier units were used in this step. Hence \(x_c\le2+d_A/(0.9999N)\le3+1.01d_A/n\).

If (U) gives nonnegative targets they sum to \(n+d_A+wq-N=d_B\). Use the exact matrix bound after (F) on \(B\) with demands \(\delta_b\), forbidding each own colour. Take \(M=\lfloor\epsilon n\rfloor,\ Y=2,\ T=2003+1.01d_A/n+w\). Indeed
\[
 M(2T+Y)\le\epsilon n(4008+2w)+2.02\epsilon d_A\le wD+d_A
\]
since \(w\ge1,\ D\ge0.9999n\). This assigns precisely the required units, with no repetition at any vertex. Now \(|B_c|=|A_c|+w\le2003+1.01\epsilon N+w<N/70\). Degrees are at least \((1-\epsilon)n\ge0.99N\) and \(q\le1.01N\). Thus (1) realises the system.

**When \(w\ge2\)** partition \(A\) into \(p=\lceil n/40\rceil\) classes of size at most 40 and \(B\) into \(q-p\) classes of size one or two. This works since \(q-p\le N\le 1.9n\le2(q-p)\). No prescriptions are needed as \(w\ge t_c\).

**When \(w=1,\ h\ge1\)** start with \(2h\) disjoint cherries centred in \(A\) in \(J\). Indeed after \(j<2h\) choices, if no further one exists, the remaining \(n-j\) vertices have at least \(h\) neighbours each among the \(2j\) used \(B\)-vertices, since their degrees are at least \(h+1\). This implies \(h(n-j)\le2j\epsilon n<4h\epsilon n\), impossible.

Augment this assignment of \(B\) to \(A\) with capacities two to maximum size. Write \(\sigma_i\) for the number receiving \(i\), and \(\lambda\) for the unassigned count in \(B\). Then \(\sigma_2\ge2h\), and counting gives \(\sigma_0=\sigma_2+\lambda-1\). For a capacity witness \(S\subseteq B\),
\[
 \lambda=|S|-2|N_J(S)|,\qquad h|S|\le(h+1)|N_J(S)|+d_A,
\]
so \(\lambda\le d_A\). Use each nonempty receiver with its assignees as one class. Pair the unassigned \(B\)-vertices with at most one singleton. Among the empty receivers in \(A\) form \(\lceil\lambda/2\rceil+h-1\) pairs, leaving the rest single. There are enough since \(2\lceil\lambda/2\rceil+2h-2\le\lambda+2h-1\le\sigma_0\). The class count is \(n+\lceil\lambda/2\rceil-(\lceil\lambda/2\rceil+h-1)=q\). Prescribe the colours of the \(\lfloor\lambda/2\rfloor\) pure \(B\)-pairs. These are the only classes for which \(t_c>s_c+1\), and the prescriptions ensure nonnegativity in (U).

**When \(w=1,\ h=0\)** and \(d_A\ge n/1000\), use \(p=\lceil n/2000\rceil\le d_A\) pure \(A\)-classes of size at most 2000, and \(p\) pairs and \(N-2p\) singles in \(B\). The count is \(N=q\). Prescribe the pair colours and apply the rule.

In the remaining case \(d_A<n/1000\), start from any absence system, if one exists. Then \(\sum_c |A_c|=n+d_A\), \(|B_c|=|A_c|+1\). Fewer than 71 columns have \(|A_c|>N/70-1\), by division. At most one has \(0<g_c<N/20\), since two would use more than \(2(n-N/20)>n+d_A\) absences on \(A\). If there is none, (1) applies with the large columns as exceptions, including any of zero support.

Otherwise denote that colour by \(c\), its support by \(g\), and let \(A^\circ=A\setminus A_c,\ B^\circ=B\setminus B_c\), both of size \(g\). More than \(\epsilon n\) vertices of \(A\) own \(c\), since at least \(n-g-d_A\) do. No vertex of \(B\) can own it. Whenever \(y\in B^\circ\) has a \(J\)-neighbour in \(A^\circ\), it has \(\delta_y=\deg_J y>0\), hence a unit \(i\ne c\). Choose \(b\in B_c\) with no \(J\)-neighbour in \(A^\circ\) and \(i\notin P(b)\). At most \(g+d_A\) vertices meet \(A^\circ\) in \(J\), since each \(a\) has \(J\)-degree \(1+\delta_a\). At most \(g+d_A+1\) hold \(i\), by subtracting column \(c\) from the \(A\)-total and adding one. Thus at least \(N-3g-2d_A-1>0\) choices remain. Exchange unit \(i\) of \(y\) with unit \(c\) of \(b\). The own colours and column sizes persist, and the number of offending vertices of \(B^\circ\) drops by one.

Now \(G[A^\circ,B^\circ]\) is complete. Reserve a perfect matching there for \(c\), delete its edges and strike \(c\) from every absent set. Precisely the vertices whose degree dropped had no \(c\) to strike, so the new set sizes are \(D-\deg_{G'}v\) on the remaining \(D\) colours. All other columns retain balance and the required support bounds by uniqueness of the small positive support, and \(\delta(G')\ge(1-\epsilon)n-1\ge0.99N\), where \(\delta(G')\) denotes minimum degree. Apply (1) and restore the matching. This proves sufficiency in every unequal case, completing (2), and proves the unconditional cases of (3).

**Directed criterion.** If \(N=n+1,\ D=n\) and every \(a\) has degree \(n\), let \(\beta(a)\) be its unique missing neighbour. Thus \(m_b=|\beta^{-1}(b)|=\delta_b\). No \(A\)-units exist. In (U), \(t_c+y_c=s_c+1\). If \(t_c\ge2\), no \(a\) could own \(c\), forcing \(t_c\le1\), a contradiction. Since there are \(N\) colours and \(N\) vertices of \(B\), each colour owns exactly one \(b\). Thus \(f(a)=f(\beta(a))\) and \(y_{f(b)}=s_{f(b)}=m_b\). Draw an arc \(b'\to b\) for each unit \(f(b)\) at \(b'\). The arcs are simple and loopless, the out-degrees count units and the in-degrees count holders, both with margins \(m_b\).

Conversely give \(B\) distinct colours, give \(a\) the colour of \(\beta(a)\), and give \(b'\) the units corresponding to its out-neighbours. Own classes are independent. Simplicity and the out-degrees give the set sizes, and the in-degrees give column sizes \(m_b,1+m_b\). Apply (2). A missing matching covering \(A\) admits a directed cycle on the \(n\) positive entries. For \(n\) a large multiple of \(10^5\), split \(A\) equally among \(10^5\) missing stars with distinct \(B\)-centres. These centres alone can support arcs, but each requires \(n/10^5>10^5-1\) out-neighbours. Both examples have maximum degree \(n\) and meet near-completeness.

## 6. Hardness for \(h=1\)

Both hardness statements have polynomial certificates, namely the total colouring with \(D+1\) colours, checked by the incidence, adjacency and range conditions. All recognition questions are on the promised inputs.

We use the textbook NP-completeness of three-dimensional matching (Garey and Johnson, *Computers and Intractability*, SP1). The input consists of three disjoint sets of size \(q_0\) and triples from their Cartesian product. A perfect matching uses each element once. We explain the bounded occurrence restriction. Empty inputs and elements of occurrence zero can be handled by fixed yes and no instances (one triple, or on binary sets the triples \(000,011,101\), respectively). For an element with \(l\ge1\) occurrences, use \(l\) copies in its part, one per original occurrence. For each consecutive pair of copies \(i,i+1\), make a fresh pair of elements in the other two parts and allow that pair in exactly two triples, with copy \(i\) or \(i+1\). All three part sizes increase by \(l-1\). In a perfect matching these pairs consume \(l-1\) distinct copies, leaving exactly one for an original triple. Conversely to leave copy \(j\), use copy \(i\) for the pair indexed \(i<j\) and copy \(i+1\) for \(i\ge j\). Doing this for all original elements gives an equivalent polynomial instance with occurrences one to three. Use \(q_0\ge1\) for its new part size and \(M\ge q_0\) for its triple count.

**From triples to stars.** Keep one vertex per element. For each triple \((x_1,x_2,x_3)\) create nine private vertices \(a_i,l_i,c_i\) for \(1\le i\le3\). Add \(a_il_i,a_ix_i,a_ic_i\) for each \(i\), and the path \(c_1c_2c_3\). Call this graph \(R_0\). Put elements of parts 1 and 3 on one side, part 2 on the other, each \(c_i,l_i\) on the side of \(x_i\) and \(a_i\) opposite it. The graph is bipartite of degrees one to three with \(3q_0+9M\) vertices and \(11M\) edges. Each triple with its elements forms a tree, and different trees meet only at elements. A simple cycle must therefore contain at least two distinct elements. Each segment between successive elements lies in one tree and has length at least five, so the girth is at least ten.

A cherry factor means a partition into three-vertex stars. In any factor the leaf \(l_i\) forces its triple to be \(l_i,a_i\) with either \(x_i\) or \(c_i\). Remove all such triples. All \(a_i\) have gone, so any remaining element would be isolated. The remaining graph consists solely of induced subgraphs of the separate three-vertex paths. Each path must therefore have zero or three vertices remaining. Exactly the paths with three remaining correspond to triples that used all three elements. These choices cover each element once. Conversely for a perfect matching use \(l_i,a_i,x_i\) and the central path in each chosen triple, and \(l_i,a_i,c_i\) otherwise. This proves equivalence.

**Forcing the factor by the class count.** Take \(R\) to be \(R_0\) plus a disjoint copy with sides interchanged. It has a cherry factor exactly when \(R_0\) does, since stars are connected. With \(m\) vertices per side, put
\[
 m=3q_0+9M,\quad r=e(R)-m=13M-3q_0\ge m/3,\quad L=2r+m/3.
\]
Let \(J\) be \(R\) plus two disjoint stars of \(L+1\) leaves each, one centre \(a_0\in A\) and one \(b_0\in B\), and \(p\) disjoint isolated edges. Choose the least \(p\ge0\) making \(n=m+L+2+p\ge\max(n_0,10^5(L+2))\). The complement \(G\) has \(D=n-1\) since the minimum \(J\)-degree is one, and is near-complete. Only the two centres can exceed degree three in \(J\), with no new cycles. Each centre has deficit \(L\), and \(R\) contributes deficit \(r\) per side, all others zero. Sizes are polynomial, with \(n_0\) an absolute constant.

Assume Type 1. All mixed classes are stars since \(J\) has no square. Denote their count in \(R\) by \(p_R\), and the counts there with positive excess on the respective sides by \(x_A,x_B\). Put \(f_R=m-p_R\). By (C) there are \(n-e\) mixed classes, at most \(p_R+2+p\) since each added component supports at most one. Thus \(e\ge L+f_R\). At most \(r\) units of \(B\)-supply come from \(R\). The rest come from \(b_0\), which can serve at most \(q_A+x_A\) classes. Its own star cannot supply it with a class to serve, since any mixed class there contains it. The opposite star has no positive \(A\)-excess. Hence \(e\le r+q_A+x_A\), and \(e\le r+q_B+x_B\) by symmetry. The class count is therefore at least
\[
 n+e-2r-x_A-x_B\ge n+m/3-\Phi,\qquad
 \Phi=x_A+x_B-f_R .
\]
Let \(z\) count vertices of \(R\) in pure classes. Summing over mixed \(K_{1,s}\) in \(R\), \(2m=z+\sum(1+s)\), so
\[
 \Phi=-z/2+\sum\left([s\ge2]-(s-1)/2\right).
\]
The summand is zero at \(s=1\), \(1/2\) at \(s=2\), and nonpositive at \(s\ge3\). It is at most \((1+s)/6\) with equality only at \(s=2\). Thus \(\Phi\le m/3\), equality requiring \(z=0\) and every mixed class in \(R\) a cherry. The allowed count at most \(n\) forces this equality.

Conversely a factor has \(m/3\) cherries centred on each side, by counting the two side sizes. Use them all as classes, as well as each added isolated edge and each centre with one leaf. On each side make the \(L\) remaining leaves into \(r\) pure pairs and \(m/3\) singles. The class count is
\(2m/3+2+p+2(r+m/3)=n\).
Let \(b_0\) serve each \(A\)-excess class once, namely \(m/3\) cherries centred in \(B\), the \(r\) pure pairs and \(m/3\) singles in \(A\). This requires \(r+2m/3\le L\) units. Give one further unit to each pair using the \(r\) units in \(B\cap V(R)\), one per pair. All suppliers lie outside the served classes, and the two serving a pair are distinct. Interchange sides for the other supply. This class system proves Type 1 and completes (5c).

## 7. Algorithms and regular complements

**Fixed \(h\).** The results for \(h=0,1\) follow from (4c) by polynomial matching and (5c). For \(h\ge2\) only \(d\le h-2\) remains by (4a). In a class system, \(q_A,q_B\le e\le d\) and (C) forces \(g\ge h-1-e\ge1\). If the class count is below \(n-h+1\), split one edge off a mixed class with both sizes at least two. Its remainder keeps the same excess and all previous suppliers remain outside it. The edge needs no supply. Repeat to reach exactly \(n-h+1\), since the bound on \(g\) holds at every step. Then
\[
 g=h-1-e+q_A+q_B\le h-1+e\le 2h-3.
\]
Pure classes contain at most \(2e\) vertices. Mixed classes of smaller side one other than single edges number at most \(2e\) by excess and have size at most \(e+2\). The others with smaller side at least two number at most \(g\), each of size at most \(2(g+1)+e\). Their combined bound outside single edges is
\[
 2e+2e(e+2)+g(2g+2+e)
 \le 2h+2h^2+2h(5h)\le20h^2.
\]
Enumerate all sets \(Z\) of at most this many vertices and all partitions there into independent classes other than single \(J\)-edges. Require a perfect matching of \(J-Z\), a total count including those edges at most \(n-h+1\), and both supplies by (F), using **all** vertices on the supplying side with own-class cells forbidden. Every success extends by that matching, and the normal form ensures a success for every Type 1 graph. The set count is \(O_h(n^{20h^2})\), the partition count per set bounded in terms of \(h\), and the tests polynomial by augmenting paths. This proves (6a).

**Regular partition criterion.** Here assume only \(0\le k\le n/100\) and \(J\) is \(k\)-regular. All vertices have degree \(D=n-k\) in \(G\). In a Type 1 colouring every absence is an own colour, so each nonempty class is balanced and induces a \(K_{s,s}\) in \(J\). Conversely label any such partition of size at most \(n-k+1\) by distinct colours and prescribe only the own colour to be absent at each vertex. Each side of each class has size at most \(k\), hence below \(n/70\). With degree at least \(0.99n\), (1) gives the edge colouring. This includes \(k=0\), where no such partition exists.

For \(k\ge1\) and no \(K_{3,3}\), the partition consists of edges and squares. With \(x\) squares there are \(n-x\) classes, so \(x\ge k-1\). Split surplus squares into matching edges. Thus the criterion is exactly \(k-1\) disjoint squares whose deletion leaves a perfect matching.

**Source for the regular reduction.** Independent set with maximum degree three is NP-hard, as can also be seen directly from the preceding matching problem. Form a graph on triples, joining intersecting triples. An independent set of size \(q_0\) is exactly a perfect matching. To restrict degrees, for each vertex of degree \(d_v\) use a path of length \(2l_v-2\) with \(l_v=\max(1,d_v)\), attaching old edges to different odd positions numbered from one. The new maximum degree is three. Each path contributes at most \(l_v\) independent vertices, with equality only by taking all odd positions, since fitting \(l_v\) separated positions in \(2l_v-1\) requires every gap to be two. Paths attaining equality represent independent original vertices. Conversely select odd positions on paths for an independent set, and even positions on all others. Thus the independence number increases by exactly \(\sum(l_v-1)\), proving the claimed source hardness with polynomial size.

**Encoding intersections.** Start with a subcubic graph \(Q_0\) and target \(t_0\) between zero and its order. Add four isolates and increase the target by four, retaining the names. Replace each edge by a length-three path to get \(Q\), and set \(t'=t_0+e(Q_0),\ k=t'+1\ge5\). Each replacement increases the independence number by one. From an old independent set add the new internal vertex next to an omitted endpoint. Conversely if an internal vertex is used, deleting it leaves an old independent set, since both endpoints cannot have been selected. If neither is used, delete at most one endpoint to restore independence. Every cycle now has length at least nine.

Colour each middle edge of the new paths blue. At each nonisolated old vertex choose one incident edge blue and all others red. Thus each vertex has at most two incident edges of each colour. For each \(v\in V(Q)\) create a square \(C_v\) with two positions on each side. Assign its red incidences injectively to its left positions and its blue incidences injectively to its right positions. For each graph edge identify its assigned positions at its ends. Each position is identified at most once. The resulting bipartite graph \(H_1\) has edge-disjoint squares, two meeting in exactly one vertex precisely for adjacent indices.

There are no further squares. A simple cycle using more than one constituent square changes squares at distinct shared vertices. Reading its cyclic runs of edges in the same square gives a closed walk in \(Q\) with no repeated edge, since each shared vertex corresponds to just one edge. Such a walk contains a cycle (take a shortest nonempty closed subwalk), hence has at least nine transitions. A cycle within one square is that square itself.

**Residual matchings.** Give each vertex \(x\) of \(H_1\) a private partner \(x^*\) in the opposite part and edge \(xx^*\). In each square pair its two left positions with its two right positions arbitrarily. For each pair \(\alpha,\beta\) add a path
\(\alpha^*,p,r,\beta^*\) with private internal vertices. This graph \(H_2\) has equal sides, since partners balance the core and each path adds one vertex per side. Its maximum degree is at most five, as a core vertex lies in at most two squares and its partner receives at most two paths. A cycle outside the core must use a whole connector path, whose endpoints are nonadjacent, excluding any new square.

For an independent set \(I\) in \(Q\), delete the disjoint \(C_v\) indexed by \(I\). Match surviving core vertices to their partners. For paths belonging to unselected squares use \(pr\), and for selected ones use the two end edges. Each partner of a removed vertex is used exactly once since the removed squares are disjoint. This gives the required perfect matching even when an unselected square meets selected ones.

**Regularisation and padding.** For \(k\ge5\) choose a prime \(k\le p\le2k\) by Bertrand's postulate, found by trial division. Construct \(F_k\) with points \((x,y)\) and lines \((m,c)\), where \(0\le x,m<k\) and \(y,c\in\mathbb Z/p\), incident if \(y=mx+c\pmod p\). It has \(kp\) vertices per side and degree \(k\) by solving for \(c\) or \(y\). Distinct points with equal first coordinate share no line, and otherwise subtraction uniquely determines a possible slope and intercept modulo the prime. Thus it has no square.

List each left vertex \(x\) of \(H_2\) with multiplicity \(k-\deg x\) and do likewise on the right. The list lengths agree by equal side sizes and degree sums. Pair the lists arbitrarily. For each pair \(x,y\) take a fresh \(F_k\), delete one edge \(ab\) (left end \(a\)) and add \(xb,ay\). Degrees now equal \(k\), and fresh copies avoid multiple edges. Any cycle crossing into a copy must use both attachment edges and an internal \(b\)-to-\(a\) path. Its length inside is odd, cannot be one because the edge was removed and cannot be three by square-freeness of \(F_k\). Thus no square is created. Each altered copy still has an internal perfect matching, since in the decomposition into \(k\) matchings at most one used the deleted edge.

For fixed \(0<t<1\) fix an integer \(L\ge1/t\). Add the least nonnegative number of disjoint \(F_k\) copies making the side size \(n\ge\max(n_0,10^5k,k^L)\), and call the graph \(J\). The integer \(L\) is constant for the promised problem. The core size is linear in \(|V(Q)|\), the number of attached copies is \(O(k|V(Q)|)\), each copy has \(O(k^2)\) vertices and the padding overshoot when needed is less than \(kp\). Since \(k\) is linear in the augmented input order up to a constant factor, even writing out the complement takes polynomial time. We have \(k\le\epsilon n\) and \(k\le n^t\).

All squares are still exactly the \(C_v\), so no two share an edge, excluding \(K_{3,3}\). If the source has a sufficiently large independent set, choose \(t'=k-1\) independent vertices of \(Q\), delete their squares and combine the core matching with the internal ones in every copy. The partition criterion gives Type 1. Conversely Type 1 yields \(k-1\) disjoint squares, hence \(t'\) independent vertices in \(Q\), giving the required source size by subdivision and the four-isolate adjustment. This proves (6b).

## 8. Distinguishing all vertices

Write \(n=|A|\le |B|=N,\ w=N-n\), and now use \(k=k(G)\) for the least integer with \(\binom{k}{j}\ge n_j\) at every degree, counting both sides. A proper edge colouring gives a \(j\)-set at each degree-\(j\) vertex, proving the lower bound. If \(n=1\), near-completeness forces \(K_{1,N}\) and \(N\) different edge colours attain \(k=N\). Assume \(n\ge2\). Then all degrees are at least two by integrality. We have \(D\le k\le D+2\) since \(D\ge(1-\epsilon)N\) and
\(\binom{D+2}{j}\ge\binom{D+2}{2}>2N\) for \(2\le j\le D\).
If \(n<0.995N\) every \(A\)-degree exceeds \(n+1\) and every \(B\)-degree is at most \(n\). Thus the counts at \(D,D-1\) are at most \(n<D\). With \(D\) colours the counts at \(2\le j\le D-2\) fit by \(\binom D2>2N\), and at \(D-1\) by \(D>n\). With \(D+1\) colours the count at \(D\) fits as well. This proves the stated formula for \(k\) in this range.

Write \(p_v=k-\deg_G v\). We seek pairwise distinct absent sets of these sizes, since taking complements preserves distinctness. At most one row has size zero and at most \(k\) rows have size one.

### A swap lemma

A pool of rows consists of sets of colours, some rows designated protected, each protected row having size at least two. There may also be fixed external rows. Count equal-set pairs between protected rows or between a protected and an external row. Let \(S\) be the total pool size counting occurrences, \(M\) an upper bound on row size in the pool, \(T\ge1\) a bound on occurrences of each colour there, and \(T_E\) the corresponding external bound. If
\[
 S>4MT+8(T+T_E)T, \tag{W}
\]
any protected row \(v\) in a counted pair can be changed by an exchange with another pool row that strictly reduces the count and preserves all sizes and pool column totals.

Indeed let \(Q=P(v)\), \(s=|Q|\). For each other row \(u\) put \(i_u=|Q\cap P(u)|,\ p_u=|P(u)|\). Since \(\sum i_u\le s(T-1)\), rows with \(i_u>s/2\) have total size at most \(2M(T-1)\), and rows with \(i_u>p_u/2\) have total size at most \(2s(T-1)\). Excluding these and \(v\) leaves total size at least \(S-4MT\). Each retained \(u\) allows at least \(sp_u/4\) choices of \(c\in Q\setminus P(u)\) and \(c'\in P(u)\setminus Q\). Exchange these two colours.

For fixed \(c\), if the new \(Q\) equals an old protected or external row, that row contains the nonempty \(Q\setminus\{c\}\), hence there are at most \(T+T_E\) possible rows. Each determines \(c'\), then at most \(T\) choices of \(u\) contain it. If \(u\) is protected and its new set equals an old protected or external row, that row contains \(c\), again at most \(T+T_E\) choices. Its other colours are nonempty and must occur in \(P(u)\), giving at most \(T\) choices for \(u\), each determining \(c'\). Thus at most \(2s(T+T_E)T\) choices are bad, less than \(s(S-4MT)/4\). In a good exchange the changed rows differ from one another since only the second contains \(c\). No counted pair is created, and the chosen conflict disappears. An exchange preserves both column totals and row sizes, so the lemma can be iterated.

### Nearly equal sizes, \(n\ge0.995N\)

Here \(k\ge0.99N\), \(w\le0.005N\) and row sizes are bounded by \(M_A=2+\epsilon N\) and \(M_B=w+2+\epsilon n\le0.0051N\) on the respective sides. Let \(x_A,x_B\) count singleton rows and \(S_A,S_B\) sum sizes of rows of size at least two, called large rows. We have
\[
 x_A+x_B\le k,\qquad S_B+x_B=S_A+x_A+kw. \tag{B}
\]
The second identity is obtained by subtracting \(kn-e(G)\) from \(kN-e(G)\).

We claim \(S_B\ge0.49N\). Otherwise fewer than \(0.245N\) rows of \(B\) are large, so \(x_B>0.755N-1\) and \(x_A<0.245N+3\). Then \(S_A>1.5N-8\) from the at least \(n-x_A-1\) large rows of \(A\), forcing \(S_B\ge S_A-x_B>0.5N-8\), impossible. Also \(S_B\ge2(N-1-x_B)\ge2x_A-6\), so \(S_B\ge x_A\) by this and the preceding bound. When \(w=0\), (B) gives \(S_A\ge x_B\).

Give the singleton rows distinct colours across both sides, in sets \(\sigma_A,\sigma_B\) respectively. Give any zero row the empty set. Write \(S_A=ka+\rho,\ 0\le\rho<k\). For large rows on \(A\) choose column targets \(\alpha_c=a\) plus one in the first \(\rho\) columns, ordering \(\sigma_B\) first, then unused colours, then \(\sigma_A\). For large rows on \(B\) use
\[
 \beta_c=\alpha_c+w+[c\in\sigma_A]-[c\in\sigma_B].
\]
The sum is \(S_B\). Negativity would require \(w=a=0\) and some member of \(\sigma_B\) outside the first \(\rho\), contradicting \(S_A\ge x_B\). Relative to \(a+w\), the range is contained in \([-1,1]\) if \(\rho\le x_B\), in \([0,1]\) if \(x_B<\rho\le k-x_A\), and in \([0,2]\) otherwise. Thus \(T_B=\max\beta_c\le S_B/k+2\).

Use cyclic dealing for the large \(A\)-rows. For the large \(B\)-rows apply (F) with all cells allowed and capacities \(p_b\). A set of \(y\ge M_B\) columns has the full \(S_B\) available, and for smaller \(y\) it has at least \(yS_B/M_B\) by \(\min(p_b,y)\ge yp_b/M_B\). This covers \(yT_B\) since
\(S_B(1/M_B-1/k)\ge0.49(1/0.0051-1/0.99)>2\).
The two totals agree, giving exact row sizes. Including singletons, \(|B_c|=|A_c|+w\).

To remove equal pairs among large rows take \(T_A=a+1\). We have \(T_B\ge1,\ T_A\le T_B+2,\ T_B\le T_A+w+1\). With all large \(B\)-rows protected and the large \(A\)-rows external, (W) holds since \(T_B\le NM_B/k+2\le0.0052N\) and
\[
 T_B(4M_B+8(T_A+T_B))
 \le 0.104N(S_B/k+2)\le0.106S_B+0.208N<S_B.
\]
Use this whenever a pair meets \(B\). A conflict entirely in \(A\) implies \(\alpha_c\ge2\) for some \(c\), so \(a\ge1,\ S_A\ge k\). In this case \(T_A\le S_A/k+1\le NM_A/k+1\le0.000011N\), whence
\[
 T_A(4M_A+8(T_A+T_B))
 \le T_A(4M_A+16T_A+8w+8)
 \le0.041N(S_A/k+1)<S_A .
\]
Thus we can use (W) on \(A\) with \(B\) external. Each step strictly reduces the global count, because pairs entirely in the other side are unchanged. It preserves the column targets on each side. Finally \(|A_c|\le T_A+1,\ |B_c|=|A_c|+w<N/70\), and every degree is at least \(0.995(1-\epsilon)N\). Apply (1) with \(q=k\). All absent sets are distinct, including across the sides.

### Intermediate sizes, \(N/20<n<0.995N\)

We extend the smaller side to size \(N\). Reserve \(m=\lceil210\ln N\rceil\) colours \(C_*\) to distinguish \(B\). Call the remaining set \(C'\), of size \(k'=k-m\). For \(N\ge10^{12}\), \(m\le0.0001N\) by monotonicity of \(\ln N/N\), so \(k'\ge0.999N\). For each reserved colour choose a \(w\)-subset \(B_c\subseteq B\) so that the sets
\(Z_b=\{c\in C_*:b\in B_c\}\) are pairwise distinct. Indeed independent uniform subsets separate a given pair per trial with probability
\[
 2w(N-w)/(N(N-1))\ge2(0.005)(0.995)>0.0099,
\]
by concavity on \(0.005\le w/N\le0.95\). The probability of no separation is at most \(e^{-0.0099m}<N^{-2}\). A union bound gives the choice. Write \(z_b=|Z_b|\), so \(\sum z_b=mw\).

Put \(\Delta=N-k\), thus \(-1\le\Delta\le\epsilon N\), and
\[
 \xi=\max(0,\lceil n\Delta/w\rceil),\qquad \Sigma=w\xi-n\Delta.
\]
Then \(\xi\le199\epsilon N+1\le0.002N\). For \(\Delta=-1\) we have \(\Sigma=n\), otherwise \(0\le\Sigma<w\). Choose \(s_b\in\{0,1\}\) summing to \(\Sigma\), including a one at the unique possible empty \(Z_b\) if \(\Delta=-1\).

Add \(w\) vertices on the left. Between them and \(B\) prescribe the **missing** edges with counts
\[
 j_b=z_b+\Delta+s_b,\qquad j_0=m+\xi+\Delta
\]
at \(b\) and at each new vertex respectively. We have \(0\le j_b\le m+\epsilon N+1\le w\) by the empty-set precaution, and \(\sum j_b=mw+N\Delta+\Sigma=wj_0\). Cyclic dealing from \(B\) into the new vertices achieves these counts. Add all other pairs as edges. In the enlarged graph \(G^+\), the old \(A\)-degrees are unchanged, each new vertex has degree \(k-m-\xi\), and \(b\) has degree \(k-\deg_J b-z_b-s_b\), with \(J\) still the original complement. All these degrees are between \(0.99N\) and \(k\), using \(\deg_J b\le\epsilon n\) and the displayed bounds.

Prescribe no reserved absence at old \(A\)-vertices, all \(C_*\) absent at every new vertex, and \(Z_b\) absent at \(b\) among the reserved colours. Each reserved column now has \(w\) absences per side. On \(C'\) we still need sizes \(p_a\) on the old left, \(\xi\) on the new left and \(\deg_J b+s_b\) on the right. Their total on each side is
\[
 S^+=nk-e(G)+w\xi=e(J)+\Sigma.
\]
Use column targets \(\tau_c\) differing by at most one with this total. Deal cyclically on the right. On the left give the \(x\) old singleton rows distinct colours with largest targets, possible since \(x\le n<k'\) and \(S^+\ge x\). Subtract one from each of those targets. The remainder is nonnegative and still differs by at most one, since larger targets were used first. Deal cyclically for the old large rows and new rows on \(C'\), their sizes at most \(M=\max(1+\epsilon N,\xi)\le0.002N<k'\).

Use these last rows as the pool protecting just the old large rows, with no external family. Its total is \(S=S^+-x\). A conflict requires maximum residual column sum \(T\ge2\), hence \(S>k'\) by balance. We have \(S^+=e(J)+\Sigma\le\epsilon N^2+N\), so \(T\le S/k'+1\le0.00003N\). Thus
\[
 4MT+8T^2\le0.0083N(S/k'+1)<S.
\]
Swaps on \(C'\) therefore distinguish all old large rows while preserving column totals and leaving reserved colours untouched.

The ordinary columns have \(\tau_c\le S^+/k'+1<N/70\), the \(m\le N/1000\) reserved ones have support \(N-w=n>N/20\), and all absence sizes equal \(k-\deg_{G^+}v\). Apply (1) with \(q=k\). On deleting the added vertices, old \(A\)-vertices keep every incident edge and hence their distinct sets. No deleted edge has a reserved colour because all new vertices lack them all. Each \(b\) therefore still sees exactly \(C_*\setminus Z_b\) among those colours. This distinguishes all of \(B\), and the two original sides are separated by degree.

### Small side, \(2\le n\le N/20\)

Choose pairwise distinct \(P(a)\subseteq[k]\) of sizes \(p_a\) on \(A\), possible by the binomial inequalities. Process \(A\) in order \(a_1,\ldots,a_n\). In row \(i\) match the neighbours of \(a_i\) bijectively to the colours outside \(P(a_i)\), forbidding colours already seen at each neighbour. The auxiliary graph has sides of size \(m_i=\deg a_i\ge(1-\epsilon)N\). In either direction at most \(i-1\) partners are forbidden, since a colour occurred at most once per earlier row. Hall always applies. This gives a proper colouring distinguishing the left vertices. Write \(S(b)\) for the set seen at \(b\). Again the sides are distinguished by degree.

Suppose first \(n^2\le N/2\). If \(b\) is in an equal-set pair choose any incident edge \(ab\) of colour \(x\). Exchange with \(ab''\) of colour \(y\) in that row, requiring \(y\notin S(b)\) and \(x\notin S(b'')\). At least \((1-\epsilon)N-2n\) choices remain, because at most \(n\) edges in the row use \(S(b)\) and at most \(n\) vertices of \(B\) see \(x\). If the new set at \(b\) equals some old set, that set contains \(S(b)\setminus\{x\}\), nonempty by minimum degree at least two. At most \(n\) vertices see a fixed colour therein, each determining \(y\) and then \(b''\). If the new set at \(b''\) equals some old set, the latter contains \(x\), at most \(n\) possibilities. Its remaining colours are nonempty and must occur at \(b''\), at most \(n\) choices per possibility. There are at most \(n+n^2\) bad choices and \(n^2+3n<(1-\epsilon)N\) since \(n\le\sqrt{N/2}\). A good exchange preserves properness and the entire row set, and the new sets differ as only \(b''\) sees \(x\). The count of equal pairs decreases strictly. Iteration finishes.

For \(n^2>N/2\) use the following bound. In a bipartite graph on two sides of size \(m\ge2t+2\) with at most \(t\) missing neighbours per vertex, a uniform perfect matching uses a fixed edge \(xy\) with probability at most \(1/(m-2t)\). Existence follows by Hall. In each matching containing \(xy\), at least \(m-1-2t\) other edges \(x'y'\) permit replacement by \(xy',x'y\). A matching missing \(xy\) has at most one such preimage with designated second edge, since the partners of \(x,y\) determine it. Comparing counts proves the bound.

Choose the matching in each row uniformly **conditional on the complete previous history**. Fix distinct \(b,b'\) in that order. At each row \(i\) incident to \(b\) count a hit if the colour assigned to \(a_i b\) has already occurred at \(b'\) in an earlier row. For every history the earlier set is fixed of size at most \(n-1\), so by the bound with \(t=n-1\) the conditional hit probability is at most
\[
 (n-1)/(m_i-2n+2)\le0.0556=:p,
\]
since \(n\le N/20\). The size condition \(m_i\ge2t+2\) holds. By conditioning at the last specified row and inducting, the probability of hits at all rows in any given set of \(l\) incident rows is at most \(p^l\). Thus the probability of at least \(\deg b/2\) hits is at most
\[
 2^n p^{\deg b/2}\le(2p^{0.49})^n< e^{-0.7n}.
\]
Here \(\deg b\ge(1-\epsilon)n\) and \(\ln 2+0.49\ln(0.0556)<-0.7\).

If \(S(b)=S(b')\), each common colour occurs in two different rows by properness. Its later occurrence gives a hit in one of the two orientations. Within each orientation different colours give distinct hit rows. Thus one orientation reaches at least half the common degree. The union bound over ordered pairs is less than \(N^2e^{-0.7n}<1\), since \(n>\sqrt{N/2}\ge3\ln N\) for \(N\ge10^{12}\) (the ratio \(\sqrt N/\ln N\) increases there). Some colouring therefore distinguishes all vertices. Together with the lower bound and the earlier calculation of \(k\), this proves (7).

## 9. Bounded checks and their scope

No step of the large-order or complexity arguments uses the following computations. They give finite comparisons that are reproducible with the standalone verifier.

For every ordered side-size pair from 1 through 4 the verifier enumerates nonzero binary rows covering every column. It groups matrices by permutations within each side, checks total orbit sizes against inclusion-exclusion over empty columns, and weights results by orbit size. Three searches run independently.

* For absence systems, enumerate independent own classes in order of first appearance. Within a run of same-side twins one may sort assignments by class index, first renaming newly introduced classes in order of introduction, since twin permutations preserve every constraint. For fixed classes with counts \(s_c,t_c\), the additional unit counts must satisfy \(x_c-y_c=|A|-|B|-s_c+t_c=:r_c\). Send \(\delta_a\) units from each \(a\) to colours and from colours to each \(b\) for demand \(\delta_b\), using unit cells excluding own colours. Supply \(-r_c\) directly at negative columns and drain \(r_c\) at positive ones. Source and sink totals agree by summation, so saturation is equivalent to feasibility. A preliminary capacity test rejects only when the columns needing net input from a side exceed its available distinct cells and units.
* For total colouring, colour the conflict graph on vertices and edges using \(D+1\) colours, branching on a most constrained item and trying all legal colours up to renaming unused ones.
* For distinguishing at \(k(G)\), colour edges successively up to renaming unused colours, rejecting repeated incident colours and identical sets at any two completed vertices. This includes isolated-edge components, whose endpoints cannot be distinguished.

The 316 orbits account for 46,312 labelled graphs. There are 45,772 with an absence system and 45,044 with a \(D+1\) total colouring. None has the latter without the former, and 728 have the former without the latter. The distinguishing bound fails on 8,203 graphs, of which 4,418 have an isolated edge and 3,785 do not. These are separate tests outside the joint order and density hypotheses.

| Graph | Absence system | \(D+1\) total | Distinguishes at \(k(G)\) |
|---|---|---|---|
| \(C_{10}\) | yes | no | yes, \(k=5\) |
| \(C_6\) | yes | yes | no, \(k=4\) |
| \(C_4\sqcup P_4\) | yes | no | no, \(k=4\) |

For \(n=5,6\), removing a Hamilton cycle from \(K_{n,n}\) gives neither an absence system nor a \(D+1\) total colouring. Removing one further edge gives both at each possible shortest cyclic distance, 3 and 5. Rotation and reflection of the cycle cover all choices at a fixed distance. The distinguishing bound is attained in all six tests.

The directed test enumerates the 66 partitions of \(1\le n\le8\) into \(n+1\) nonnegative entries up to order. It searches own classes starting on \(B\), pruning a partial class of \(t\) right vertices only if its possible left count is below \(t-1\). It independently chooses off-diagonal row subsets and checks both matrix margins. The 25 feasible cases agree and each constructed system yields an actual colouring by exact cover of edges and required vertex-colour incidences.

Of the 256 subsets of binary triples, 136 meet the occurrence restrictions. Direct perfect matching search and branching on three-vertex paths covering a remaining vertex agree in all cases, with 118 positive, and breadth-first girth checks give no cycle shorter than ten. For all 76 labelled simple source graphs on zero through four vertices, including isolates, the verifier enumerates independent sets and uses isomorphism representatives for the subdivision and square tests. It enumerates squares by common neighbours and branches on disjoint subfamilies before and after regularising at degree five. The two families coincide with the independent sets after subdivision under the square labels. Each residual core matching extends by a separately checked matching of all added vertices, disjoint from the core. There are 4,139 such tests over 19 representatives, or 16,073 with labelling multiplicities. This checks the graph operation at its least uniform degree, independently of the asymptotic padding.

Finally, for \(N=2000\) the verifier computes the incident set at every row and column of the addition table modulo 2000, with the extra colour unused or substituted at \((i,i)\) for \(0\le i<100\). The original entries \(2i\) are distinct. On removing the extra colour and its matching, neighbour counts into both opposite parts agree at every vertex, with minima 2000 and 1999 respectively. Separate tests exercise a small positive support before and after unit exchange, odd unmatched vertices, both ways of regrouping edges, equal-pair reduction with invariant column totals, restriction preserving reserved colours and the conditional matching bound over all 265 possible second permutation rows of order six after normalising the first to the identity.

