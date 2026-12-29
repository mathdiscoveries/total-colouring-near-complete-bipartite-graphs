/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition

/-! # Definitions

Total colourings and vertex-distinguishing edge colourings of finite graphs, bipartite graphs with
two named sides, absence systems, polynomial time and NP, and the two cited theorems. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

/-! ## Colourings of a graph

`H` is a simple graph on a type `V`. The edges are the elements of `H.edgeSet`, which are unordered
pairs of vertices. -/

/-- A proper edge colouring `g`: two different edges that share a vertex have different colours. -/
def IsProperEdgeColouring {V C : Type} (H : SimpleGraph V) (g : H.edgeSet → C) : Prop :=
  ∀ e e' : H.edgeSet, e ≠ e' → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → g e ≠ g e'

/-- The set of the colours seen at the vertex `v`: those of the edges at `v`. All other colours are
absent at `v`. -/
def seen {V C : Type} (H : SimpleGraph V) (g : H.edgeSet → C) (v : V) : Set C :=
  {c | ∃ e : H.edgeSet, v ∈ (e : Sym2 V) ∧ g e = c}

/-- A total colouring, given by the vertex colours `f` and the edge colours `g`: adjacent vertices
have different colours, two different edges that share a vertex have different colours, and no
vertex has the colour of an edge at it. -/
def IsTotalColouring {V C : Type} (H : SimpleGraph V) (f : V → C) (g : H.edgeSet → C) : Prop :=
  (∀ u v : V, H.Adj u v → f u ≠ f v) ∧ IsProperEdgeColouring H g ∧ ∀ v : V, f v ∉ seen H g v

/-- The total chromatic number `χ''(H)`: the least `k` such that `H` has a total colouring with the
`k` colours of `Fin k`. A finite graph has one for some `k`. -/
noncomputable def totalChromaticNumber {V : Type} (H : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (f : V → Fin k) (g : H.edgeSet → Fin k), IsTotalColouring H f g}

/-- `H` has a proper edge colouring with `k` colours in which any two different vertices see
different sets of colours. -/
def HasDistinguishingColouring {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ g : H.edgeSet → Fin k, IsProperEdgeColouring H g ∧ ∀ u v : V, u ≠ v → seen H g u ≠ seen H g v

/-- The matching number `ν(H)`: the largest number of edges in a set `M` of pairwise
vertex-disjoint edges of `H`. -/
noncomputable def matchingNumber {V : Type} (H : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (Sym2 V), (M : Set (Sym2 V)) ⊆ H.edgeSet ∧
    (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : V, ¬ (v ∈ e ∧ v ∈ e')) ∧ M.card = m}

/-- `H` has no cycle with exactly four edges. -/
def SquareFree {V : Type} (H : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : H.Walk v v), c.IsCycle → c.length ≠ 4

/-- `H` contains pairwise vertex-disjoint complete bipartite graphs `K_{s i, s i}` with `2 ≤ s i`,
`i < r`, such that the sum of the numbers `s i - 1` is at least `t`. The case `r = 0` is allowed. A
`Copy` is an injective map on the vertices that sends edges to edges. -/
def HasBicliquePacking {V : Type} (H : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (r : ℕ) (s : Fin r → ℕ)
    (φ : ∀ i, SimpleGraph.Copy (completeBipartiteGraph (Fin (s i)) (Fin (s i))) H),
    (∀ i, 2 ≤ s i) ∧ (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) ∧
      t ≤ ∑ i, (s i - 1)

/-- The vertices of `H` can be partitioned into at most `m` sets, each of which induces some
`K_{s,s}` with `1 ≤ s` in `H`. -/
def HasBicliquePartition {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (m : ℕ) :
    Prop :=
  ∃ Q : Finpartition (Finset.univ : Finset V), Q.parts.card ≤ m ∧
    ∀ U ∈ Q.parts, ∃ s : ℕ, 1 ≤ s ∧
      Nonempty (H.induce (U : Set V) ≃g completeBipartiteGraph (Fin s) (Fin s))

/-! ## Bipartite graphs -/

/-- A finite simple bipartite graph with two named nonempty sides, `A = Fin a` and `B = Fin b`.
`adj x y` says that `x` in `A` and `y` in `B` are adjacent. -/
structure BipGraph where
  /-- The size of the side `A`. -/
  a : ℕ
  /-- The size of the side `B`. -/
  b : ℕ
  /-- The side `A` is not empty. -/
  a_pos : 0 < a
  /-- The side `B` is not empty. -/
  b_pos : 0 < b
  /-- Adjacency between the two sides. -/
  adj : Fin a → Fin b → Prop

namespace BipGraph

/-- The vertices: `Sum.inl x` for `x` in `A` and `Sum.inr y` for `y` in `B`. -/
abbrev V (G : BipGraph) : Type := Fin G.a ⊕ Fin G.b

/-- `G` as a simple graph on its vertices. All edges join the two sides. -/
def graph (G : BipGraph) : SimpleGraph G.V :=
  SimpleGraph.fromRel fun u v => ∃ x y, u = Sum.inl x ∧ v = Sum.inr y ∧ G.adj x y

/-- The bipartite complement `J`: the same sides, and exactly the missing cross edges. -/
def compl (G : BipGraph) : BipGraph := ⟨G.a, G.b, G.a_pos, G.b_pos, fun x y => ¬ G.adj x y⟩

/-- `N`, the size of the larger side. -/
def N (G : BipGraph) : ℕ := max G.a G.b

/-- The degree of the vertex `v`. -/
noncomputable def deg (G : BipGraph) (v : G.V) : ℕ := (G.graph.neighborSet v).ncard

/-- The maximum degree `D`. -/
noncomputable def maxDeg (G : BipGraph) : ℕ := Finset.univ.sup G.deg

/-- The number of edges. -/
noncomputable def edgeCount (G : BipGraph) : ℕ := G.graph.edgeSet.ncard

/-- The total chromatic number `χ''(G)`. -/
noncomputable def chi (G : BipGraph) : ℕ := totalChromaticNumber G.graph

/-- Near-complete: every vertex is adjacent to at least `(1 - 10⁻⁵)` of the opposite side. -/
def NearComplete (G : BipGraph) : Prop :=
  (∀ x : Fin G.a, (1 - 1 / 100000 : ℚ) * G.b ≤ G.deg (Sum.inl x)) ∧
    ∀ y : Fin G.b, (1 - 1 / 100000 : ℚ) * G.a ≤ G.deg (Sum.inr y)

/-- The deficiency `def(v) = D - deg(v)`. -/
noncomputable def deficiency (G : BipGraph) (v : G.V) : ℕ := G.maxDeg - G.deg v

/-- The shortfall `d = nD - e(G)` of a graph with two sides of equal size `n`. It is used only when
`G.a = G.b`, and then `n` is `G.a`. -/
noncomputable def shortfall (G : BipGraph) : ℕ := G.a * G.maxDeg - G.edgeCount

/-! ## Prescribed absences and absence systems

`P v` is a set of colours that is prescribed to be absent at the vertex `v`. -/

/-- `|A_c|`, the number of vertices `v` of `A` with `c` in `P v`. -/
def absentA (G : BipGraph) {q : ℕ} (P : G.V → Finset (Fin q)) (c : Fin q) : ℕ :=
  (Finset.univ.filter fun x : Fin G.a => c ∈ P (Sum.inl x)).card

/-- `|B_c|`, the number of vertices `v` of `B` with `c` in `P v`. -/
def absentB (G : BipGraph) {q : ℕ} (P : G.V → Finset (Fin q)) (c : Fin q) : ℕ :=
  (Finset.univ.filter fun y : Fin G.b => c ∈ P (Sum.inr y)).card

/-- For every colour `c`, the numbers of vertices `v` with `c` outside `P v` are equal on the two
sides: `|A| - |A_c| = |B| - |B_c|`. -/
def Balanced (G : BipGraph) {q : ℕ} (P : G.V → Finset (Fin q)) : Prop :=
  ∀ c, G.a - G.absentA P c = G.b - G.absentB P c

/-- The hypotheses of the palette theorem, part (1), on the graph `G`, the number `q` of colours and
the sets `P v`. Here `g_c = |A| - |A_c|`. -/
structure PaletteHypotheses (G : BipGraph) (q : ℕ) (P : G.V → Finset (Fin q)) : Prop where
  /-- Every degree is at least `0.99 N`. -/
  deg_ge : ∀ v, (99 / 100 : ℚ) * G.N ≤ G.deg v
  /-- `D ≤ q`. -/
  maxDeg_le : G.maxDeg ≤ q
  /-- `q ≤ 1.01 N`. -/
  le_N : (q : ℚ) ≤ 101 / 100 * G.N
  /-- `P v` has `q - deg(v)` colours. -/
  card_eq : ∀ v, (P v).card = q - G.deg v
  /-- `|A| - |A_c| = |B| - |B_c|` for every colour `c`. -/
  balanced : G.Balanced P
  /-- There is a set `X` of at most `N / 1000` exceptional colours. Every colour `c` outside `X` has
  `|A_c|, |B_c| ≤ N / 70`, and every colour `c` in `X` has `g_c = 0` or `g_c ≥ N / 20`. -/
  exceptions : ∃ X : Finset (Fin q), (X.card : ℚ) ≤ G.N / 1000 ∧
    (∀ c, c ∉ X → (G.absentA P c : ℚ) ≤ G.N / 70 ∧ (G.absentB P c : ℚ) ≤ G.N / 70) ∧
    ∀ c ∈ X, G.a - G.absentA P c = 0 ∨ (G.N / 20 : ℚ) ≤ ((G.a - G.absentA P c : ℕ) : ℚ)

/-- `G` has a proper edge colouring with the colours of `Fin q` in which `P v` is exactly the set of
the colours absent at `v`, for every vertex `v`. -/
def RealisesAbsences (G : BipGraph) (q : ℕ) (P : G.V → Finset (Fin q)) : Prop :=
  ∃ g : G.graph.edgeSet → Fin q, IsProperEdgeColouring G.graph g ∧
    ∀ v c, c ∈ P v ↔ c ∉ seen G.graph g v

/-- `G` has an absence system: sets `P v` of `D + 1 - deg(v)` of the `D + 1` colours and a proper
vertex colouring `f` with `f v` in `P v`, such that `P` is balanced. No edge colouring is part of
this definition. -/
def HasAbsenceSystem (G : BipGraph) : Prop :=
  ∃ (P : G.V → Finset (Fin (G.maxDeg + 1))) (f : G.V → Fin (G.maxDeg + 1)),
    (∀ v, (P v).card = G.maxDeg + 1 - G.deg v) ∧ (∀ u v, G.graph.Adj u v → f u ≠ f v) ∧
      (∀ v, f v ∈ P v) ∧ G.Balanced P

/-- With `m_y` the number of non-neighbours of `y` in `A`: there is a directed graph on `B`, without
loops, in which every `y` has out-degree `m_y` and in-degree `m_y`. A `Digraph` has at most one arc
from `y` to `z`, and opposite arcs are allowed. -/
def HasMissingDigraph (G : BipGraph) : Prop :=
  ∃ R : Digraph (Fin G.b), (∀ y, ¬ R.Adj y y) ∧
    ∀ y, {z | R.Adj y z}.ncard = {x | ¬ G.adj x y}.ncard ∧
      {z | R.Adj z y}.ncard = {x | ¬ G.adj x y}.ncard

/-- `n_j`, the number of vertices of degree `j`, counting both sides together. -/
noncomputable def degreeCount (G : BipGraph) (j : ℕ) : ℕ := {v : G.V | G.deg v = j}.ncard

/-- `k(G) = k`: the number `k` is the least one with `binomial(k, j) ≥ n_j` for all `j`. -/
def IsCountingBound (G : BipGraph) (k : ℕ) : Prop :=
  IsLeast {k : ℕ | ∀ j, G.degreeCount j ≤ k.choose j} k

/-! ## The classes of input graphs

Each class is a predicate on bipartite graphs, with a parameter `n₀` for the least size of a side.
-/

/-- Near-complete graphs with equal sides of size `n ≥ n₀` and maximum degree `D = n - h`. -/
def FixedGap (n₀ h : ℕ) (G : BipGraph) : Prop :=
  G.NearComplete ∧ G.a = G.b ∧ n₀ ≤ G.a ∧ G.maxDeg + h = G.a

/-- The graphs of `FixedGap n₀ 1`, so `D = n - 1`, whose bipartite complement `J` has no cycle of
length less than 10 and has at most two vertices of degree more than 3. -/
def SparseGapOne (n₀ : ℕ) (G : BipGraph) : Prop :=
  FixedGap n₀ 1 G ∧ (∀ (v : G.compl.V) (c : G.compl.graph.Walk v v), c.IsCycle → 10 ≤ c.length) ∧
    {v | 3 < G.compl.deg v}.ncard ≤ 2

/-- The graphs of `SparseGapOne n₀` in whose bipartite complement `J` exactly two vertices have degree
more than 3. -/
def SparseGapTwo (n₀ : ℕ) (G : BipGraph) : Prop :=
  SparseGapOne n₀ G ∧ {v | 3 < G.compl.deg v}.ncard = 2

/-- Near-complete graphs with equal sides of size `n ≥ n₀` whose bipartite complement `J` is
`k`-regular for some `k ≤ n ^ t`. The degree `k` may depend on the graph. -/
def RegularComplement (n₀ : ℕ) (t : ℝ) (G : BipGraph) : Prop :=
  G.NearComplete ∧ G.a = G.b ∧ n₀ ≤ G.a ∧
    ∃ k : ℕ, (∀ v, G.compl.deg v = k) ∧ (k : ℝ) ≤ (G.a : ℝ) ^ t

open Classical in
/-- The bit string of a bipartite graph: `a` ones, a zero, `b` ones, a zero, and the `a × b` table of
the adjacency row by row. -/
noncomputable def encode (G : BipGraph) : List Bool :=
  List.replicate G.a true ++ false :: (List.replicate G.b true ++ false ::
    (List.finRange G.a).flatMap fun x => (List.finRange G.b).map fun y => decide (G.adj x y))

/-- The bit string of a graph of the class `K`. The type `{G // K G}` holds the graphs `G` with
`K G`. -/
noncomputable def encodeIn (K : BipGraph → Prop) (G : {G : BipGraph // K G}) : List Bool :=
  G.1.encode

/-- The question whether a graph `G` of the class `K` is Type 1, that is `χ''(G) = D + 1`. -/
def TypeOneIn (K : BipGraph → Prop) (G : {G : BipGraph // K G}) : Prop :=
  G.1.chi = G.1.maxDeg + 1

end BipGraph

/-! ## Polynomial time and NP

A decision problem is a predicate `P` on a type `α` of instances, with an encoding `enc` of the
instances as bit strings. Polynomial time is `Turing.TM2ComputableInPolyTime` of Mathlib: a Turing
machine with finitely many stacks computes the function on the bit strings, in a number of steps
bounded by a polynomial in the length of the input. For the problem with the encoding `encodeIn K` and
the question `TypeOneIn K`, the machines are asked about graphs of the class `K` only, and a
reduction produces graphs of `K`. -/

/-- `P` is in P: a polynomial-time machine decides it. -/
def InP {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∃ V : α → Bool, Nonempty (Turing.TM2ComputableInPolyTime enc Computability.encodeBool V) ∧
    ∀ a, P a ↔ V a = true

/-- The bit string of a pair of bit strings: every bit of the first one is preceded by a one, and a
zero ends it. -/
def pairCode (x c : List Bool) : List Bool := (x.flatMap fun b => [true, b]) ++ false :: c

/-- `P` is in NP: a polynomial-time machine checks certificates of polynomial length. -/
def InNP {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun a : α × List Bool => pairCode (enc a.1) a.2) Computability.encodeBool V) ∧
    ∀ a, P a ↔ ∃ c : List Bool, c.length ≤ p.eval (enc a).length ∧ V (a, c) = true

/-- `P` is NP-hard: every language of bit strings in NP has a polynomial-time many-one reduction to
it. -/
def NPHard {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∀ L : List Bool → Prop, InNP (fun x => x) L →
    ∃ f : List Bool → α,
      Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x) enc f) ∧
      ∀ x, L x ↔ P (f x)

/-- `P` is NP-complete. -/
def NPComplete {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  InNP enc P ∧ NPHard enc P

/-! ## The two cited theorems -/

/-- `T` is a decomposition of `H` into triangles: every member of `T` is a set of three pairwise
adjacent vertices, and every edge `uv` of `H` lies in exactly one member of `T`. -/
def IsTriangleDecomposition {V : Type} (H : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, H.IsNClique 3 t) ∧ ∀ u v, H.Adj u v → ∃! t, t ∈ T ∧ u ∈ t ∧ v ∈ t

/-- The number of neighbours of `v` in the part `j` of a graph with the three parts
`{i} × Fin m`. -/
noncomputable def partDegree {m : ℕ} (H : SimpleGraph (Fin 3 × Fin m)) (v : Fin 3 × Fin m)
    (j : Fin 3) : ℕ := {y : Fin m | H.Adj v (j, y)}.ncard

/-- For all `m ≥ m₀`, a graph with three parts of size `m` and no edge inside a part has a
decomposition into triangles if every vertex has equally many neighbours in the two other parts, and
at least `(24/25 + γ) m` in each of them. The least such `m₀` is the number `m_T(γ)`. -/
def TriangleThreshold (γ : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → ∀ H : SimpleGraph (Fin 3 × Fin m),
    (∀ u v, H.Adj u v → u.1 ≠ v.1) →
    (∀ v j j', j ≠ v.1 → j' ≠ v.1 → partDegree H v j = partDegree H v j') →
    (∀ v j, j ≠ v.1 → (24 / 25 + γ) * m ≤ partDegree H v j) →
    ∃ T, IsTriangleDecomposition H T

/-- Theorem 1.2(i) of B. Barber, D. Kühn, A. Lo, D. Osthus and A. Taylor, *Clique decompositions of
multipartite graphs and completion of Latin squares*, arXiv:1603.01043. For every `γ > 0` there is
an `m₀` such that, for all `m ≥ m₀`, a graph with three parts of size `m` and no edge inside a part
has a decomposition into triangles if every vertex has equally many neighbours in the two other
parts, and at least `(24/25 + γ) m` in each of them. -/
def TripartiteTriangleDecomposition : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ m₀ : ℕ, TriangleThreshold γ m₀

/-- An instance of three-dimensional matching: a set of triples in the product of three disjoint
sets of size `q`, each written as `Fin q`. -/
structure TripleSystem where
  /-- The common size of the three sets. -/
  q : ℕ
  /-- `mem x y z` says that the triple `(x, y, z)` is given. -/
  mem : Fin q → Fin q → Fin q → Prop

/-- There is a set `M` of `q` given triples, no two of which agree in any coordinate. -/
def TripleSystem.HasMatching (S : TripleSystem) : Prop :=
  ∃ M : Finset (Fin S.q × Fin S.q × Fin S.q), M.card = S.q ∧ (∀ t ∈ M, S.mem t.1 t.2.1 t.2.2) ∧
    ∀ t ∈ M, ∀ u ∈ M, t ≠ u → t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2

open Classical in
/-- The bit string of an instance: `q` ones, a zero, and the `q × q × q` table of the triples. -/
noncomputable def TripleSystem.encode (S : TripleSystem) : List Bool :=
  List.replicate S.q true ++ false :: (List.finRange S.q).flatMap fun x =>
    (List.finRange S.q).flatMap fun y => (List.finRange S.q).map fun z => decide (S.mem x y z)

/-- Problem [SP1], THREE-DIMENSIONAL MATCHING, of M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979): deciding whether a set of triples has a matching is NP-hard. The source says
NP-complete, which includes this. -/
def ThreeDimensionalMatchingHard : Prop :=
  NPHard TripleSystem.encode TripleSystem.HasMatching

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
