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

/-! # Total colourings of near-complete bipartite graphs

The statements to be proved and the definitions used in them: total colourings and
vertex-distinguishing edge colourings, bipartite graphs with two named sides, absence systems,
polynomial time and NP, and the two cited theorems. Only `ThreeDimensionalMatchingHard` is assumed. -/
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

/-! ## The whole result -/

/-- The whole result: parts (1) to (7), with one number `n₀ = max(10¹², 2 m_T(0.008))`, where
`m_T(0.008)` is the least `m₀` with `TriangleThreshold 0.008 m₀`. The hypothesis `hM` is the cited
NP-hardness of three-dimensional matching. The cited theorem on triangle decompositions is proved,
as `tripartiteTriangleDecomposition`, from Corollary 1.6 of Barber, Kühn, Lo, Osthus and Taylor.
For a bipartite graph `G` with sides `A` and `B`: `G.a = |A|`, `G.b = |B|`, `G.N` is the larger of
the two, `G.maxDeg = D`, `G.chi = χ''(G)` and `G.compl = J`. -/
theorem near_complete_bipartite_colouring (hM : ThreeDimensionalMatchingHard) :
    ∃ n₀ : ℕ,
    -- The value of `n₀`, where `mT` is the number `m_T(0.008)`.
    (∃ mT : ℕ, IsLeast {m₀ : ℕ | TriangleThreshold 0.008 m₀} mT ∧ n₀ = max (10 ^ 12) (2 * mT)) ∧
    -- (1) The palette theorem.
    (∀ G : BipGraph, n₀ ≤ G.N → ∀ (q : ℕ) (P : G.V → Finset (Fin q)),
      G.PaletteHypotheses q P → G.RealisesAbsences q P) ∧
    -- (2) The criterion.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete →
      (G.HasAbsenceSystem → G.chi = G.maxDeg + 1) ∧
      (¬ G.HasAbsenceSystem → G.chi = G.maxDeg + 2)) ∧
    -- (3) Unequal sides: Type 1 outside the exceptional case, and the test by directed graphs.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a < G.b →
      (¬ (G.b = G.a + 1 ∧ G.maxDeg = G.a) → G.chi = G.maxDeg + 1) ∧
      (G.b = G.a + 1 → G.maxDeg = G.a → (∀ x, G.deg (Sum.inl x) = G.maxDeg) →
        (G.chi = G.maxDeg + 1 ↔ G.HasMissingDigraph))) ∧
    -- Both outcomes occur in this last case for arbitrarily large `N`.
    (∀ m : ℕ, ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 1) ∧
    (∀ m : ℕ, ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 2) ∧
    -- (4) and (5a) Equal sides of size `n = G.a`.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b →
      -- (4a)
      (G.maxDeg + 2 ≤ G.a → G.a - G.maxDeg - 1 ≤ G.shortfall → G.chi = G.maxDeg + 1) ∧
      -- (4b), the packing and the case without 4-cycles
      (G.maxDeg + 2 ≤ G.a → G.shortfall ≤ G.a - G.maxDeg - 2 → G.chi = G.maxDeg + 1 →
        HasBicliquePacking G.compl.graph (G.a - G.maxDeg - 1 - G.shortfall)) ∧
      (G.maxDeg + 2 ≤ G.a → SquareFree G.compl.graph →
        (G.chi = G.maxDeg + 1 ↔ G.a - G.maxDeg - 1 ≤ G.shortfall)) ∧
      -- (4c)
      (G.maxDeg = G.a →
        (G.chi = G.a + 1 ↔ G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph)) ∧
      -- (4d)
      (G.a ≤ G.shortfall → G.chi = G.maxDeg + 1) ∧
      -- (5a)
      (G.maxDeg + 1 = G.a → (∀ v, (G.deficiency v : ℚ) ≤ G.shortfall / 2) →
        G.chi = G.maxDeg + 1)) ∧
    -- (4b), the examples: for every `h ≥ 2` and all large `n`.
    (∀ h : ℕ, 2 ≤ h → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + h = n ∧ G.shortfall = h - 2 ∧
      SquareFree G.compl.graph ∧ G.chi = G.maxDeg + 2) ∧
    -- (5b) For every even `d ≥ 6` and all large `n`, and hence no constant above `1/2` suffices.
    (∀ d : ℕ, Even d → 6 ≤ d → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∃ v, G.deficiency v = d / 2 + 3 ∧ ∀ w, w ≠ v → G.deficiency w ≤ d / 2) ∧
      G.chi = G.maxDeg + 2) ∧
    (∀ c : ℝ, 1 / 2 < c → ∃ d n₁ : ℕ, 0 < d ∧ ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∀ v, (G.deficiency v : ℝ) ≤ c * d) ∧ G.chi = G.maxDeg + 2) ∧
    -- (5c) `SparseGapOne` allows at most two vertices of degree more than 3 in `J`, and `SparseGapTwo`
    -- asks for exactly two.
    NPComplete (BipGraph.encodeIn (BipGraph.FixedGap n₀ 1))
      (BipGraph.TypeOneIn (BipGraph.FixedGap n₀ 1)) ∧
    NPComplete (BipGraph.encodeIn (BipGraph.SparseGapOne n₀))
      (BipGraph.TypeOneIn (BipGraph.SparseGapOne n₀)) ∧
    NPComplete (BipGraph.encodeIn (BipGraph.SparseGapTwo n₀))
      (BipGraph.TypeOneIn (BipGraph.SparseGapTwo n₀)) ∧
    -- (6a) The case `h = 1` is the first clause of (5c).
    (∀ h : ℕ, h ≠ 1 → InP (BipGraph.encodeIn (BipGraph.FixedGap n₀ h))
      (BipGraph.TypeOneIn (BipGraph.FixedGap n₀ h))) ∧
    -- (6b)
    (∀ G : BipGraph, n₀ ≤ G.N → G.a = G.b → ∀ k : ℕ, (∀ v, G.compl.deg v = k) →
      (k : ℚ) ≤ G.a / 100 →
      (G.chi = G.a - k + 1 ↔ HasBicliquePartition G.compl.graph (G.a - k + 1))) ∧
    (∀ t : ℝ, 0 < t → t < 1 → NPComplete (BipGraph.encodeIn (BipGraph.RegularComplement n₀ t))
      (BipGraph.TypeOneIn (BipGraph.RegularComplement n₀ t))) ∧
    -- (7)
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → ∃ k : ℕ, G.IsCountingBound k ∧
      IsLeast {k : ℕ | HasDistinguishingColouring G.graph k} k ∧
      (2 ≤ G.a → (G.a : ℚ) < 995 / 1000 * G.b →
        (G.degreeCount G.maxDeg = 1 → k = G.maxDeg) ∧
        (G.degreeCount G.maxDeg ≠ 1 → k = G.maxDeg + 1))) := by
  sorry

/-! ## Statements without a cited theorem

These hold for all bipartite graphs with nonempty sides, or give examples, and have no hypothesis on
the size `N` and no cited theorem. -/

/-- The total chromatic number of a bipartite graph is `D + 1` or `D + 2`. If it is `D + 1`, the
graph has an absence system. -/
theorem type_one_or_two (G : BipGraph) :
    (G.chi = G.maxDeg + 1 ∨ G.chi = G.maxDeg + 2) ∧
      (G.chi = G.maxDeg + 1 → G.HasAbsenceSystem) := by
  sorry

/-- For equal sides of size `n`, the shortfall `d = nD - e(G)` is the sum of the deficiencies over
`A`, and also over `B`. -/
theorem shortfall_eq_sum (G : BipGraph) (h : G.a = G.b) :
    G.shortfall = ∑ x : Fin G.a, G.deficiency (Sum.inl x) ∧
      G.shortfall = ∑ y : Fin G.b, G.deficiency (Sum.inr y) := by
  sorry

/-- The first sentence of (4b) without a density or size hypothesis. For equal sides of size `n`, if
`χ''(G) = D + 1` then `J` contains pairwise vertex-disjoint `K_{s i, s i}` with `s i ≥ 2` and with
the sum of the `s i - 1` at least `n - D - 1 - d`. This number is read as `0` when it is negative. -/
theorem packing_of_type_one (G : BipGraph) (h : G.a = G.b) (h1 : G.chi = G.maxDeg + 1) :
    HasBicliquePacking G.compl.graph (G.a - G.maxDeg - 1 - G.shortfall) := by
  sorry

/-- The examples of (4b): for every `h ≥ 2` and all large `n` there is a near-complete graph with
equal sides of size `n`, `D = n - h`, `d = h - 2`, no 4-cycle in `J`, and `χ''(G) = D + 2`. -/
theorem square_free_type_two_examples (h : ℕ) (hh : 2 ≤ h) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + h = n ∧ G.shortfall = h - 2 ∧
      SquareFree G.compl.graph ∧ G.chi = G.maxDeg + 2 := by
  sorry

/-- The examples of (5b): for every even `d ≥ 6` and all large `n` there is a near-complete graph
with equal sides of size `n`, `D = n - 1` and shortfall `d`, in which one vertex has deficiency
`d / 2 + 3`, all others have deficiency at most `d / 2`, and `χ''(G) = D + 2`. -/
theorem half_deficiency_type_two_examples (d : ℕ) (hd : Even d) (h6 : 6 ≤ d) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∃ v, G.deficiency v = d / 2 + 3 ∧ ∀ w, w ≠ v → G.deficiency w ≤ d / 2) ∧
      G.chi = G.maxDeg + 2 := by
  sorry

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
