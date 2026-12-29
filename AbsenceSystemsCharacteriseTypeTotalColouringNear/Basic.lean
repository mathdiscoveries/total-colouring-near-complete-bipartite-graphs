/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-! # Degrees, edges and lower bounds for the total chromatic number

Adjacency, degrees, the maximum degree and the edge count of a `BipGraph`, read off from the
relation `adj`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable (G : BipGraph)

@[simp] theorem graph_adj_lr {x : Fin G.a} {y : Fin G.b} :
    G.graph.Adj (Sum.inl x) (Sum.inr y) ↔ G.adj x y := by
  simp [graph]

@[simp] theorem graph_adj_rl {x : Fin G.a} {y : Fin G.b} :
    G.graph.Adj (Sum.inr y) (Sum.inl x) ↔ G.adj x y := by
  rw [SimpleGraph.adj_comm, graph_adj_lr]

@[simp] theorem graph_adj_ll {x x' : Fin G.a} :
    ¬ G.graph.Adj (Sum.inl x) (Sum.inl x') := by
  simp [graph]

@[simp] theorem graph_adj_rr {y y' : Fin G.b} :
    ¬ G.graph.Adj (Sum.inr y) (Sum.inr y') := by
  simp [graph]

theorem deg_inl (x : Fin G.a) : G.deg (Sum.inl x) = {y | G.adj x y}.ncard := by
  rw [deg, ← Set.ncard_image_of_injective {y | G.adj x y} (Sum.inr_injective (α := Fin G.a))]
  refine congrArg Set.ncard (Set.ext fun v => ?_)
  cases v <;> simp

theorem deg_inr (y : Fin G.b) : G.deg (Sum.inr y) = {x | G.adj x y}.ncard := by
  rw [deg, ← Set.ncard_image_of_injective {x | G.adj x y} (Sum.inl_injective (β := Fin G.b))]
  refine congrArg Set.ncard (Set.ext fun v => ?_)
  cases v <;> simp

private theorem ncard_not {n : ℕ} (p : Fin n → Prop) :
    {i | ¬ p i}.ncard + {i | p i}.ncard = n := by
  have h := Set.ncard_add_ncard_compl {i | p i}
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [add_comm]
  exact h

theorem compl_deg_inl (x : Fin G.a) :
    G.compl.deg (Sum.inl x) + G.deg (Sum.inl x) = G.b := by
  rw [deg_inl]
  exact (congrArg (· + _) (G.compl.deg_inl x)).trans (ncard_not _)

theorem compl_deg_inr (y : Fin G.b) :
    G.compl.deg (Sum.inr y) + G.deg (Sum.inr y) = G.a := by
  rw [deg_inr]
  exact (congrArg (· + _) (G.compl.deg_inr y)).trans (ncard_not _)

theorem deg_le_maxDeg (v : G.V) : G.deg v ≤ G.maxDeg := Finset.le_sup (Finset.mem_univ v)

theorem maxDeg_eq {m : ℕ} (h : ∀ v, G.deg v ≤ m) (v : G.V) (hv : G.deg v = m) : G.maxDeg = m :=
  le_antisymm (Finset.sup_le fun v _ => h v) (hv ▸ G.deg_le_maxDeg v)

theorem edgeCount_eq : G.edgeCount = {p : Fin G.a × Fin G.b | G.adj p.1 p.2}.ncard := by
  have hi : Injective fun p : Fin G.a × Fin G.b => (s(Sum.inl p.1, Sum.inr p.2) : Sym2 G.V) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simpa using h
  rw [edgeCount, ← Set.ncard_image_of_injective _ hi]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rcases u with x | y <;> rcases v with x' | y' <;> simp

open Classical in
/-- Counting edges by their ends in `A`. -/
theorem edgeCount_eq_sum_A : G.edgeCount = ∑ x, G.deg (Sum.inl x) := by
  rw [edgeCount_eq, Set.ncard_eq_toFinset_card', ← Finset.sum_congr rfl fun x _ => (G.deg_inl x).symm]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [← Finset.card_sigma]
  exact Finset.card_bij' (fun p _ => ⟨p.1, p.2⟩) (fun p _ => (p.1, p.2)) (by simp) (by simp)
    (by simp) (by simp)

open Classical in
/-- Counting edges by their ends in `B`. -/
theorem edgeCount_eq_sum_B : G.edgeCount = ∑ y, G.deg (Sum.inr y) := by
  rw [edgeCount_eq, Set.ncard_eq_toFinset_card', ← Finset.sum_congr rfl fun y _ => (G.deg_inr y).symm]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [← Finset.card_sigma]
  exact Finset.card_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => (p.2, p.1)) (by simp) (by simp)
    (by simp) (by simp)

private theorem sum_sub {n D : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ D) :
    n * D - ∑ i, f i = ∑ i, (D - f i) := by
  have h1 : ∑ i, (D - f i) + ∑ i, f i = n * D := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)]
    simp
  omega

/-- The shortfall is the sum of the deficiencies over either side. -/
theorem shortfall_eq (h : G.a = G.b) :
    G.shortfall = ∑ x : Fin G.a, G.deficiency (Sum.inl x) ∧
      G.shortfall = ∑ y : Fin G.b, G.deficiency (Sum.inr y) := by
  constructor
  · rw [shortfall, edgeCount_eq_sum_A]
    exact sum_sub _ fun x => G.deg_le_maxDeg _
  · rw [shortfall, edgeCount_eq_sum_B, congrArg (· * G.maxDeg) h]
    exact sum_sub _ fun y => G.deg_le_maxDeg _

end BipGraph

/-! ## Total colourings -/

/-- To compute the total chromatic number, colour with `k` colours and exclude fewer. -/
theorem totalChromaticNumber_eq {V : Type} (H : SimpleGraph V) {k : ℕ}
    (h : ∃ (f : V → Fin k) (g : H.edgeSet → Fin k), IsTotalColouring H f g)
    (h' : ∀ m, (∃ (f : V → Fin m) (g : H.edgeSet → Fin m), IsTotalColouring H f g) → k ≤ m) :
    totalChromaticNumber H = k :=
  le_antisymm (Nat.sInf_le h) (le_csInf ⟨k, h⟩ h')

/-- In a total colouring a vertex and the edges at it have different colours, so there are more
colours than edges at any vertex. -/
theorem BipGraph.deg_lt_of_colouring (G : BipGraph) {m : ℕ} {f : G.V → Fin m}
    {g : G.graph.edgeSet → Fin m} (h : IsTotalColouring G.graph f g) (v : G.V) : G.deg v < m := by
  classical
  let φ : G.graph.neighborSet v → G.graph.edgeSet := fun w => ⟨s(v, w.1), w.2⟩
  have hφ : Injective fun w => g (φ w) := by
    intro w w' hw
    by_contra hne
    refine h.2.1 (φ w) (φ w') (fun he => hne ?_) ⟨v, by simp [φ], by simp [φ]⟩ hw
    have := congrArg Subtype.val he
    have hv : v ≠ w'.1 := G.graph.ne_of_adj w'.2
    exact Subtype.ext (by simpa [φ, hv] using this)
  have hs : (insert (f v) (Set.range fun w => g (φ w))).ncard ≤ m := by
    have := Set.ncard_le_ncard (Set.subset_univ (insert (f v) (Set.range fun w => g (φ w))))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [Set.ncard_insert_of_notMem ?_ (Set.toFinite _), ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective hφ, Nat.card_coe_set_eq] at hs
  · exact hs
  · rintro ⟨w, hw⟩
    exact h.2.2 v ⟨φ w, by simp [φ], hw⟩

/-- The lower bound `D + 1 ≤ χ''(G)`. -/
theorem BipGraph.lt_of_colouring (G : BipGraph) {m : ℕ} {f : G.V → Fin m}
    {g : G.graph.edgeSet → Fin m} (h : IsTotalColouring G.graph f g) : G.maxDeg + 1 ≤ m := by
  have h0 : 0 < m := (f (Sum.inl ⟨0, G.a_pos⟩)).pos
  have : G.maxDeg < m := (Finset.sup_lt_iff h0).2 fun v _ => G.deg_lt_of_colouring h v
  omega

/-! ## Edge colourings from tables

An edge colouring of a bipartite graph is given by a table with one entry for every pair of a vertex
of `A` and a vertex of `B`. Entries at non-adjacent pairs play no role. -/

namespace BipGraph
variable (G : BipGraph)

theorem exists_ends (e : G.graph.edgeSet) :
    ∃ x y, G.adj x y ∧ (e : Sym2 G.V) = s(Sum.inl x, Sum.inr y) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with x | y <;> rcases v with x' | y'
    · exact absurd he G.graph_adj_ll
    · exact ⟨x, y', G.graph_adj_lr.1 he, rfl⟩
    · exact ⟨x', y, G.graph_adj_rl.1 he, Sym2.eq_swap⟩
    · exact absurd he G.graph_adj_rr

/-- The edge colouring with the table `c`. -/
noncomputable def edgeColouring {C : Type} (c : Fin G.a → Fin G.b → C) (e : G.graph.edgeSet) : C :=
  c (G.exists_ends e).choose (G.exists_ends e).choose_spec.choose

variable {G} {C : Type} {c : Fin G.a → Fin G.b → C}

theorem edgeColouring_eq {e : G.graph.edgeSet} {x : Fin G.a} {y : Fin G.b}
    (h : (e : Sym2 G.V) = s(Sum.inl x, Sum.inr y)) : G.edgeColouring c e = c x y := by
  have h1 := (G.exists_ends e).choose_spec.choose_spec.2
  replace h1 := h.symm.trans h1
  simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h1
  exact congrArg₂ c h1.1.symm h1.2.symm

theorem isProper_edgeColouring (hA : ∀ x y y', G.adj x y → G.adj x y' → y ≠ y' → c x y ≠ c x y')
    (hB : ∀ x x' y, G.adj x y → G.adj x' y → x ≠ x' → c x y ≠ c x' y) :
    IsProperEdgeColouring G.graph (G.edgeColouring c) := by
  rintro e e' hne ⟨v, hv, hv'⟩
  obtain ⟨x, y, h, he⟩ := G.exists_ends e
  obtain ⟨x', y', h', he'⟩ := G.exists_ends e'
  rw [edgeColouring_eq he, edgeColouring_eq he']
  rw [he, Sym2.mem_iff] at hv
  rw [he', Sym2.mem_iff] at hv'
  have hne' : ¬ (x = x' ∧ y = y') := by
    rintro ⟨rfl, rfl⟩
    exact hne (Subtype.ext (he.trans he'.symm))
  rcases hv with rfl | rfl <;> rcases hv' with hv' | hv' <;> cases hv'
  · exact hA x y y' h h' fun hy => hne' ⟨rfl, hy⟩
  · exact hB x x' y h h' fun hx => hne' ⟨hx, rfl⟩

theorem seen_inl (x : Fin G.a) : seen G.graph (G.edgeColouring c) (Sum.inl x) =
    {k | ∃ y, G.adj x y ∧ c x y = k} := by
  ext k
  constructor
  · rintro ⟨e, hv, rfl⟩
    obtain ⟨x', y, h, he⟩ := G.exists_ends e
    rw [he, Sym2.mem_iff] at hv
    rcases hv with hv | hv <;> cases hv
    exact ⟨y, h, (edgeColouring_eq he).symm⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨⟨s(Sum.inl x, Sum.inr y), G.graph_adj_lr.2 h⟩, by simp, edgeColouring_eq rfl⟩

theorem seen_inr (y : Fin G.b) : seen G.graph (G.edgeColouring c) (Sum.inr y) =
    {k | ∃ x, G.adj x y ∧ c x y = k} := by
  ext k
  constructor
  · rintro ⟨e, hv, rfl⟩
    obtain ⟨x, y', h, he⟩ := G.exists_ends e
    rw [he, Sym2.mem_iff] at hv
    rcases hv with hv | hv <;> cases hv
    exact ⟨x, h, (edgeColouring_eq he).symm⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨⟨s(Sum.inl x, Sum.inr y), G.graph_adj_lr.2 h⟩, by simp, edgeColouring_eq rfl⟩

/-- A total colouring from a table and the vertex colours of the two sides. -/
theorem isTotal_edgeColouring {f : G.V → C}
    (hA : ∀ x y y', G.adj x y → G.adj x y' → y ≠ y' → c x y ≠ c x y')
    (hB : ∀ x x' y, G.adj x y → G.adj x' y → x ≠ x' → c x y ≠ c x' y)
    (hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y) ∧ c x y ≠ f (Sum.inl x) ∧
      c x y ≠ f (Sum.inr y)) : IsTotalColouring G.graph f (G.edgeColouring c) := by
  refine ⟨?_, isProper_edgeColouring hA hB, ?_⟩
  · rintro (x | y) (x' | y') h
    · exact absurd h G.graph_adj_ll
    · exact (hf x y' (G.graph_adj_lr.1 h)).1
    · exact (hf x' y (G.graph_adj_rl.1 h)).1.symm
    · exact absurd h G.graph_adj_rr
  · rintro (x | y)
    · rw [seen_inl]
      rintro ⟨y, h, e⟩
      exact (hf x y h).2.1 e
    · rw [seen_inr]
      rintro ⟨x, h, e⟩
      exact (hf x y h).2.2 e

/-- A bipartite graph in which no two vertices of `A` have two common neighbours has no 4-cycle. -/
theorem squareFree_of_adj (h : ∀ x x' y y', x ≠ x' → y ≠ y' → G.adj x y → G.adj x y' →
    G.adj x' y → ¬ G.adj x' y') : SquareFree G.graph := by
  have key : ∀ u v w z : G.V, G.graph.Adj u v → G.graph.Adj v w → G.graph.Adj w z →
      G.graph.Adj z u → u ≠ w → v ≠ z → False := by
    rintro (u | u) (v | v) (w | w) (z | z) h1 h2 h3 h4 h5 h6 <;>
      simp only [graph_adj_lr, graph_adj_rl, graph_adj_ll, graph_adj_rr] at h1 h2 h3 h4
    · exact h u w v z (fun e => h5 (e ▸ rfl)) (fun e => h6 (e ▸ rfl)) h1 h4 h2 h3
    · exact h v z u w (fun e => h6 (e ▸ rfl)) (fun e => h5 (e ▸ rfl)) h1 h2 h4 h3
  intro v c hc hl
  have hinj := hc.getVert_injOn
  have h4 : c.getVert 4 = v := by rw [← hl]; exact c.getVert_length
  have a0 := c.adj_getVert_succ (i := 0) (by omega)
  have a1 := c.adj_getVert_succ (i := 1) (by omega)
  have a2 := c.adj_getVert_succ (i := 2) (by omega)
  have a3 := c.adj_getVert_succ (i := 3) (by omega)
  rw [c.getVert_zero] at a0
  rw [h4] at a3
  refine key _ _ _ _ a0 a1 a2 a3 (fun e => ?_) fun e => ?_
  · have := hinj (x₁ := 4) (x₂ := 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (h4.trans e)
    omega
  · have := hinj (x₁ := 1) (x₂ := 3) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    omega

/-- A graph with all degrees at most `1` has no cycle. -/
theorem not_isCycle_of_deg_le_one (h : ∀ v, G.deg v ≤ 1) (v : G.V) (c : G.graph.Walk v v) :
    ¬ c.IsCycle := by
  intro hc
  have h3 := hc.three_le_length
  have a0 := c.adj_getVert_succ (i := 0) (by omega)
  have a1 := c.adj_getVert_succ (i := c.length - 1) (by omega)
  rw [c.getVert_zero] at a0
  rw [Nat.sub_add_cancel (by omega), c.getVert_length] at a1
  have e := (Set.ncard_le_one_iff (Set.toFinite _)).1 (h v) a0 a1.symm
  have := hc.getVert_injOn (x₁ := 0 + 1) (x₂ := c.length - 1) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ e
  omega

end BipGraph

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
