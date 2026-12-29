/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Basic
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Matching

/-! # Absence systems and the two types

Degrees in `G` and in its bipartite complement, edge colourings written as tables, the passage from a
total colouring with `D + 1` colours to an absence system, the passage back from an absence system
that an edge colouring realises, and the two possible values of the total chromatic number. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable (G : BipGraph)

/-! ## Degrees as cardinalities of finite sets -/

open Classical in
theorem deg_inl' (x : Fin G.a) :
    G.deg (Sum.inl x) = (Finset.univ.filter fun y => G.adj x y).card := by
  rw [deg_inl, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
theorem deg_inr' (y : Fin G.b) :
    G.deg (Sum.inr y) = (Finset.univ.filter fun x => G.adj x y).card := by
  rw [deg_inr, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
theorem compl_deg_inl' (x : Fin G.a) :
    G.compl.deg (Sum.inl x) = (Finset.univ.filter fun y => ¬ G.adj x y).card := by
  refine (G.compl.deg_inl x).trans ?_
  change {y : Fin G.b | ¬ G.adj x y}.ncard = _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
theorem compl_deg_inr' (y : Fin G.b) :
    G.compl.deg (Sum.inr y) = (Finset.univ.filter fun x => ¬ G.adj x y).card := by
  refine (G.compl.deg_inr y).trans ?_
  change {x : Fin G.a | ¬ G.adj x y}.ncard = _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

theorem deg_add_deficiency (v : G.V) : G.deg v + G.deficiency v = G.maxDeg := by
  have := G.deg_le_maxDeg v
  unfold deficiency; omega

theorem exists_deg_eq_maxDeg : ∃ v, G.deg v = G.maxDeg := by
  obtain ⟨v, _, h⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨Sum.inl ⟨0, G.a_pos⟩, Finset.mem_univ _⟩
    G.deg
  exact ⟨v, h.symm⟩

theorem compl_deg_add_maxDeg_inl (x : Fin G.a) :
    G.compl.deg (Sum.inl x) + G.maxDeg = G.b + G.deficiency (Sum.inl x) := by
  have := G.compl_deg_inl x
  have := G.deg_add_deficiency (Sum.inl x)
  omega

theorem compl_deg_add_maxDeg_inr (y : Fin G.b) :
    G.compl.deg (Sum.inr y) + G.maxDeg = G.a + G.deficiency (Sum.inr y) := by
  have := G.compl_deg_inr y
  have := G.deg_add_deficiency (Sum.inr y)
  omega

variable {G} in
theorem NearComplete.inl (h : G.NearComplete) (x : Fin G.a) :
    100000 * G.compl.deg (Sum.inl x) ≤ G.b := by
  have h1 := h.1 x
  have h2 := G.compl_deg_inl x
  have h3 : (G.compl.deg (Sum.inl x) : ℚ) + G.deg (Sum.inl x) = G.b := by exact_mod_cast h2
  have : (100000 * G.compl.deg (Sum.inl x) : ℚ) ≤ G.b := by linarith
  exact_mod_cast this

variable {G} in
theorem NearComplete.inr (h : G.NearComplete) (y : Fin G.b) :
    100000 * G.compl.deg (Sum.inr y) ≤ G.a := by
  have h1 := h.2 y
  have h2 := G.compl_deg_inr y
  have h3 : (G.compl.deg (Sum.inr y) : ℚ) + G.deg (Sum.inr y) = G.a := by exact_mod_cast h2
  have : (100000 * G.compl.deg (Sum.inr y) : ℚ) ≤ G.a := by linarith
  exact_mod_cast this

/-- Near-completeness from bounds on the degrees of the bipartite complement. -/
theorem nearComplete_of_compl_deg (h1 : ∀ x, 100000 * G.compl.deg (Sum.inl x) ≤ G.b)
    (h2 : ∀ y, 100000 * G.compl.deg (Sum.inr y) ≤ G.a) : G.NearComplete := by
  constructor
  · intro x
    have h3 : (G.compl.deg (Sum.inl x) : ℚ) + G.deg (Sum.inl x) = G.b := by
      exact_mod_cast G.compl_deg_inl x
    have h4 : (100000 * G.compl.deg (Sum.inl x) : ℚ) ≤ G.b := by exact_mod_cast h1 x
    linarith
  · intro y
    have h3 : (G.compl.deg (Sum.inr y) : ℚ) + G.deg (Sum.inr y) = G.a := by
      exact_mod_cast G.compl_deg_inr y
    have h4 : (100000 * G.compl.deg (Sum.inr y) : ℚ) ≤ G.a := by exact_mod_cast h2 y
    linarith

/-- The palette theorem, part (1), for all graphs with `N ≥ n₀`. -/
def _root_.AbsenceSystemsCharacteriseTypeTotalColouringNear.PaletteBound (n₀ : ℕ) : Prop :=
  ∀ G : BipGraph, n₀ ≤ G.N → ∀ (q : ℕ) (P : G.V → Finset (Fin q)),
    G.PaletteHypotheses q P → G.RealisesAbsences q P

/-! ## Realisation by a table -/

variable {G}

/-- An edge colouring given by a table realises the sets `P v`, if it is proper and `P v` holds
exactly the colours that are not used at `v`. -/
theorem realises_of_table {q : ℕ} {P : G.V → Finset (Fin q)} (c : Fin G.a → Fin G.b → Fin q)
    (hA : ∀ x y y', G.adj x y → G.adj x y' → y ≠ y' → c x y ≠ c x y')
    (hB : ∀ x x' y, G.adj x y → G.adj x' y → x ≠ x' → c x y ≠ c x' y)
    (h1 : ∀ x k, k ∈ P (Sum.inl x) ↔ ∀ y, G.adj x y → c x y ≠ k)
    (h2 : ∀ y k, k ∈ P (Sum.inr y) ↔ ∀ x, G.adj x y → c x y ≠ k) : G.RealisesAbsences q P := by
  refine ⟨G.edgeColouring c, isProper_edgeColouring hA hB, ?_⟩
  rintro (x | y) k
  · rw [seen_inl, h1]
    simp
  · rw [seen_inr, h2]
    simp

/-- The table of a realisation. -/
theorem RealisesAbsences.table {q : ℕ} {P : G.V → Finset (Fin q)} (h : G.RealisesAbsences q P)
    (hq : 0 < q) : ∃ c : Fin G.a → Fin G.b → Fin q,
      (∀ x y y', G.adj x y → G.adj x y' → y ≠ y' → c x y ≠ c x y') ∧
      (∀ x x' y, G.adj x y → G.adj x' y → x ≠ x' → c x y ≠ c x' y) ∧
      (∀ x k, k ∈ P (Sum.inl x) ↔ ∀ y, G.adj x y → c x y ≠ k) ∧
      ∀ y k, k ∈ P (Sum.inr y) ↔ ∀ x, G.adj x y → c x y ≠ k := by
  classical
  obtain ⟨g, hg, hP⟩ := h
  let ed : ∀ x y, G.adj x y → G.graph.edgeSet := fun x y h =>
    ⟨s(Sum.inl x, Sum.inr y), G.graph_adj_lr.2 h⟩
  let c : Fin G.a → Fin G.b → Fin q := fun x y => if h : G.adj x y then g (ed x y h) else ⟨0, hq⟩
  have hc : ∀ x y (h : G.adj x y), c x y = g (ed x y h) := fun x y h => dite_eq_left h
  refine ⟨c, fun x y y' h h' hne => ?_, fun x x' y h h' hne => ?_, fun x k => ?_, fun y k => ?_⟩
  · rw [hc _ _ h, hc _ _ h']
    refine hg _ _ (fun e => hne ?_) ⟨Sum.inl x, by simp [ed], by simp [ed]⟩
    simpa [ed] using congrArg Subtype.val e
  · rw [hc _ _ h, hc _ _ h']
    refine hg _ _ (fun e => hne ?_) ⟨Sum.inr y, by simp [ed], by simp [ed]⟩
    simpa [ed] using congrArg Subtype.val e
  · rw [hP]
    constructor
    · intro h1 y h e
      exact h1 ⟨ed x y h, by simp [ed], by rw [← hc _ _ h, e]⟩
    · rintro h1 ⟨e, hv, rfl⟩
      obtain ⟨x', y, h, he⟩ := G.exists_ends e
      rw [he, Sym2.mem_iff] at hv
      rcases hv with hv | hv <;> cases hv
      exact h1 y h ((hc _ _ h).trans (congrArg g (Subtype.ext he.symm)))
  · rw [hP]
    constructor
    · intro h1 x h e
      exact h1 ⟨ed x y h, by simp [ed], by rw [← hc _ _ h, e]⟩
    · rintro h1 ⟨e, hv, rfl⟩
      obtain ⟨x, y', h, he⟩ := G.exists_ends e
      rw [he, Sym2.mem_iff] at hv
      rcases hv with hv | hv <;> cases hv
      exact h1 x h ((hc _ _ h).trans (congrArg g (Subtype.ext he.symm)))

/-! ## The two possible values -/

/-- A total colouring with `D + 1` colours makes the graph Type 1. -/
theorem chi_eq_of_colouring {f : G.V → Fin (G.maxDeg + 1)}
    {g : G.graph.edgeSet → Fin (G.maxDeg + 1)} (h : IsTotalColouring G.graph f g) :
    G.chi = G.maxDeg + 1 :=
  totalChromaticNumber_eq _ ⟨f, g, h⟩ fun _ ⟨_, _, h'⟩ => G.lt_of_colouring h'

/-- Realised sets `P v`, together with a proper vertex colouring `f` with `f v` in `P v`, give a total
colouring. -/
theorem type_one_of_realised {P : G.V → Finset (Fin (G.maxDeg + 1))}
    {f : G.V → Fin (G.maxDeg + 1)} (hf : ∀ u v, G.graph.Adj u v → f u ≠ f v) (hfP : ∀ v, f v ∈ P v)
    (h : G.RealisesAbsences (G.maxDeg + 1) P) : G.chi = G.maxDeg + 1 := by
  obtain ⟨g, hg, hP⟩ := h
  exact chi_eq_of_colouring ⟨hf, hg, fun v => (hP v _).1 (hfP v)⟩

variable (G)

/-- With `D + 2` colours there is always a total colouring. -/
theorem exists_colouring_add_two : ∃ (f : G.V → Fin (G.maxDeg + 2))
    (g : G.graph.edgeSet → Fin (G.maxDeg + 2)), IsTotalColouring G.graph f g := by
  classical
  obtain ⟨c, h0, h1, h2⟩ := exists_edge_colouring G.adj G.maxDeg
    (fun x => by rw [← deg_inl']; exact G.deg_le_maxDeg _)
    (fun y => by rw [← deg_inr']; exact G.deg_le_maxDeg _)
  let c' : Fin G.a → Fin G.b → Fin (G.maxDeg + 2) := fun x y => Fin.ofNat _ (c x y)
  have hc : ∀ x y, G.adj x y → (c' x y).val = c x y := fun x y h =>
    Nat.mod_eq_of_lt (by have := h0 x y h; omega)
  refine ⟨Sum.elim (fun _ => ⟨G.maxDeg, by omega⟩) fun _ => ⟨G.maxDeg + 1, by omega⟩,
    G.edgeColouring c', isTotal_edgeColouring ?_ ?_ ?_⟩
  · intro x y y' h h' hne e
    exact h1 x y y' h h' hne (by rw [← hc _ _ h, ← hc _ _ h', e])
  · intro x x' y h h' hne e
    exact h2 x x' y h h' hne (by rw [← hc _ _ h, ← hc _ _ h', e])
  · intro x y h
    have h3 := h0 x y h
    have h4 := hc x y h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · simpa using congrArg Fin.val e
    · have : c x y = G.maxDeg := h4.symm.trans (congrArg Fin.val e)
      omega
    · have : c x y = G.maxDeg + 1 := h4.symm.trans (congrArg Fin.val e)
      omega

theorem exists_colouring_chi : ∃ (f : G.V → Fin G.chi) (g : G.graph.edgeSet → Fin G.chi),
    IsTotalColouring G.graph f g :=
  Nat.sInf_mem (s := {k : ℕ | ∃ (f : G.V → Fin k) (g : G.graph.edgeSet → Fin k),
    IsTotalColouring G.graph f g}) ⟨_, G.exists_colouring_add_two⟩

theorem chi_eq_or : G.chi = G.maxDeg + 1 ∨ G.chi = G.maxDeg + 2 := by
  obtain ⟨f, g, h⟩ := G.exists_colouring_chi
  have h1 := G.lt_of_colouring h
  have h2 : G.chi ≤ G.maxDeg + 2 := Nat.sInf_le G.exists_colouring_add_two
  omega

variable {G}

/-- Colour classes of a proper edge colouring are matchings, so a colour is seen equally often on
the two sides. -/
theorem RealisesAbsences.balanced {q : ℕ} {P : G.V → Finset (Fin q)}
    (h : G.RealisesAbsences q P) : G.Balanced P := by
  classical
  intro c
  obtain ⟨t, hA, hB, h1, h2⟩ := h.table c.pos
  have e1 : (Finset.univ.filter fun x : Fin G.a => c ∉ P (Sum.inl x)).card =
      (Finset.univ.filter fun y : Fin G.b => c ∉ P (Sum.inr y)).card := by
    have k1 : ∀ x : Fin G.a, c ∉ P (Sum.inl x) → ∃ y, G.adj x y ∧ t x y = c := by
      intro x hx
      rw [h1] at hx
      push Not at hx
      exact hx
    have : Nonempty (Fin G.b) := ⟨⟨0, G.b_pos⟩⟩
    choose! m hm using k1
    refine Finset.card_bij (fun x _ => m x) ?_ ?_ ?_
    · intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hn => ?_⟩
      exact (h2 _ _).1 hn x (hm x hx).1 (hm x hx).2
    · intro x hx x' hx' e
      have hx := hm x (Finset.mem_filter.1 hx).2
      have hx' := hm x' (Finset.mem_filter.1 hx').2
      by_contra hne
      rw [← e] at hx'
      exact hB x x' _ hx.1 hx'.1 hne (hx.2.trans hx'.2.symm)
    · intro y hy
      have hy := (Finset.mem_filter.1 hy).2
      rw [h2] at hy
      push Not at hy
      obtain ⟨x, hxy, e⟩ := hy
      have hx : c ∉ P (Sum.inl x) := fun hn => (h1 _ _).1 hn y hxy e
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, ?_⟩
      by_contra hne
      exact hA x _ _ (hm x hx).1 hxy hne ((hm x hx).2.trans e.symm)
  have e2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
    (fun x => c ∈ P (Sum.inl x))
  have e3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.b)))
    (fun y => c ∈ P (Sum.inr y))
  rw [Finset.card_univ, Fintype.card_fin] at e2 e3
  unfold absentA absentB
  omega

variable (G)

/-- Necessity in the criterion (2): the colours absent on the edges of a total colouring with
`D + 1` colours form an absence system. -/
theorem hasAbsenceSystem_of_chi (h : G.chi = G.maxDeg + 1) : G.HasAbsenceSystem := by
  classical
  obtain ⟨f, g, hf, hg, hfg⟩ : ∃ (f : G.V → Fin (G.maxDeg + 1))
      (g : G.graph.edgeSet → Fin (G.maxDeg + 1)), IsTotalColouring G.graph f g :=
    h ▸ G.exists_colouring_chi
  let P : G.V → Finset (Fin (G.maxDeg + 1)) := fun v =>
    Finset.univ.filter fun c => c ∉ seen G.graph g v
  have hP : ∀ v c, c ∈ P v ↔ c ∉ seen G.graph g v := fun v c => by simp [P]
  have hr : G.RealisesAbsences (G.maxDeg + 1) P := ⟨g, hg, hP⟩
  refine ⟨P, f, fun v => ?_, hf, fun v => (hP v _).2 (hfg v), hr.balanced⟩
  obtain ⟨t, hA, hB, h1, h2⟩ := hr.table (Nat.succ_pos _)
  have key : ((P v)ᶜ).card = G.deg v := by
    rcases v with x | y
    · rw [deg_inl']
      symm
      refine Finset.card_bij (fun y _ => t x y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_compl, h1]
        exact fun hn => hn y (Finset.mem_filter.1 hy).2 rfl
      · intro y hy y' hy' e
        by_contra hne
        exact hA x y y' (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2 hne e
      · intro c hc
        rw [Finset.mem_compl, h1] at hc
        push Not at hc
        obtain ⟨y, hy, e⟩ := hc
        exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, e⟩
    · rw [deg_inr']
      symm
      refine Finset.card_bij (fun x _ => t x y) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_compl, h2]
        exact fun hn => hn x (Finset.mem_filter.1 hx).2 rfl
      · intro x hx x' hx' e
        by_contra hne
        exact hB x x' y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 hne e
      · intro c hc
        rw [Finset.mem_compl, h2] at hc
        push Not at hc
        obtain ⟨x, hx, e⟩ := hc
        exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, e⟩
  have := Finset.card_add_card_compl (P v)
  rw [Fintype.card_fin] at this
  omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
