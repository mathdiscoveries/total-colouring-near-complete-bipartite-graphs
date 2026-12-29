/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.TripleMatching
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Toolkit.Simulate

/-! # Bit strings of bipartite graphs

Reading a graph from its bit string, writing the bit string of a graph that is given by two lists of
named vertices, and polynomial-time reductions between NP-hard problems. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

/-! ## Reading a graph -/

/-- The size of the side `A`, read from the bit string of a graph. -/
def sideA (w : List Bool) : ℕ := lead w

/-- The rest of the bit string after the first unary number. -/
def restA (w : List Bool) : List Bool := w.drop (lead w + 1)

/-- The size of the side `B`, read from the bit string of a graph. -/
def sideB (w : List Bool) : ℕ := lead (restA w)

/-- The table of the adjacency, read from the bit string of a graph. -/
def adjTable (w : List Bool) : List Bool := (restA w).drop (sideB w + 1)

/-- The entry `(x, y)` of the table of the adjacency. -/
def adjBit (w : List Bool) (x y : ℕ) : Bool := (adjTable w).getD (x * sideB w + y) false

/-- The numbers below `a`. -/
def idxA (w : List Bool) : List ℕ := List.range (min (sideA w) w.length)

/-- The numbers below `b`. -/
def idxB (w : List Bool) : List ℕ := List.range (min (sideB w) w.length)

@[fun_prop] theorem polyTime_sideA : PolyTime sideA := polyTime_lead

@[fun_prop] theorem polyTime_restA : PolyTime restA := by
  unfold restA; with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_sideB : PolyTime sideB := by
  unfold sideB; with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_adjTable : PolyTime adjTable := by
  unfold adjTable; with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_idxA : PolyTime idxA :=
  PolyTime.range (u := fun w : List Bool => Unary.mk (min (sideA w) w.length))
    (PolyTime.mk_min polyTime_sideA (PolyTime.mk_length PolyTime.id'))

@[fun_prop] theorem polyTime_idxB : PolyTime idxB :=
  PolyTime.range (u := fun w : List Bool => Unary.mk (min (sideB w) w.length))
    (PolyTime.mk_min polyTime_sideB (PolyTime.mk_length PolyTime.id'))

@[fun_prop] theorem polyTime_adjBit {α : Type*} [Enc α] {w : α → List Bool} {x y : α → ℕ}
    (hw : PolyTime w) (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => adjBit (w a) (x a) (y a) := by
  unfold adjBit; with_reducible_and_instances fun_prop

/-- The table of a relation, row by row. -/
def grid (a b : ℕ) (p : Fin a → Fin b → Bool) : List Bool :=
  (List.finRange a).flatMap fun x => (List.finRange b).map fun y => p x y

theorem length_grid (a b : ℕ) (p : Fin a → Fin b → Bool) : (grid a b p).length = a * b := by
  rw [grid, length_flatMap_const (n := b) _ fun x => by simp]
  simp

theorem getElem?_grid (a b : ℕ) (p : Fin a → Fin b → Bool) (x : Fin a) (y : Fin b) :
    (grid a b p)[x.val * b + y.val]? = some (p x y) := by
  rw [grid, flatMap_rows (n := b) _ (fun x => by simp) _ x (by simp) _ y.2]
  simp

namespace BipGraph
variable (G : BipGraph)

open Classical in
theorem encode_eq : G.encode = List.replicate G.a true ++ false :: (List.replicate G.b true ++
    false :: grid G.a G.b fun x y => decide (G.adj x y)) := rfl

theorem sideA_encode : sideA G.encode = G.a := lead_replicate _ _

open Classical in
theorem restA_encode : restA G.encode = List.replicate G.b true ++
    false :: grid G.a G.b fun x y => decide (G.adj x y) := by
  rw [restA, show lead G.encode = G.a from G.sideA_encode, encode_eq]
  rw [← List.singleton_append, ← List.append_assoc]
  exact List.drop_left' (by simp)

theorem sideB_encode : sideB G.encode = G.b := by
  rw [sideB, restA_encode, lead_replicate]

open Classical in
theorem adjTable_encode : adjTable G.encode = grid G.a G.b fun x y => decide (G.adj x y) := by
  rw [adjTable, sideB_encode, restA_encode, ← List.singleton_append, ← List.append_assoc]
  exact List.drop_left' (by simp)

theorem adjBit_encode (x : Fin G.a) (y : Fin G.b) :
    adjBit G.encode x y = true ↔ G.adj x y := by
  classical
  rw [adjBit, sideB_encode, adjTable_encode, List.getD_eq_getElem?_getD, getElem?_grid]
  simp

theorem length_encode : G.encode.length = (G.a + 1) * (G.b + 1) + 1 := by
  classical
  rw [encode_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons, length_grid]
  ring

theorem a_lt_length : G.a < G.encode.length := by
  rw [length_encode]; nlinarith [G.a_pos, G.b_pos]

theorem b_lt_length : G.b < G.encode.length := by
  rw [length_encode]; nlinarith [G.a_pos, G.b_pos]

theorem idxA_encode : idxA G.encode = List.range G.a := by
  rw [idxA, sideA_encode, min_eq_left G.a_lt_length.le]

theorem idxB_encode : idxB G.encode = List.range G.b := by
  rw [idxB, sideB_encode, min_eq_left G.b_lt_length.le]

end BipGraph

/-! ## Degrees -/

/-- The degree of the vertex `x` of `A`, computed from the bit string. -/
def degBitA (w : List Bool) (x : ℕ) : ℕ := ((idxB w).filter fun y => adjBit w x y).length

/-- The degree of the vertex `y` of `B`, computed from the bit string. -/
def degBitB (w : List Bool) (y : ℕ) : ℕ := ((idxA w).filter fun x => adjBit w x y).length

/-- The largest entry of a list. -/
def listMax (l : List ℕ) : ℕ := l.foldl max 0

/-- The maximum degree, computed from the bit string. -/
def maxDegBit (w : List Bool) : ℕ :=
  max (listMax ((idxA w).map (degBitA w))) (listMax ((idxB w).map (degBitB w)))

theorem le_foldl_max (l : List ℕ) (i : ℕ) : i ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left _ _).trans (ih _)

theorem listMax_le_iff (l : List ℕ) (n : ℕ) : listMax l ≤ n ↔ ∀ x ∈ l, x ≤ n := by
  have : ∀ i, l.foldl max i ≤ n ↔ i ≤ n ∧ ∀ x ∈ l, x ≤ n := by
    induction l with
    | nil => simp
    | cons a l ih => intro i; rw [List.foldl_cons, ih]; simp [and_assoc]
  rw [listMax, this]
  simp

@[fun_prop] theorem polyTime_listMax {α : Type*} [Enc α] {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun a => listMax (l a) := by
  refine PolyTime.comp' (g := listMax) ?_ hl
  refine PolyTime.foldl (l := fun l : List ℕ => l) (i := fun _ => 0) (g := fun _ s x => max s x)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) .X fun a s x => ?_
  rw [Polynomial.eval_X]
  rcases max_choice s x with h | h <;> rw [h] <;> omega

@[fun_prop] theorem polyTime_degBitA {α : Type*} [Enc α] {w : α → List Bool} {x : α → ℕ}
    (hw : PolyTime w) (hx : PolyTime x) : PolyTime fun a => degBitA (w a) (x a) := by
  unfold degBitA; with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_degBitB {α : Type*} [Enc α] {w : α → List Bool} {x : α → ℕ}
    (hw : PolyTime w) (hx : PolyTime x) : PolyTime fun a => degBitB (w a) (x a) := by
  unfold degBitB; with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_maxDegBit : PolyTime maxDegBit := by
  unfold maxDegBit; with_reducible_and_instances fun_prop

theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter fun i : Fin n => p i = true).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  change ((Finset.range n).filter fun i => p i = true).card = _
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  exact ⟨fun h => ⟨⟨i, h.1⟩, h.2, rfl⟩, fun ⟨j, h1, h2⟩ => h2 ▸ ⟨j.2, h1⟩⟩

namespace BipGraph
variable (G : BipGraph)

theorem degBitA_encode (x : Fin G.a) : degBitA G.encode x = G.deg (Sum.inl x) := by
  classical
  rw [degBitA, idxB_encode, length_filter_range, deg_inl']
  simp only [adjBit_encode]

theorem degBitB_encode (y : Fin G.b) : degBitB G.encode y = G.deg (Sum.inr y) := by
  classical
  rw [degBitB, idxA_encode, length_filter_range, deg_inr']
  simp only [adjBit_encode]

theorem maxDegBit_encode : maxDegBit G.encode = G.maxDeg := by
  refine le_antisymm (max_le ?_ ?_) (Finset.sup_le ?_)
  · rw [listMax_le_iff, idxA_encode]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact (G.degBitA_encode ⟨x, hx⟩).le.trans (G.deg_le_maxDeg _)
  · rw [listMax_le_iff, idxB_encode]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact (G.degBitB_encode ⟨x, hx⟩).le.trans (G.deg_le_maxDeg _)
  · rintro (x | y) -
    · refine le_trans ?_ (le_max_left _ _)
      refine (listMax_le_iff _ _).1 le_rfl _ (List.mem_map.2 ⟨x, ?_, G.degBitA_encode x⟩)
      rw [idxA_encode]; exact List.mem_range.2 x.2
    · refine le_trans ?_ (le_max_right _ _)
      refine (listMax_le_iff _ _).1 le_rfl _ (List.mem_map.2 ⟨y, ?_, G.degBitB_encode y⟩)
      rw [idxB_encode]; exact List.mem_range.2 y.2

end BipGraph

/-! ## Writing a graph -/

section
variable {W : Type}

/-- The graph with the vertices of `A` and `B` listed in `L` and `M`, and with adjacency `r`. -/
def ofLists (L M : List W) (hL : L ≠ []) (hM : M ≠ []) (r : W → W → Bool) : BipGraph :=
  ⟨L.length, M.length, List.length_pos_iff.2 hL, List.length_pos_iff.2 hM,
    fun x y => r L[x] M[y] = true⟩

/-- The bit string of the graph `ofLists L M _ _ r`. -/
def listsCode (L M : List W) (r : W → W → Bool) : List Bool :=
  List.replicate L.length true ++ false :: (List.replicate M.length true ++
    false :: L.flatMap fun u => M.map fun v => r u v)

theorem encode_ofLists (L M : List W) (hL : L ≠ []) (hM : M ≠ []) (r : W → W → Bool) :
    (ofLists L M hL hM r).encode = listsCode L M r := by
  classical
  unfold listsCode BipGraph.encode ofLists
  congr 3
  have h1 : ∀ u : W, (List.finRange M.length).map (fun y => r u M[y]) = M.map fun v => r u v := by
    intro u
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  have h2 : L.flatMap (fun u => M.map fun v => r u v) =
      (List.finRange L.length).flatMap fun x => M.map fun v => r L[x] v := by
    have h3 : L = (List.finRange L.length).map fun x => L[x] :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    conv_lhs => rw [h3]
    rw [List.flatMap_map]
  rw [h2]
  congr 2
  funext x
  simp [← h1]

theorem polyTime_listsCode {α : Type*} [Enc α] [Enc W] {L M : α → List W} {r : α → W → W → Bool}
    (hL : PolyTime L) (hM : PolyTime M) (hr : PolyTime fun p : (α × W) × W => r p.1.1 p.1.2 p.2) :
    PolyTime fun a => listsCode (L a) (M a) (r a) := by
  unfold listsCode
  refine PolyTime.append (PolyTime.replicate_length hL (PolyTime.const' _))
    (PolyTime.cons (PolyTime.const' _) (PolyTime.append
      (PolyTime.replicate_length hM (PolyTime.const' _)) (PolyTime.cons (PolyTime.const' _) ?_)))
  exact PolyTime.flatMap hL (PolyTime.map (hM.comp' (by with_reducible_and_instances fun_prop)) hr)

end

/-! ## Reductions -/

/-- NP-hardness passes along a reduction that a function of the calculus `PolyTime` computes on the
bit strings. -/
theorem NPHard.reduce {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {P : α → Prop}
    {Q : β → Prop} (h : NPHard ea P) (f : α → β) (F : List Bool → List Bool) (hF : PolyTime F)
    (hf : ∀ a, F (ea a) = eb (f a)) (hPQ : ∀ a, P a ↔ Q (f a)) : NPHard eb Q := by
  intro L hL
  obtain ⟨g, ⟨M⟩, hg⟩ := h L hL
  refine ⟨fun x => f (g x), ?_, fun x => (hg x).trans (hPQ _)⟩
  exact PolyTime.computable (fun x => F (ea (g x)))
    ((hF.comp' (polyTime_of_computable M)).comp' PolyTime.val') fun x => hf _

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
