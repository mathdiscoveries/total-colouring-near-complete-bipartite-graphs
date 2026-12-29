/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GraphCode

/-! # The question whether a graph is Type 1 is in NP

A certificate is a total colouring with `D + 1` colours, written as a table of bits: one row of
`D + 1` bits for every pair `(x, y)` with `x ≤ a` and `y ≤ b`. The row `(x, y)` with `x < a` and
`y < b` marks the colour of the edge `xy`, the row `(x, b)` that of the vertex `x` of `A`, and the
row `(a, y)` that of the vertex `y` of `B`. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

/-- The bit of the colour `k` in the row `(x, y)` of the certificate `c`. -/
def mark (w c : List Bool) (x y k : ℕ) : Bool :=
  c.getD ((x * (sideB w + 1) + y) * (maxDegBit w + 1) + k) false

/-- The numbers of the colours. -/
def idxC (w : List Bool) : List ℕ := List.range (min (maxDegBit w + 1) w.length)

@[fun_prop] theorem polyTime_idxC : PolyTime idxC :=
  PolyTime.range (u := fun w : List Bool => Unary.mk (min (maxDegBit w + 1) w.length))
    (PolyTime.mk_min (by with_reducible_and_instances fun_prop) (PolyTime.mk_length PolyTime.id'))

/-- Every edge and every vertex has a colour. -/
def checkSome (w c : List Bool) : Bool :=
  ((idxA w).all fun x => (idxB w).all fun y => !adjBit w x y ||
    (idxC w).any fun k => mark w c x y k) &&
  (((idxA w).all fun x => (idxC w).any fun k => mark w c x (sideB w) k) &&
    (idxB w).all fun y => (idxC w).any fun k => mark w c (sideA w) y k)

/-- No two edges at one vertex have a common colour. -/
def checkEdges (w c : List Bool) : Bool :=
  ((idxA w).all fun x => (idxB w).all fun y => (idxB w).all fun y' => (idxC w).all fun k =>
    (decide (y = y') || (!adjBit w x y || !adjBit w x y')) ||
      (!mark w c x y k || !mark w c x y' k)) &&
  ((idxA w).all fun x => (idxA w).all fun x' => (idxB w).all fun y => (idxC w).all fun k =>
    (decide (x = x') || (!adjBit w x y || !adjBit w x' y)) ||
      (!mark w c x y k || !mark w c x' y k))

/-- An edge and its two ends have no common colours. -/
def checkEnds (w c : List Bool) : Bool :=
  (idxA w).all fun x => (idxB w).all fun y => (idxC w).all fun k => !adjBit w x y ||
    ((!mark w c x (sideB w) k || !mark w c (sideA w) y k) &&
      ((!mark w c x (sideB w) k || !mark w c x y k) &&
        (!mark w c (sideA w) y k || !mark w c x y k)))

theorem polyTime_check : PolyTime fun z : List Bool => checkSome (unpair z).1 (unpair z).2 &&
    (checkEdges (unpair z).1 (unpair z).2 && checkEnds (unpair z).1 (unpair z).2) := by
  have hA : PolyTime fun z : List Bool => idxA (unpair z).1 := by
    with_reducible_and_instances fun_prop
  have hB : PolyTime fun z : List Bool => idxB (unpair z).1 := by
    with_reducible_and_instances fun_prop
  have hC : PolyTime fun z : List Bool => idxC (unpair z).1 := by
    with_reducible_and_instances fun_prop
  unfold checkSome checkEdges checkEnds mark
  refine PolyTime.and (PolyTime.and ?_ (PolyTime.and ?_ ?_)) (PolyTime.and (PolyTime.and ?_ ?_) ?_)
  · refine PolyTime.all hA (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.or (by with_reducible_and_instances fun_prop)
        (PolyTime.any (hC.comp' (by with_reducible_and_instances fun_prop)) ?_)))
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hA
      (PolyTime.any (hC.comp' (by with_reducible_and_instances fun_prop)) ?_)
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hB
      (PolyTime.any (hC.comp' (by with_reducible_and_instances fun_prop)) ?_)
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hA (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hC.comp' (by with_reducible_and_instances fun_prop)) ?_)))
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hA (PolyTime.all (hA.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hC.comp' (by with_reducible_and_instances fun_prop)) ?_)))
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hA (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hC.comp' (by with_reducible_and_instances fun_prop)) ?_))
    with_reducible_and_instances fun_prop

namespace BipGraph
variable (G : BipGraph)

/-- What the three checks say about a table `m` of marks. -/
structure Marks (m : ℕ → ℕ → ℕ → Prop) : Prop where
  edge : ∀ x < G.a, ∀ y < G.b, adjBit G.encode x y = true → ∃ k < G.maxDeg + 1, m x y k
  vertA : ∀ x < G.a, ∃ k < G.maxDeg + 1, m x G.b k
  vertB : ∀ y < G.b, ∃ k < G.maxDeg + 1, m G.a y k
  rowA : ∀ x < G.a, ∀ y < G.b, ∀ y' < G.b, ∀ k < G.maxDeg + 1,
    (y = y' ∨ adjBit G.encode x y = false ∨ adjBit G.encode x y' = false) ∨ ¬ m x y k ∨ ¬ m x y' k
  rowB : ∀ x < G.a, ∀ x' < G.a, ∀ y < G.b, ∀ k < G.maxDeg + 1,
    (x = x' ∨ adjBit G.encode x y = false ∨ adjBit G.encode x' y = false) ∨ ¬ m x y k ∨ ¬ m x' y k
  ends : ∀ x < G.a, ∀ y < G.b, ∀ k < G.maxDeg + 1, adjBit G.encode x y = false ∨
    ((¬ m x G.b k ∨ ¬ m G.a y k) ∧ (¬ m x G.b k ∨ ¬ m x y k) ∧ (¬ m G.a y k ∨ ¬ m x y k))

theorem maxDeg_lt_length : G.maxDeg + 1 ≤ G.encode.length := by
  obtain ⟨v, hv⟩ := G.exists_deg_eq_maxDeg
  have := G.a_lt_length
  have := G.b_lt_length
  rcases v with x | y
  · have := G.compl_deg_inl x; omega
  · have := G.compl_deg_inr y; omega

theorem idxC_encode : idxC G.encode = List.range (G.maxDeg + 1) := by
  rw [idxC, maxDegBit_encode, min_eq_left G.maxDeg_lt_length]

theorem check_iff (c : List Bool) : (checkSome G.encode c && (checkEdges G.encode c &&
    checkEnds G.encode c)) = true ↔ G.Marks fun x y k => mark G.encode c x y k = true := by
  simp only [checkSome, checkEdges, checkEnds, idxA_encode, idxB_encode, idxC_encode,
    sideA_encode, sideB_encode, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨fun x hx y hy h => ?_, h2, h3, ?_, ?_, ?_⟩
    · exact (h1 x hx y hy).resolve_left (by simp [h])
    · simpa only [Bool.not_eq_true] using h4
    · simpa only [Bool.not_eq_true] using h5
    · simpa only [Bool.not_eq_true] using h6
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨fun x hx y hy => ?_, h2, h3⟩, ⟨?_, ?_⟩, ?_⟩
    · by_cases h : adjBit G.encode x y = true
      · exact Or.inr (h1 x hx y hy h)
      · exact Or.inl (by simpa using h)
    · simpa only [Bool.not_eq_true] using h4
    · simpa only [Bool.not_eq_true] using h5
    · simpa only [Bool.not_eq_true] using h6

/-- The colouring that the marks describe. -/
theorem Marks.chi_eq {m : ℕ → ℕ → ℕ → Prop} (h : G.Marks m) : G.chi = G.maxDeg + 1 := by
  classical
  have h1 : ∀ x : Fin G.a, ∀ y : Fin G.b, ∃ k : Fin (G.maxDeg + 1), G.adj x y → m x y k := by
    intro x y
    by_cases hxy : G.adj x y
    · obtain ⟨k, hk, hm⟩ := h.edge x x.2 y y.2 ((G.adjBit_encode x y).2 hxy)
      exact ⟨⟨k, hk⟩, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hxy⟩
  choose e he using h1
  have h2 : ∀ x : Fin G.a, ∃ k : Fin (G.maxDeg + 1), m x G.b k := fun x => by
    obtain ⟨k, hk, hm⟩ := h.vertA x x.2
    exact ⟨⟨k, hk⟩, hm⟩
  choose fA hfA using h2
  have h3 : ∀ y : Fin G.b, ∃ k : Fin (G.maxDeg + 1), m G.a y k := fun y => by
    obtain ⟨k, hk, hm⟩ := h.vertB y y.2
    exact ⟨⟨k, hk⟩, hm⟩
  choose fB hfB using h3
  refine chi_eq_of_colouring (f := Sum.elim fA fB) (g := G.edgeColouring e)
    (isTotal_edgeColouring ?_ ?_ ?_)
  · intro x y y' hy hy' hne heq
    have a1 := (G.adjBit_encode x y).2 hy
    have a2 := (G.adjBit_encode x y').2 hy'
    have := h.rowA x x.2 y y.2 y' y'.2 (e x y) (e x y).2
    rw [a1, a2] at this
    have b2 := he x y' hy'
    rw [← heq] at b2
    simp [he x y hy, b2, Fin.val_inj, hne] at this
  · intro x x' y hx hx' hne heq
    have a1 := (G.adjBit_encode x y).2 hx
    have a2 := (G.adjBit_encode x' y).2 hx'
    have := h.rowB x x.2 x' x'.2 y y.2 (e x y) (e x y).2
    rw [a1, a2] at this
    have b2 := he x' y hx'
    rw [← heq] at b2
    simp [he x y hx, b2, Fin.val_inj, hne] at this
  · intro x y hxy
    have a1 := (G.adjBit_encode x y).2 hxy
    have key := fun k : Fin (G.maxDeg + 1) => h.ends x x.2 y y.2 k k.2
    simp only [a1, Bool.true_eq_false, false_or] at key
    refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
    · have := (key (fA x)).1
      have b2 := hfB y
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
      rw [← heq] at b2
      simp [hfA x, b2] at this
    · have := (key (fA x)).2.1
      have b2 := he x y hxy
      simp only [Sum.elim_inl] at heq
      rw [heq] at b2
      simp [hfA x, b2] at this
    · have := (key (fB y)).2.2
      have b2 := he x y hxy
      simp only [Sum.elim_inr] at heq
      rw [heq] at b2
      simp [hfB y, b2] at this

/-- The marks of a total colouring. -/
theorem exists_marks (h : G.chi = G.maxDeg + 1) :
    ∃ t : Fin (G.a + 1) → Fin (G.b + 1) → Fin (G.maxDeg + 1),
      G.Marks fun x y k => ∃ (hx : x < G.a + 1) (hy : y < G.b + 1), (t ⟨x, hx⟩ ⟨y, hy⟩ : ℕ) = k := by
  classical
  obtain ⟨f, g, hf, hg, hfg⟩ : ∃ (f : G.V → Fin (G.maxDeg + 1))
      (g : G.graph.edgeSet → Fin (G.maxDeg + 1)), IsTotalColouring G.graph f g :=
    h ▸ G.exists_colouring_chi
  let P : G.V → Finset (Fin (G.maxDeg + 1)) := fun v =>
    Finset.univ.filter fun c => c ∉ seen G.graph g v
  have hP : ∀ v c, c ∈ P v ↔ c ∉ seen G.graph g v := fun v c => by simp [P]
  have hr : G.RealisesAbsences (G.maxDeg + 1) P := ⟨g, hg, hP⟩
  obtain ⟨e, hA, hB, h1, h2⟩ := hr.table (Nat.succ_pos _)
  let t : Fin (G.a + 1) → Fin (G.b + 1) → Fin (G.maxDeg + 1) := fun x y =>
    if hx : x.val < G.a then if hy : y.val < G.b then e ⟨x, hx⟩ ⟨y, hy⟩ else f (Sum.inl ⟨x, hx⟩)
    else if hy : y.val < G.b then f (Sum.inr ⟨y, hy⟩) else 0
  have t1 : ∀ x y (hx : x < G.a) (hy : y < G.b), t ⟨x, by omega⟩ ⟨y, by omega⟩ = e ⟨x, hx⟩ ⟨y, hy⟩ :=
    fun x y hx hy => by simp [t, hx, hy]
  have t2 : ∀ x (hx : x < G.a), t ⟨x, by omega⟩ ⟨G.b, by omega⟩ = f (Sum.inl ⟨x, hx⟩) :=
    fun x hx => by simp [t, hx]
  have t3 : ∀ y (hy : y < G.b), t ⟨G.a, by omega⟩ ⟨y, by omega⟩ = f (Sum.inr ⟨y, hy⟩) :=
    fun x hx => by simp [t, hx]
  have ad : ∀ x y (hx : x < G.a) (hy : y < G.b), adjBit G.encode x y = false ∨
      G.adj ⟨x, hx⟩ ⟨y, hy⟩ := fun x y hx hy => by
    by_cases h : adjBit G.encode x y = true
    · exact Or.inr ((G.adjBit_encode ⟨x, hx⟩ ⟨y, hy⟩).1 h)
    · exact Or.inl (by simpa using h)
  refine ⟨t, ⟨fun x hx y hy _ => ⟨_, Fin.is_lt _, by omega, by omega, rfl⟩,
    fun x hx => ⟨_, Fin.is_lt _, by omega, by omega, rfl⟩,
    fun x hx => ⟨_, Fin.is_lt _, by omega, by omega, rfl⟩, ?_, ?_, ?_⟩⟩
  · intro x hx y hy y' hy' k hk
    rcases ad x y hx hy with a1 | a1
    · exact Or.inl (Or.inr (Or.inl a1))
    rcases ad x y' hx hy' with a2 | a2
    · exact Or.inl (Or.inr (Or.inr a2))
    by_cases hne : y = y'
    · exact Or.inl (Or.inl hne)
    · refine Or.inr (not_and_or.1 ?_)
      rintro ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩
      rw [t1 x y hx hy] at k1
      rw [t1 x y' hx hy'] at k2
      exact hA _ _ _ a1 a2 (by simpa using hne) (Fin.ext (k1.trans k2.symm))
  · intro x hx x' hx' y hy k hk
    rcases ad x y hx hy with a1 | a1
    · exact Or.inl (Or.inr (Or.inl a1))
    rcases ad x' y hx' hy with a2 | a2
    · exact Or.inl (Or.inr (Or.inr a2))
    by_cases hne : x = x'
    · exact Or.inl (Or.inl hne)
    · refine Or.inr (not_and_or.1 ?_)
      rintro ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩
      rw [t1 x y hx hy] at k1
      rw [t1 x' y hx' hy] at k2
      exact hB _ _ _ a1 a2 (by simpa using hne) (Fin.ext (k1.trans k2.symm))
  · intro x hx y hy k hk
    rcases ad x y hx hy with a1 | a1
    · exact Or.inl a1
    refine Or.inr ⟨not_and_or.1 ?_, not_and_or.1 ?_, not_and_or.1 ?_⟩
    · rintro ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩
      rw [t2 x hx] at k1
      rw [t3 y hy] at k2
      exact hf _ _ (G.graph_adj_lr.2 a1) (Fin.ext (k1.trans k2.symm))
    · rintro ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩
      rw [t2 x hx] at k1
      rw [t1 x y hx hy] at k2
      exact (h1 _ _).1 ((hP _ _).2 (hfg (Sum.inl ⟨x, hx⟩))) _ a1 (Fin.ext (k2.trans k1.symm))
    · rintro ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩
      rw [t3 y hy] at k1
      rw [t1 x y hx hy] at k2
      exact (h2 _ _).1 ((hP _ _).2 (hfg (Sum.inr ⟨y, hy⟩))) _ a1 (Fin.ext (k2.trans k1.symm))

/-- For every class `K` of graphs, the question whether a graph of `K` is Type 1 is in NP. -/
theorem inNP_typeOneIn (K : BipGraph → Prop) : InNP (encodeIn K) (TypeOneIn K) := by
  classical
  refine ⟨.X * .X, fun a => let z := pairCode (encodeIn K a.1) a.2
    checkSome (unpair z).1 (unpair z).2 &&
    (checkEdges (unpair z).1 (unpair z).2 && checkEnds (unpair z).1 (unpair z).2), ?_, ?_⟩
  · exact PolyTime.computable (fun z => [checkSome (unpair z).1 (unpair z).2 &&
      (checkEdges (unpair z).1 (unpair z).2 && checkEnds (unpair z).1 (unpair z).2)])
      ((polyTime_check.cons (PolyTime.const' [])).comp' PolyTime.val') fun a => rfl
  · rintro ⟨G, hG⟩
    change G.chi = G.maxDeg + 1 ↔ ∃ c : List Bool, c.length ≤ _ ∧ _
    simp only [unpair_pairCode, encodeIn]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := G.exists_marks h
      let c := grid ((G.a + 1) * (G.b + 1)) (G.maxDeg + 1) fun i k => decide
        (t ⟨i / (G.b + 1), Nat.div_lt_of_lt_mul (i.2.trans_eq (Nat.mul_comm _ _))⟩
          ⟨i % (G.b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ = k)
      refine ⟨c, ?_, (G.check_iff c).2 ?_⟩
      · rw [length_grid, Polynomial.eval_mul, Polynomial.eval_X]
        refine Nat.mul_le_mul ?_ G.maxDeg_lt_length
        rw [length_encode]; exact Nat.le_succ _
      · have key : ∀ x < G.a + 1, ∀ y < G.b + 1, ∀ k < G.maxDeg + 1, (mark G.encode c x y k = true ↔
            ∃ (hx : x < G.a + 1) (hy : y < G.b + 1), (t ⟨x, hx⟩ ⟨y, hy⟩ : ℕ) = k) := by
          intro x hx y hy k hk
          have hi : x * (G.b + 1) + y < (G.a + 1) * (G.b + 1) := by
            have := Nat.mul_le_mul_right (G.b + 1) (Nat.succ_le_of_lt hx)
            rw [Nat.succ_mul] at this
            omega
          have e1 : (x * (G.b + 1) + y) / (G.b + 1) = x := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hy,
              Nat.zero_add]
          have e2 : (x * (G.b + 1) + y) % (G.b + 1) = y := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
          rw [mark, sideB_encode, maxDegBit_encode, List.getD_eq_getElem?_getD,
            getElem?_grid _ _ _ ⟨_, hi⟩ ⟨k, hk⟩]
          simp only [Option.getD_some, decide_eq_true_eq, e1, e2, Fin.ext_iff]
          exact ⟨fun h => ⟨hx, hy, h⟩, fun ⟨_, _, h⟩ => h⟩
        have l1 : G.b < G.b + 1 := Nat.lt_succ_self _
        have l2 : G.a < G.a + 1 := Nat.lt_succ_self _
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ht
        refine ⟨fun x hx y hy h => ?_, fun x hx => ?_, fun y hy => ?_, fun x hx y hy y' hy' k hk => ?_,
          fun x hx x' hx' y hy k hk => ?_, fun x hx y hy k hk => ?_⟩
        · obtain ⟨k, hk, h⟩ := p1 x hx y hy h
          exact ⟨k, hk, (key x (by omega) y (by omega) k hk).2 h⟩
        · obtain ⟨k, hk, h⟩ := p2 x hx
          exact ⟨k, hk, (key x (by omega) _ l1 k hk).2 h⟩
        · obtain ⟨k, hk, h⟩ := p3 y hy
          exact ⟨k, hk, (key _ l2 y (by omega) k hk).2 h⟩
        · rw [key x (by omega) y (by omega) k hk, key x (by omega) y' (by omega) k hk]
          exact p4 x hx y hy y' hy' k hk
        · rw [key x (by omega) y (by omega) k hk, key x' (by omega) y (by omega) k hk]
          exact p5 x hx x' hx' y hy k hk
        · rw [key x (by omega) y (by omega) k hk, key x (by omega) _ l1 k hk,
            key _ l2 y (by omega) k hk]
          exact p6 x hx y hy k hk
    · rintro ⟨c, -, hc⟩
      exact ((G.check_iff c).1 hc).chi_eq

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
