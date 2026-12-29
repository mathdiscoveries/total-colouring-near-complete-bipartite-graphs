/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.AlgorithmCertificate
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.AlgorithmMatching
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GraphCode

/-! # The search for a certificate

A certificate is written as four lists of pairs (vertex, colour): the exceptional classes on the two
sides and the units on the two sides. The lists have a length that is bounded for fixed `h`, so there
are polynomially many of them. Each is checked with the help of the matching algorithm. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
open BipGraph

/-! ## Lists of bounded length -/

/-- All lists of at most `k` entries of `l`. -/
def shortLists {β : Type*} : ℕ → List β → List (List β)
  | 0, _ => [[]]
  | k + 1, l => [] :: l.flatMap fun x => (shortLists k l).map fun m => x :: m

theorem mem_shortLists {β : Type*} (k : ℕ) (l m : List β) :
    m ∈ shortLists k l ↔ m.length ≤ k ∧ ∀ x ∈ m, x ∈ l := by
  induction k generalizing m with
  | zero =>
    simp only [shortLists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · exact fun h => List.length_eq_zero_iff.1 (Nat.le_zero.1 h.1)
  | succ k ih =>
    cases m with
    | nil => simp [shortLists]
    | cons y m =>
      simp only [shortLists, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.add_le_add_iff_right, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, m', hm', rfl, rfl⟩
        exact ⟨((ih _).1 hm').1, hx, ((ih _).1 hm').2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨y, h2, m, (ih _).2 ⟨h1, h3⟩, rfl, rfl⟩

theorem polyTime_shortLists {α β : Type*} [Enc α] [Enc β] (k : ℕ) {l : α → List β}
    (hl : PolyTime l) : PolyTime fun a => shortLists k (l a) := by
  induction k with
  | zero => exact PolyTime.const' _
  | succ k ih =>
    refine PolyTime.cons (PolyTime.const' _) (PolyTime.flatMap hl (PolyTime.map
      (ih.comp' (PolyTime.fst PolyTime.id')) ?_))
    with_reducible_and_instances fun_prop

/-! ## Colours from a list of pairs -/

/-- A list of pairs (vertex, colour). -/
abbrev Pairs := List (ℕ × ℕ)

/-- The first colour below `C` that `l` gives to `v`. -/
def col (C : ℕ) (l : Pairs) (v : ℕ) : Option ℕ :=
  ((l.filter fun p => decide (p.1 = v) && decide (p.2 < C)).head?).map fun p => p.2

theorem col_some {C : ℕ} {l : Pairs} {v c : ℕ} (h : col C l v = some c) : (v, c) ∈ l ∧ c < C := by
  unfold col at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_of_mem_head? hp
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨h1, rfl, h2⟩ := this
  exact ⟨h1, h2⟩

theorem col_none {C : ℕ} {l : Pairs} {v : ℕ} : col C l v = none ↔ ∀ c < C, (v, c) ∉ l := by
  unfold col
  rw [Option.map_eq_none_iff, List.head?_eq_none_iff, List.filter_eq_nil_iff]
  constructor
  · intro h c hc hm
    exact h _ hm (by simp [hc])
  · rintro h ⟨v', c⟩ hm hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact h c hp.2 (hp.1 ▸ hm)

/-- The colours of a list as a function with values in `Fin C`. -/
theorem exists_colours (C n : ℕ) (l : Pairs) : ∃ α : Fin n → Option (Fin C),
    (∀ x c, α x = some c ↔ col C l x = some c.val) ∧ ∀ x, α x = none ↔ col C l x = none := by
  have : ∀ x : Fin n, ∃ o : Option (Fin C), (∀ c, o = some c ↔ col C l x = some c.val) ∧
      (o = none ↔ col C l x = none) := by
    intro x
    cases h : col C l x with
    | none => exact ⟨none, by simp, by simp⟩
    | some c =>
      refine ⟨some ⟨c, (col_some h).2⟩, fun c' => ?_, by simp⟩
      rw [Option.some.injEq, Option.some.injEq, Fin.ext_iff]
  choose α h1 h2 using this
  exact ⟨α, h1, h2⟩

/-- The list of a set of pairs. -/
def listOf {n C : ℕ} (R : Finset (Fin n × Fin C)) : Pairs := R.toList.map fun p => (p.1.val, p.2.val)

theorem mem_listOf {n C : ℕ} (R : Finset (Fin n × Fin C)) (x : Fin n) (c : Fin C) :
    (x.val, c.val) ∈ listOf R ↔ (x, c) ∈ R := by
  simp only [listOf, List.mem_map, Finset.mem_toList, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, h, h1, h2⟩ => Fin.ext h1 ▸ Fin.ext h2 ▸ h, fun h => ⟨x, c, h, rfl, rfl⟩⟩

theorem listOf_mem_shortLists {n C k : ℕ} (R : Finset (Fin n × Fin C)) (h : R.card ≤ k) :
    listOf R ∈ shortLists k ((List.range n).flatMap fun v => (List.range C).map fun c => (v, c)) := by
  rw [mem_shortLists]
  refine ⟨by simpa [listOf] using h, ?_⟩
  simp only [listOf, List.mem_map, List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
  rintro _ p - rfl
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

theorem col_listOf {n C : ℕ} (α : Fin n → Option (Fin C)) {R : Finset (Fin n × Fin C)}
    (hR : ∀ x c, (x, c) ∈ R ↔ α x = some c) :
    (∀ x c, α x = some c ↔ col C (listOf R) x = some c.val) ∧
      ∀ x, α x = none ↔ col C (listOf R) x = none := by
  have h1 : ∀ x : Fin n, ∀ c, col C (listOf R) x = some c → ∃ hc : c < C, α x = some ⟨c, hc⟩ := by
    intro x c h
    obtain ⟨h2, h3⟩ := col_some h
    exact ⟨h3, (hR _ _).1 ((mem_listOf R x ⟨c, h3⟩).1 h2)⟩
  have h2 : ∀ x, α x = none ↔ col C (listOf R) x = none := by
    intro x
    rw [col_none]
    constructor
    · intro h c hc hm
      have := (hR _ _).1 ((mem_listOf R x ⟨c, hc⟩).1 hm)
      rw [h] at this; cases this
    · intro h
      cases hx : α x with
      | none => rfl
      | some c => exact absurd ((mem_listOf R x c).2 ((hR _ _).2 hx)) (h c c.2)
  refine ⟨fun x c => ⟨fun h => ?_, fun h => (h1 x c h).2⟩, h2⟩
  cases hc : col C (listOf R) x with
  | none => rw [(h2 x).2 hc] at h; cases h
  | some c' =>
    obtain ⟨h3, h4⟩ := h1 x c' hc
    rw [h] at h4
    exact congrArg some (congrArg Fin.val (Option.some.inj h4)).symm

/-! ## The check -/

/-- The relation for the matching algorithm: missing edges between vertices without a colour, and all
pairs of two vertices with a colour. -/
def pairing (C : ℕ) (w : List Bool) (oA oB : Pairs) (x y : ℕ) : Bool :=
  ((col C oA x).isNone && ((col C oB y).isNone && !adjBit w x y)) ||
    ((col C oA x).isSome && (col C oB y).isSome)

/-- The conditions `proper`, `unitA` and `unitB` of a certificate. -/
def checkOwn (C : ℕ) (w : List Bool) (oA oB uA uB : Pairs) : Bool :=
  ((idxA w).all fun x => (idxB w).all fun y => (List.range C).all fun c => !adjBit w x y ||
    (!decide (col C oA x = some c) || !decide (col C oB y = some c))) &&
  (((idxA w).all fun x => (List.range C).all fun c =>
      !decide ((x, c) ∈ uA) || !decide (col C oA x = some c)) &&
    ((idxB w).all fun y => (List.range C).all fun c =>
      !decide ((y, c) ∈ uB) || !decide (col C oB y = some c)))

/-- The conditions `capA`, `capB` and `bal` of a certificate. -/
def checkUnits (C : ℕ) (w : List Bool) (oA oB uA uB : Pairs) : Bool :=
  (((idxA w).all fun x => decide (degBitA w x +
      ((List.range C).filter fun c => decide ((x, c) ∈ uA)).length ≤ maxDegBit w)) &&
    ((idxB w).all fun y => decide (degBitB w y +
      ((List.range C).filter fun c => decide ((y, c) ∈ uB)).length ≤ maxDegBit w))) &&
  (List.range C).all fun c =>
    decide (((idxA w).filter fun x => decide (col C oA x = some c)).length +
        ((idxA w).filter fun x => decide ((x, c) ∈ uA)).length =
      ((idxB w).filter fun y => decide (col C oB y = some c)).length +
        ((idxB w).filter fun y => decide ((y, c) ∈ uB)).length)

/-- The conditions `count` and `pairs` of a certificate. -/
def checkRest (C : ℕ) (w : List Bool) (oA oB : Pairs) : Bool :=
  decide (((List.range C).filter fun c => ((idxA w).any fun x => decide (col C oA x = some c)) ||
      ((idxB w).any fun y => decide (col C oB y = some c))).length +
    ((idxA w).filter fun x => (col C oA x).isNone).length ≤ maxDegBit w + 1) &&
  hasPerfect (idxA w).length (pairing C w oA oB)

theorem check_iff (G : BipGraph) (hab : G.a = G.b) {C : ℕ} {oA oB uA uB : Pairs}
    {α : Fin G.a → Option (Fin C)} {β : Fin G.b → Option (Fin C)}
    {SA : Fin G.a → Finset (Fin C)} {SB : Fin G.b → Finset (Fin C)}
    (hα : ∀ x c, α x = some c ↔ col C oA x = some c.val) (hα0 : ∀ x, α x = none ↔ col C oA x = none)
    (hβ : ∀ x c, β x = some c ↔ col C oB x = some c.val) (hβ0 : ∀ x, β x = none ↔ col C oB x = none)
    (hSA : ∀ x c, c ∈ SA x ↔ (x.val, c.val) ∈ uA) (hSB : ∀ x c, c ∈ SB x ↔ (x.val, c.val) ∈ uB) :
    (checkOwn C G.encode oA oB uA uB && (checkUnits C G.encode oA oB uA uB &&
      checkRest C G.encode oA oB)) = true ↔ Certificate G α β SA SB := by
  classical
  have cA : ∀ c : Fin C, ((List.range G.a).filter fun x => decide (col C oA x = some c.val)).length =
      (Finset.univ.filter fun x => α x = some c).card := fun c => by
    rw [length_filter_range]; simp only [hα, decide_eq_true_eq]
  have cB : ∀ c : Fin C, ((List.range G.b).filter fun x => decide (col C oB x = some c.val)).length =
      (Finset.univ.filter fun x => β x = some c).card := fun c => by
    rw [length_filter_range]; simp only [hβ, decide_eq_true_eq]
  have hA : ∀ c : Fin C, ((List.range G.a).filter fun x => decide ((x, c.val) ∈ uA)).length =
      (Finset.univ.filter fun x => c ∈ SA x).card := fun c => by
    rw [length_filter_range]; simp only [hSA, decide_eq_true_eq]
  have hB : ∀ c : Fin C, ((List.range G.b).filter fun x => decide ((x, c.val) ∈ uB)).length =
      (Finset.univ.filter fun x => c ∈ SB x).card := fun c => by
    rw [length_filter_range]; simp only [hSB, decide_eq_true_eq]
  have kA : ∀ x : Fin G.a, ((List.range C).filter fun c => decide ((x.val, c) ∈ uA)).length =
      (SA x).card := fun x => by
    rw [length_filter_range]; congr 1; ext c; simp [hSA]
  have kB : ∀ x : Fin G.b, ((List.range C).filter fun c => decide ((x.val, c) ∈ uB)).length =
      (SB x).card := fun x => by
    rw [length_filter_range]; congr 1; ext c; simp [hSB]
  have n1 : ((List.range C).filter fun c =>
      ((List.range G.a).any fun x => decide (col C oA x = some c)) ||
      ((List.range G.b).any fun y => decide (col C oB y = some c))).length =
      (Finset.univ.filter fun c => (∃ x, α x = some c) ∨ ∃ y, β y = some c).card := by
    rw [length_filter_range]
    refine congrArg _ (Finset.filter_congr fun c _ => ?_)
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, hα, hβ]
    exact or_congr ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.2, h⟩⟩
      ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.2, h⟩⟩
  have n2 : ((List.range G.a).filter fun x => (col C oA x).isNone).length =
      (Finset.univ.filter fun x => α x = none).card := by
    rw [length_filter_range]; simp only [hα0, Option.isNone_iff_eq_none]
  have pm : hasPerfect G.a (pairing C G.encode oA oB) = true ↔ ∃ σ : Fin G.a ≃ Fin G.b, ∀ x,
      (α x = none ∧ β (σ x) = none ∧ ¬ G.adj x (σ x)) ∨ (α x ≠ none ∧ β (σ x) ≠ none) := by
    have key : ∀ (x : Fin G.a) (y : Fin G.b), pairing C G.encode oA oB x y = true ↔
        (α x = none ∧ β y = none ∧ ¬ G.adj x y) ∨ (α x ≠ none ∧ β y ≠ none) := by
      intro x y
      simp only [pairing, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, Ne, hα0,
        hβ0, ← adjBit_encode, Bool.not_eq_true', Bool.not_eq_true, Option.isSome_iff_ne_none]
    rw [hasPerfect_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.trans (finCongr hab), fun x => (key x _).1 (hσ x)⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.trans (finCongr hab.symm), fun x => (key x _).2 (hσ x)⟩
  simp only [checkOwn, checkUnits, checkRest, idxA_encode, idxB_encode, maxDegBit_encode,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.length_range, n1, n2, pm]
  have dA := fun x => G.deg_add_deficiency (Sum.inl x)
  have dB := fun x => G.deg_add_deficiency (Sum.inr x)
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, h7, h8⟩
    refine ⟨fun x y c hxy hx hy => ?_, fun x c hc hx => ?_, fun x c hc hx => ?_, fun x => ?_,
      fun x => ?_, fun c => ?_, h7, h8⟩
    · rcases h1 x x.2 y y.2 c c.2 with h | h | h
      · rw [(G.adjBit_encode x y).2 hxy] at h; cases h
      · exact h ((hα x c).1 hx)
      · exact h ((hβ y c).1 hy)
    · exact (h2 x x.2 c c.2).elim (fun h => h ((hSA x c).1 hc)) fun h => h ((hα x c).1 hx)
    · exact (h3 x x.2 c c.2).elim (fun h => h ((hSB x c).1 hc)) fun h => h ((hβ x c).1 hx)
    · have := h4 x x.2
      rw [kA, degBitA_encode] at this
      have := dA x
      omega
    · have := h5 x x.2
      rw [kB, degBitB_encode] at this
      have := dB x
      omega
    · have := h6 c c.2
      rwa [cA, cB, hA, hB] at this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨fun x hx y hy c hc => ?_, fun x hx c hc => ?_, fun x hx c hc => ?_⟩,
      ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun c hc => ?_⟩, h7, h8⟩
    · by_cases a1 : adjBit G.encode x y = true
      · by_cases a2 : col C oA x = some c
        · exact Or.inr (Or.inr fun a3 => h1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨c, hc⟩
            ((G.adjBit_encode ⟨x, hx⟩ ⟨y, hy⟩).1 a1) ((hα ⟨x, hx⟩ ⟨c, hc⟩).2 a2)
            ((hβ ⟨y, hy⟩ ⟨c, hc⟩).2 a3))
        · exact Or.inr (Or.inl a2)
      · exact Or.inl (by simpa using a1)
    · by_cases a1 : (x, c) ∈ uA
      · exact Or.inr fun a2 => h2 ⟨x, hx⟩ ⟨c, hc⟩ ((hSA ⟨x, hx⟩ ⟨c, hc⟩).2 a1)
          ((hα ⟨x, hx⟩ ⟨c, hc⟩).2 a2)
      · exact Or.inl a1
    · by_cases a1 : (x, c) ∈ uB
      · exact Or.inr fun a2 => h3 ⟨x, hx⟩ ⟨c, hc⟩ ((hSB ⟨x, hx⟩ ⟨c, hc⟩).2 a1)
          ((hβ ⟨x, hx⟩ ⟨c, hc⟩).2 a2)
      · exact Or.inl a1
    · have e1 := kA ⟨x, hx⟩
      have e2 := G.degBitA_encode ⟨x, hx⟩
      have := dA ⟨x, hx⟩
      have := h4 ⟨x, hx⟩
      simp only at e1 e2
      omega
    · have e1 := kB ⟨x, hx⟩
      have e2 := G.degBitB_encode ⟨x, hx⟩
      have := dB ⟨x, hx⟩
      have := h5 ⟨x, hx⟩
      simp only at e1 e2
      omega
    · have e1 := cA ⟨c, hc⟩
      have e2 := cB ⟨c, hc⟩
      have e3 := hA ⟨c, hc⟩
      have e4 := hB ⟨c, hc⟩
      simp only at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
      exact h6 ⟨c, hc⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
end
end
