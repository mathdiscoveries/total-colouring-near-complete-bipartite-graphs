/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessStars

/-! # The gadget graph of a set of triples

`T` is the set of all triples, `V` the set of the elements in one coordinate, `π i t` is the
coordinate `i` of the triple `t`, and `ι i t` numbers the triples with a given coordinate `i`. The
graph has `Q + 1` copies `u i v j` of every element. The connector `k i v j` is joined to the copies
`j` and `j + 1` and to a leaf. For a triple `t` and a coordinate `i` there are three vertices `a i t`,
`l i t`, `c i t`: `a i t` is joined to `l i t`, to `c i t` and, if `t` is a given triple, to the copy
number `ι i t` of its element. The vertex `c 1 t` is joined to `c 0 t` and `c 2 t`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

/-- The vertices of the gadget graph. -/
inductive Vtx (T V : Type) (Q : ℕ)
  | a (i : Fin 3) (t : T)
  | l (i : Fin 3) (t : T)
  | c (i : Fin 3) (t : T)
  | k (i : Fin 3) (v : V) (j : Fin Q)
  | m (i : Fin 3) (v : V) (j : Fin Q)
  | u (i : Fin 3) (v : V) (j : Fin (Q + 1))
  deriving DecidableEq

variable {T V : Type} {Q : ℕ}

/-- The vertices as a sum type. -/
def vtxEquiv : Vtx T V Q ≃ (Fin 3 × T) ⊕ (Fin 3 × T) ⊕ (Fin 3 × T) ⊕ (Fin 3 × V × Fin Q) ⊕
    (Fin 3 × V × Fin Q) ⊕ (Fin 3 × V × Fin (Q + 1)) where
  toFun
    | .a i t => .inl (i, t)
    | .l i t => .inr (.inl (i, t))
    | .c i t => .inr (.inr (.inl (i, t)))
    | .k i v j => .inr (.inr (.inr (.inl (i, v, j))))
    | .m i v j => .inr (.inr (.inr (.inr (.inl (i, v, j)))))
    | .u i v j => .inr (.inr (.inr (.inr (.inr (i, v, j)))))
  invFun
    | .inl (i, t) => .a i t
    | .inr (.inl (i, t)) => .l i t
    | .inr (.inr (.inl (i, t))) => .c i t
    | .inr (.inr (.inr (.inl (i, v, j)))) => .k i v j
    | .inr (.inr (.inr (.inr (.inl (i, v, j))))) => .m i v j
    | .inr (.inr (.inr (.inr (.inr (i, v, j))))) => .u i v j
  left_inv w := by cases w <;> rfl
  right_inv w := by
    rcases w with ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, v, j⟩ | ⟨i, v, j⟩ | ⟨i, v, j⟩ <;> rfl

instance [Fintype T] [Fintype V] : Fintype (Vtx T V Q) := Fintype.ofEquiv _ vtxEquiv.symm

/-- The gadget graph, every edge in one direction. -/
def arc (π : Fin 3 → T → V) (ι : Fin 3 → T → Fin Q) (mem : T → Prop) :
    Vtx T V Q → Vtx T V Q → Prop
  | .a i t, .l i' t' => i = i' ∧ t = t'
  | .a i t, .c i' t' => i = i' ∧ t = t'
  | .a i t, .u i' v j => i = i' ∧ mem t ∧ v = π i t ∧ j.val = (ι i t).val
  | .k i v j, .m i' v' j' => i = i' ∧ v = v' ∧ j = j'
  | .k i v j, .u i' v' j' => i = i' ∧ v = v' ∧ (j'.val = j.val ∨ j'.val = j.val + 1)
  | .c i t, .c i' t' => t = t' ∧ i = 1 ∧ i' ≠ 1
  | _, _ => False

/-- The gadget graph. -/
def gad (π : Fin 3 → T → V) (ι : Fin 3 → T → Fin Q) (mem : T → Prop) (w w' : Vtx T V Q) : Prop :=
  arc π ι mem w w' ∨ arc π ι mem w' w

/-- The side of a vertex. -/
def sd : Vtx T V Q → Bool
  | .a i _ => !decide (i = 1)
  | .k i _ _ => !decide (i = 1)
  | .l i _ => decide (i = 1)
  | .c i _ => decide (i = 1)
  | .m i _ _ => decide (i = 1)
  | .u i _ _ => decide (i = 1)

/-- The coordinate of a vertex. -/
def crd : Vtx T V Q → Fin 3
  | .a i _ => i
  | .k i _ _ => i
  | .l i _ => i
  | .c i _ => i
  | .m i _ _ => i
  | .u i _ _ => i

variable {π : Fin 3 → T → V} {ι : Fin 3 → T → Fin Q} {mem : T → Prop}

theorem gad_symm (w w' : Vtx T V Q) (h : gad π ι mem w w') : gad π ι mem w' w := h.symm

theorem sd_ne (w w' : Vtx T V Q) (h : gad π ι mem w w') : sd w ≠ sd w' := by
  have key : ∀ w w' : Vtx T V Q, arc π ι mem w w' → sd w ≠ sd w' := by
    intro w w' h
    cases w <;> cases w' <;> simp only [arc] at h
    · obtain ⟨rfl, -⟩ := h; simp [sd]
    · obtain ⟨rfl, -⟩ := h; simp [sd]
    · obtain ⟨rfl, -⟩ := h; simp [sd]
    · obtain ⟨-, rfl, h⟩ := h; simp [sd, h]
    · obtain ⟨rfl, -⟩ := h; simp [sd]
    · obtain ⟨rfl, -⟩ := h; simp [sd]
  exact h.elim (key _ _) fun h => (key _ _ h).symm

/-! ## Neighbours -/

theorem gad_l {i : Fin 3} {t : T} {w : Vtx T V Q} (h : gad π ι mem (.l i t) w) : w = .a i t := by
  cases w <;> simp only [gad, arc, or_false, false_or] at h
  rw [h.1, h.2]

theorem gad_m {i : Fin 3} {v : V} {j : Fin Q} {w : Vtx T V Q} (h : gad π ι mem (.m i v j) w) :
    w = .k i v j := by
  cases w <;> simp only [gad, arc, or_false, false_or] at h
  rw [h.1, h.2.1, h.2.2]

theorem gad_a {i : Fin 3} {t : T} {w : Vtx T V Q} (h : gad π ι mem (.a i t) w) :
    w = .l i t ∨ w = .c i t ∨ w = .u i (π i t) (ι i t).castSucc ∧ mem t := by
  cases w <;> simp only [gad, arc, or_false] at h
  · rw [h.1, h.2]; simp
  · rw [h.1, h.2]; simp
  · obtain ⟨rfl, h1, rfl, h2⟩ := h
    exact Or.inr (Or.inr ⟨congrArg _ (Fin.ext h2), h1⟩)

theorem gad_k {i : Fin 3} {v : V} {j : Fin Q} {w : Vtx T V Q} (h : gad π ι mem (.k i v j) w) :
    w = .m i v j ∨ w = .u i v j.castSucc ∨ w = .u i v j.succ := by
  cases w <;> simp only [gad, arc, or_false] at h
  · rw [h.1, h.2.1, h.2.2]; simp
  · obtain ⟨rfl, rfl, h | h⟩ := h
    · exact Or.inr (Or.inl (congrArg _ (Fin.ext h)))
    · exact Or.inr (Or.inr (congrArg _ (Fin.ext h)))

theorem gad_c {i : Fin 3} {t : T} {w : Vtx T V Q} (h : gad π ι mem (.c i t) w) :
    w = .a i t ∨ (i = 1 ∧ (w = .c 0 t ∨ w = .c 2 t)) ∨ (i ≠ 1 ∧ w = .c 1 t) := by
  cases w with
  | a i' t' => simp only [gad, arc, false_or] at h; rw [h.1, h.2]; simp
  | c i' t' =>
    simp only [gad, arc] at h
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have : i' = 0 ∨ i' = 2 := by omega
      rcases this with rfl | rfl <;> simp
    · exact Or.inr (Or.inr ⟨h, rfl⟩)
  | _ => simp [gad, arc] at h

theorem gad_u {i : Fin 3} {v : V} {j : Fin (Q + 1)} {w : Vtx T V Q}
    (h : gad π ι mem (.u i v j) w) :
    (∃ t, w = .a i t ∧ mem t ∧ v = π i t ∧ j = (ι i t).castSucc) ∨
      ∃ j', w = .k i v j' ∧ (j = j'.castSucc ∨ j = j'.succ) := by
  cases w <;> simp only [gad, arc, or_false, false_or] at h
  · obtain ⟨rfl, h1, h2, h3⟩ := h
    exact Or.inl ⟨_, rfl, h1, h2, Fin.ext h3⟩
  · obtain ⟨rfl, rfl, h | h⟩ := h
    · exact Or.inr ⟨_, rfl, Or.inl (Fin.ext h)⟩
    · exact Or.inr ⟨_, rfl, Or.inr (Fin.ext h)⟩

/-! ## Degrees -/

theorem exists_gad (hQ : V → 0 < Q) (w : Vtx T V Q) : ∃ w', gad π ι mem w w' := by
  cases w with
  | a i t => exact ⟨.l i t, Or.inl ⟨rfl, rfl⟩⟩
  | l i t => exact ⟨.a i t, Or.inr ⟨rfl, rfl⟩⟩
  | c i t => exact ⟨.a i t, Or.inr ⟨rfl, rfl⟩⟩
  | k i v j => exact ⟨.m i v j, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | m i v j => exact ⟨.k i v j, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | u i v j =>
    have := hQ v
    by_cases hj : j.val < Q
    · exact ⟨.k i v ⟨j, hj⟩, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
    · exact ⟨.k i v ⟨Q - 1, by omega⟩, Or.inr ⟨rfl, rfl, Or.inr (by have := j.2; simp only; omega)⟩⟩

theorem card_gad_le [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]
    (hb : ∀ i, Function.Injective fun t => (π i t, ι i t)) (w : Vtx T V Q)
    [DecidablePred (gad π ι mem w)] :
    (Finset.univ.filter fun w' => gad π ι mem w w').card ≤ 3 := by
  have two : ∀ s : Finset (Vtx T V Q), s.card ≤ 3 → (∀ w', gad π ι mem w w' → w' ∈ s) →
      (Finset.univ.filter fun w' => gad π ι mem w w').card ≤ 3 := fun s hs h =>
    (Finset.card_le_card fun w' hw' => h w' (Finset.mem_filter.1 hw').2).trans hs
  cases w with
  | a i t =>
    refine two {.l i t, .c i t, .u i (π i t) (ι i t).castSucc} Finset.card_le_three fun w' h => ?_
    rcases gad_a h with rfl | rfl | ⟨rfl, -⟩ <;> simp
  | l i t => exact two {.a i t} (by simp) fun w' h => by simp [gad_l h]
  | c i t =>
    by_cases hi : i = 1
    · refine two {.a i t, .c 0 t, .c 2 t} Finset.card_le_three fun w' h => ?_
      rcases gad_c h with rfl | ⟨-, rfl | rfl⟩ | ⟨h', rfl⟩
      · simp
      · simp
      · simp
      · exact absurd hi h'
    · refine two {.a i t, .c 1 t} (Finset.card_le_two.trans (by omega)) fun w' h => ?_
      rcases gad_c h with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
      · simp
      · exact absurd h hi
      · simp
  | k i v j =>
    refine two {.m i v j, .u i v j.castSucc, .u i v j.succ} Finset.card_le_three fun w' h => ?_
    rcases gad_k h with rfl | rfl | rfl <;> simp
  | m i v j => exact two {.k i v j} (by simp) fun w' h => by simp [gad_m h]
  | u i v j =>
    let g : Vtx T V Q → Fin 3 := fun
      | .a _ _ => 0
      | .k _ _ j' => if j.val = j'.val then 1 else 2
      | _ => 0
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) g (fun _ _ => Finset.mem_univ _)
      ?_).trans (by simp)
    intro x hx y hy hxy
    rcases gad_u (Finset.mem_filter.1 hx).2 with ⟨t, rfl, -, h1, h2⟩ | ⟨j1, rfl, h1⟩ <;>
      rcases gad_u (Finset.mem_filter.1 hy).2 with ⟨t', rfl, -, h3, h4⟩ | ⟨j2, rfl, h2⟩
    · have : t = t' := hb i (Prod.ext (h1.symm.trans h3)
        (Fin.castSucc_injective _ (h2.symm.trans h4)))
      rw [this]
    · simp only [g] at hxy
      split_ifs at hxy <;> exact absurd hxy (by decide)
    · simp only [g] at hxy
      split_ifs at hxy <;> exact absurd hxy (by decide)
    · have h1 : j.val = j1.val ∨ j.val = j1.val + 1 := by
        rcases h1 with rfl | rfl <;> simp
      have h2 : j.val = j2.val ∨ j.val = j2.val + 1 := by
        rcases h2 with rfl | rfl <;> simp
      have : j1 = j2 := by
        simp only [g] at hxy
        split_ifs at hxy with e1 e2 e2
        · exact Fin.ext (by omega)
        · exact absurd hxy (by decide)
        · exact absurd hxy (by decide)
        · exact Fin.ext (by omega)
      rw [this]

/-! ## Short cycles -/

/-- For the girth bound, count five vertices for each of two coordinates of a triple
inside a nonempty set where each vertex has two distinct neighbours in the set. -/
theorem ten_le_card [DecidableEq T] [DecidableEq V]
    (hb : ∀ i, Function.Injective fun t => (π i t, ι i t)) (Z : Finset (Vtx T V Q))
    (hZ : Z.Nonempty)
    (h2 : ∀ w ∈ Z, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ gad π ι mem w x ∧ gad π ι mem w y) :
    10 ≤ Z.card := by
  have hl : ∀ i t, Vtx.l i t ∉ Z := fun i t h => by
    obtain ⟨x, -, y, -, hne, hx, hy⟩ := h2 _ h
    exact hne ((gad_l hx).trans (gad_l hy).symm)
  have hm : ∀ i v j, Vtx.m i v j ∉ Z := fun i t j h => by
    obtain ⟨x, -, y, -, hne, hx, hy⟩ := h2 _ h
    exact hne ((gad_m hx).trans (gad_m hy).symm)
  have ha : ∀ i t, Vtx.a i t ∈ Z → Vtx.c i t ∈ Z ∧ Vtx.u i (π i t) (ι i t).castSucc ∈ Z := by
    intro i t h
    obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
    rcases gad_a hx with rfl | rfl | ⟨rfl, -⟩
    · exact absurd hxZ (hl _ _)
    · rcases gad_a hy with rfl | rfl | ⟨rfl, -⟩
      · exact absurd hyZ (hl _ _)
      · exact absurd rfl hne
      · exact ⟨hxZ, hyZ⟩
    · rcases gad_a hy with rfl | rfl | ⟨rfl, -⟩
      · exact absurd hyZ (hl _ _)
      · exact ⟨hyZ, hxZ⟩
      · exact absurd rfl hne
  have hk : ∀ i v j, Vtx.k i v j ∈ Z → Vtx.u i v j.castSucc ∈ Z ∧ Vtx.u i v j.succ ∈ Z := by
    intro i v j h
    obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
    rcases gad_k hx with rfl | rfl | rfl
    · exact absurd hxZ (hm _ _ _)
    · rcases gad_k hy with rfl | rfl | rfl
      · exact absurd hyZ (hm _ _ _)
      · exact absurd rfl hne
      · exact ⟨hxZ, hyZ⟩
    · rcases gad_k hy with rfl | rfl | rfl
      · exact absurd hyZ (hm _ _ _)
      · exact ⟨hyZ, hxZ⟩
      · exact absurd rfl hne
  have hc : ∀ i t, Vtx.c i t ∈ Z → i ≠ 1 → Vtx.a i t ∈ Z ∧ Vtx.c 1 t ∈ Z := by
    intro i t h hi
    obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
    rcases gad_c hx with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
    · rcases gad_c hy with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd rfl hne
      · exact absurd h hi
      · exact ⟨hxZ, hyZ⟩
    · exact absurd h hi
    · rcases gad_c hy with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
      · exact ⟨hyZ, hxZ⟩
      · exact absurd h hi
      · exact absurd rfl hne
  -- a copy in `Z` has a connector in `Z`
  have hu : ∀ i v j, Vtx.u i v j ∈ Z → ∃ j' : Fin Q, Vtx.k i v j' ∈ Z ∧
      (j = j'.castSucc ∨ j = j'.succ) := by
    intro i v j h
    obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
    rcases gad_u hx with ⟨t, rfl, -, h1, h2⟩ | ⟨j1, rfl, h1⟩
    · rcases gad_u hy with ⟨t', rfl, -, h3, h4⟩ | ⟨j2, rfl, h2⟩
      · have : t = t' := hb i (Prod.ext (h1.symm.trans h3)
          (Fin.castSucc_injective _ (h2.symm.trans h4)))
        exact absurd (by rw [this]) hne
      · exact ⟨j2, hyZ, h2⟩
    · exact ⟨j1, hxZ, h1⟩
  -- `Z` contains some `c 1 t`
  obtain ⟨t, ht⟩ : ∃ t, Vtx.c 1 t ∈ Z := by
    by_contra hn
    push Not at hn
    have hc' : ∀ i t, Vtx.c i t ∉ Z := fun i t h => by
      by_cases hi : i = 1
      · exact hn t (hi ▸ h)
      · exact hn t (hc i t h hi).2
    have ha' : ∀ i t, Vtx.a i t ∉ Z := fun i t h => hc' i t (ha i t h).1
    have step : ∀ n : ℕ, ∀ i v j, j.val = n → Vtx.u i v j ∉ Z := by
      intro n
      induction n with
      | zero =>
        intro i v j hj h
        obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
        rcases gad_u hx with ⟨t, rfl, -⟩ | ⟨j1, rfl, h1⟩
        · exact ha' _ _ hxZ
        rcases gad_u hy with ⟨t, rfl, -⟩ | ⟨j2, rfl, h2⟩
        · exact ha' _ _ hyZ
        have e1 : j1.val = 0 := by rcases h1 with rfl | rfl <;> simp at hj; exact hj
        have e2 : j2.val = 0 := by rcases h2 with rfl | rfl <;> simp at hj; exact hj
        exact hne (by rw [Fin.ext (e1.trans e2.symm)])
      | succ n ih =>
        intro i v j hj h
        obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ h
        rcases gad_u hx with ⟨t, rfl, -⟩ | ⟨j1, rfl, h1⟩
        · exact ha' _ _ hxZ
        rcases gad_u hy with ⟨t, rfl, -⟩ | ⟨j2, rfl, h2⟩
        · exact ha' _ _ hyZ
        have e1 : j1.val ≠ n := fun e => ih i v _ e (hk _ _ _ hxZ).1
        have e2 : j2.val ≠ n := fun e => ih i v _ e (hk _ _ _ hyZ).1
        have e3 : j1.val = n + 1 := by
          rcases h1 with rfl | rfl
          · exact hj
          · exact absurd (Nat.succ_injective hj) e1
        have e4 : j2.val = n + 1 := by
          rcases h2 with rfl | rfl
          · exact hj
          · exact absurd (Nat.succ_injective hj) e2
        exact hne (by rw [Fin.ext (e3.trans e4.symm)])
    obtain ⟨w, hw⟩ := hZ
    cases w with
    | a i t => exact ha' _ _ hw
    | l i t => exact hl _ _ hw
    | c i t => exact hc' _ _ hw
    | k i v j => exact step _ _ _ _ rfl (hk _ _ _ hw).1
    | m i v j => exact hm _ _ _ hw
    | u i v j => exact step _ _ _ _ rfl hw
  -- two coordinates with an `a` in `Z`
  obtain ⟨i, i', hii, hi, hi'⟩ : ∃ i i', i ≠ i' ∧ Vtx.a i t ∈ Z ∧ Vtx.a i' t ∈ Z := by
    obtain ⟨x, hxZ, y, hyZ, hne, hx, hy⟩ := h2 _ ht
    have key : ∀ x, x ∈ Z → gad π ι mem (.c 1 t) x → ∃ i, Vtx.a i t ∈ Z ∧
        (x = .a 1 t ∧ i = 1 ∨ x = .c i t ∧ i ≠ 1) := by
      intro x hxZ hx
      rcases gad_c hx with rfl | ⟨-, rfl | rfl⟩ | ⟨h, -⟩
      · exact ⟨1, hxZ, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, (hc _ _ hxZ (by decide)).1, Or.inr ⟨rfl, by decide⟩⟩
      · exact ⟨2, (hc _ _ hxZ (by decide)).1, Or.inr ⟨rfl, by decide⟩⟩
      · exact absurd rfl h
    obtain ⟨i, hi, e⟩ := key x hxZ hx
    obtain ⟨i', hi', e'⟩ := key y hyZ hy
    refine ⟨i, i', fun h => hne ?_, hi, hi'⟩
    subst h
    rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases e' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
    · rfl
    · exact absurd e e'
    · exact absurd e' e
    · rfl
  -- five vertices for each of them
  have five : ∀ i, Vtx.a i t ∈ Z → 5 ≤ (Z.filter fun w => crd w = i).card := by
    intro i hi
    obtain ⟨h1, h3⟩ := ha i t hi
    obtain ⟨j, h4, h5⟩ := hu _ _ _ h3
    obtain ⟨h6, h7⟩ := hk _ _ _ h4
    have hs : ({.a i t, .c i t, .k i (π i t) j, .u i (π i t) j.castSucc, .u i (π i t) j.succ} :
        Finset (Vtx T V Q)) ⊆ Z.filter fun w => crd w = i := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by assumption, rfl⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card hs)
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Vtx.u.injEq, true_and]
    intro e
    simpa using congrArg Fin.val e
  have h5 := five i hi
  have h6 := five i' hi'
  have hd : Disjoint (Z.filter fun w => crd w = i) (Z.filter fun w => crd w = i') := by
    rw [Finset.disjoint_filter]
    exact fun w _ e e' => hii (e.symm.trans e')
  have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun w => crd w = i) Z)
    (Finset.filter_subset (fun w => crd w = i') Z))
  rw [Finset.card_union_of_disjoint hd] at this
  omega

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
