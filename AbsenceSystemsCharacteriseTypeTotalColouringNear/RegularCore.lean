/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # The core of the reduction from three-dimensional matching

For a set of triples `t` over `Fin q` the core has four vertices `s t i`, which form a square, and
eight vertices `p t i b`. An element with the coordinate `i` equal to `x` has the vertex `v i x`,
where the third coordinate is used twice, for `i = 2` and `i = 3`. If the triple `t` is given, then
`s t i`, `v i x`, `p t i 0` and `p t i 1` form a square for the coordinate `x` of `t`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Regular

/-- A triple. -/
abbrev Tri (q : ℕ) : Type := Fin q × Fin q × Fin q

/-- The coordinate `i` of a triple, where `i = 3` stands for the third coordinate again. -/
def coord {q : ℕ} (t : Tri q) (i : Fin 4) : Fin q :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

/-- The vertices of the core. -/
inductive Core (q : ℕ) : Type
  | s (t : Tri q) (i : Fin 4)
  | v (i : Fin 4) (x : Fin q)
  | p (t : Tri q) (i : Fin 4) (b : Fin 2)
  | d
  deriving DecidableEq

/-- The core as a sum of products. -/
def coreEquiv (q : ℕ) :
    Core q ≃ (Tri q × Fin 4) ⊕ (Fin 4 × Fin q) ⊕ (Tri q × Fin 4 × Fin 2) ⊕ Unit where
  toFun
    | .s t i => .inl (t, i)
    | .v i x => .inr (.inl (i, x))
    | .p t i b => .inr (.inr (.inl (t, i, b)))
    | .d => .inr (.inr (.inr ()))
  invFun
    | .inl (t, i) => .s t i
    | .inr (.inl (i, x)) => .v i x
    | .inr (.inr (.inl (t, i, b))) => .p t i b
    | .inr (.inr (.inr ())) => .d
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _) <;> rfl

instance (q : ℕ) : Fintype (Core q) := Fintype.ofEquiv _ (coreEquiv q).symm

/-- The adjacency of the core. The vertices `p t i b` and `d` have loops. -/
def Adj {q : ℕ} (mem : Tri q → Prop) : Core q → Core q → Prop
  | .s t i, .s t' j => t = t' ∧ (i.val + j.val) % 2 = 1
  | .s t i, .p t' j _ => t = t' ∧ i = j
  | .p t i _, .s t' j => t = t' ∧ i = j
  | .p t i b, .p t' j b' => t = t' ∧ i = j ∧ b = b'
  | .p t i _, .v j x => i = j ∧ mem t ∧ x = coord t i
  | .v j x, .p t i _ => i = j ∧ mem t ∧ x = coord t i
  | .d, .d => True
  | _, _ => False

variable {q : ℕ} {mem : Tri q → Prop}

theorem adj_symm (c c' : Core q) (h : Adj mem c c') : Adj mem c' c := by
  cases c <;> cases c' <;> simp only [Adj] at h ⊢
  · exact ⟨h.1.symm, by omega⟩
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact h
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The degree of the regular graph. -/
def degK (q : ℕ) : ℕ := 2 * (q * q * q) + 6 * q + 1

theorem ncard_adj_le (c : Core q) : {c' | Adj mem c c'}.ncard ≤ degK q := by
  classical
  have key : ∀ {ι : Type} [Fintype ι] (g : ι → Core q), (∀ c', Adj mem c c' → ∃ i, g i = c') →
      {c' | Adj mem c c'}.ncard ≤ Fintype.card ι := by
    intro ι _ g hg
    refine (Set.ncard_le_ncard (t := (Finset.univ.image g : Finset (Core q)))
      (fun c' h => by simpa using hg c' h) (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le
  unfold degK
  cases c with
  | s t i =>
    have hq := t.1.pos
    refine (key (ι := Fin 4 ⊕ Fin 2) (Sum.elim (.s t) (.p t i)) ?_).trans (by simp; omega)
    rintro (⟨t', j⟩ | _ | ⟨t', j, b⟩ | _) h <;> simp only [Adj] at h
    · exact ⟨.inl j, by rw [h.1]; rfl⟩
    · exact ⟨.inr b, by rw [h.1, h.2]; rfl⟩
  | v i x =>
    refine (key (ι := Tri q × Fin 2) (fun y => .p y.1 i y.2) ?_).trans (by simp; ring_nf; omega)
    rintro (_ | _ | ⟨t', j, b⟩ | _) h <;> simp only [Adj] at h
    exact ⟨(t', b), by rw [h.1]⟩
  | p t i b =>
    have hq := t.1.pos
    refine (key (ι := Fin 3) (fun y => if y = 0 then .s t i else if y = 1 then .p t i b else
      .v i (coord t i)) ?_).trans (by simp; omega)
    rintro (⟨t', j⟩ | ⟨j, x⟩ | ⟨t', j, b'⟩ | _) h <;> simp only [Adj] at h
    · exact ⟨0, by rw [h.1, h.2]; rfl⟩
    · exact ⟨2, by rw [← h.1, h.2.2]; rfl⟩
    · exact ⟨1, by rw [h.1, h.2.1, h.2.2]; rfl⟩
  | d =>
    refine (key (ι := Unit) (fun _ => .d) ?_).trans (by simp)
    rintro (_ | _ | _ | _) h <;> simp only [Adj] at h
    exact ⟨(), rfl⟩

/-! ## The 4-cycles of the core -/

/-- The squares through `v i x`. -/
theorem square_v {i : Fin 4} {x : Fin q} {a b b' : Core q} (ha : a ≠ .v i x) (hb : b ≠ b')
    (h1 : Adj mem (.v i x) b) (h2 : Adj mem (.v i x) b') (h3 : Adj mem a b) (h4 : Adj mem a b') :
    ∃ t, mem t ∧ coord t i = x ∧ a = .s t i := by
  cases b <;> simp only [Adj] at h1
  cases b' <;> simp only [Adj] at h2
  rename_i t j b t' j' b'
  obtain ⟨rfl, m1, rfl⟩ := h1
  obtain ⟨rfl, m2, e⟩ := h2
  cases a <;> simp only [Adj] at h3 h4
  · obtain ⟨rfl, rfl⟩ := h3
    exact ⟨_, m1, rfl, rfl⟩
  · obtain ⟨rfl, -, h⟩ := h3
    exact absurd (by rw [h]) ha
  · obtain ⟨rfl, rfl, rfl⟩ := h3
    obtain ⟨rfl, -, rfl⟩ := h4
    exact absurd rfl hb

/-- The squares through `s t i`. -/
theorem square_s {t : Tri q} {i : Fin 4} {a b b' : Core q} (ha : a ≠ .s t i) (hb : b ≠ b')
    (h1 : Adj mem (.s t i) b) (h2 : Adj mem (.s t i) b') (h3 : Adj mem a b) (h4 : Adj mem a b') :
    (mem t ∧ a = .v i (coord t i)) ∨ ((∃ j, a = .s t j) ∧ ∃ j j', b = .s t j ∧ b' = .s t j' ∧
      (i.val + j.val) % 2 = 1 ∧ (i.val + j'.val) % 2 = 1) := by
  cases b <;> simp only [Adj] at h1 <;> cases b' <;> simp only [Adj] at h2
  · obtain ⟨rfl, k1⟩ := h1
    obtain ⟨rfl, k2⟩ := h2
    cases a <;> simp only [Adj] at h3 h4
    · obtain ⟨rfl, -⟩ := h3
      exact Or.inr ⟨⟨_, rfl⟩, _, _, rfl, rfl, k1, k2⟩
    · obtain ⟨rfl, rfl⟩ := h3
      exact absurd (by rw [h4.2]) hb
  · obtain ⟨rfl, k1⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    cases a <;> simp only [Adj] at h3 h4
    · obtain ⟨rfl, rfl⟩ := h4
      exact absurd rfl ha
    · obtain ⟨-, rfl, -⟩ := h4
      obtain ⟨-, rfl⟩ := h3
      omega
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, k1⟩ := h2
    cases a <;> simp only [Adj] at h3 h4
    · obtain ⟨rfl, rfl⟩ := h3
      exact absurd rfl ha
    · obtain ⟨-, rfl, -⟩ := h3
      obtain ⟨-, rfl⟩ := h4
      omega
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    cases a <;> simp only [Adj] at h3 h4
    · obtain ⟨rfl, rfl⟩ := h3
      exact absurd rfl ha
    · obtain ⟨rfl, m, rfl⟩ := h3
      exact Or.inl ⟨m, rfl⟩
    · obtain ⟨-, -, rfl⟩ := h3
      obtain ⟨-, -, rfl⟩ := h4
      exact absurd rfl hb

/-- The squares through `p t i b`. -/
theorem square_p {t : Tri q} {i : Fin 4} {e : Fin 2} {a b b' : Core q} (ha : a ≠ .p t i e)
    (hb : b ≠ b') (h1 : Adj mem (.p t i e) b) (h2 : Adj mem (.p t i e) b') (h3 : Adj mem a b)
    (h4 : Adj mem a b') : a = .p t i (e + 1) ∧
      ((b = .s t i ∧ b' = .v i (coord t i)) ∨ (b = .v i (coord t i) ∧ b' = .s t i)) := by
  have hf : ∀ e e' : Fin 2, e' ≠ e → e' = e + 1 := by decide
  cases b with
  | d => exact h1.elim
  | s t1 i1 =>
    obtain ⟨rfl, rfl⟩ := h1
    cases b' with
    | d => exact h2.elim
    | s t2 i2 => obtain ⟨rfl, rfl⟩ := h2; exact absurd rfl hb
    | v i2 x2 =>
      obtain ⟨rfl, m, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨congrArg _ (hf e _ fun h => ha (congrArg _ h)), Or.inl ⟨rfl, rfl⟩⟩
    | p t2 i2 b2 =>
      obtain ⟨rfl, rfl, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      · obtain ⟨-, rfl⟩ := h4; omega
      · obtain ⟨rfl, rfl, rfl⟩ := h4; exact absurd rfl ha
  | v i1 x1 =>
    obtain ⟨rfl, m, rfl⟩ := h1
    cases b' with
    | d => exact h2.elim
    | v i2 x2 => obtain ⟨rfl, -, rfl⟩ := h2; exact absurd rfl hb
    | s t2 i2 =>
      obtain ⟨rfl, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨congrArg _ (hf e _ fun h => ha (congrArg _ h)), Or.inr ⟨rfl, rfl⟩⟩
    | p t2 i2 b2 =>
      obtain ⟨rfl, rfl, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      obtain ⟨rfl, rfl, rfl⟩ := h4; exact absurd rfl ha
  | p t1 i1 b1 =>
    obtain ⟨rfl, rfl, rfl⟩ := h1
    cases b' with
    | d => exact h2.elim
    | s t2 i2 =>
      obtain ⟨rfl, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      · obtain ⟨-, rfl⟩ := h3; omega
      · obtain ⟨rfl, rfl, rfl⟩ := h3; exact absurd rfl ha
    | v i2 x2 =>
      obtain ⟨rfl, m, rfl⟩ := h2
      cases a <;> simp only [Adj] at h3 h4
      obtain ⟨rfl, rfl, rfl⟩ := h3; exact absurd rfl ha
    | p t2 i2 b2 => obtain ⟨rfl, rfl, rfl⟩ := h2; exact absurd rfl hb

/-- The weights: every square has total weight at least 4. -/
def wt : Core q → ℕ
  | .s _ _ => 1
  | .v _ _ => 3
  | _ => 0

theorem square_wt {a a' b b' : Core q} (ha : a ≠ a') (hb : b ≠ b') (h1 : Adj mem a b)
    (h2 : Adj mem a b') (h3 : Adj mem a' b) (h4 : Adj mem a' b') :
    4 ≤ wt a + wt a' + (wt b + wt b') := by
  cases a with
  | s t i =>
    rcases square_s ha.symm hb h1 h2 h3 h4 with ⟨-, rfl⟩ | ⟨⟨j, rfl⟩, j1, j2, rfl, rfl, -⟩
    · simp only [wt]; omega
    · simp only [wt]; omega
  | v i x =>
    obtain ⟨t, -, -, rfl⟩ := square_v ha.symm hb h1 h2 h3 h4
    simp only [wt]; omega
  | p t i e =>
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := square_p ha.symm hb h1 h2 h3 h4 <;> simp only [wt] <;>
      omega
  | d =>
    cases b <;> simp only [Adj] at h1
    cases b' <;> simp only [Adj] at h2
    exact absurd rfl hb

/-- Two distinct vertices of the core have at most two common neighbours. -/
theorem no_third {a a' b b' b'' : Core q} (ha : a ≠ a') (hb : b ≠ b') (hb1 : b ≠ b'')
    (hb2 : b' ≠ b'') (h1 : Adj mem a b) (h2 : Adj mem a b') (h3 : Adj mem a' b)
    (h4 : Adj mem a' b') (h5 : Adj mem a b'') (h6 : Adj mem a' b'') : False := by
  cases a with
  | s t i =>
    rcases square_s ha.symm hb h1 h2 h3 h4 with ⟨-, rfl⟩ | ⟨⟨j, rfl⟩, j1, j2, rfl, rfl, k1, k2⟩
    · have key : ∀ b, Adj mem (.s t i) b → Adj mem (.v i (coord t i)) b → ∃ e, b = .p t i e := by
        intro b h h'
        cases b <;> simp only [Adj] at h h'
        exact ⟨_, by rw [h.1, h.2]⟩
      obtain ⟨e, rfl⟩ := key b h1 h3
      obtain ⟨e', rfl⟩ := key b' h2 h4
      obtain ⟨e'', rfl⟩ := key b'' h5 h6
      have : ∀ e e' e'' : Fin 2, e = e' ∨ e = e'' ∨ e' = e'' := by decide
      rcases this e e' e'' with rfl | rfl | rfl
      exacts [hb rfl, hb1 rfl, hb2 rfl]
    · rcases square_s ha.symm hb1 h1 h5 h3 h6 with ⟨-, h⟩ | ⟨-, l1, l2, h, rfl, k3, k4⟩
      · cases h
      · have n1 : j1 ≠ j2 := fun h => hb (by rw [h])
        have n2 : j1 ≠ l2 := fun h => hb1 (by rw [h])
        have n3 : j2 ≠ l2 := fun h => hb2 (by rw [h])
        omega
  | v i x =>
    obtain ⟨t, -, rfl, rfl⟩ := square_v ha.symm hb h1 h2 h3 h4
    have key : ∀ b, Adj mem (.s t i) b → Adj mem (.v i (coord t i)) b → ∃ e, b = .p t i e := by
      intro b h h'
      cases b <;> simp only [Adj] at h h'
      exact ⟨_, by rw [h.1, h.2]⟩
    obtain ⟨e, rfl⟩ := key b h3 h1
    obtain ⟨e', rfl⟩ := key b' h4 h2
    obtain ⟨e'', rfl⟩ := key b'' h6 h5
    have : ∀ e e' e'' : Fin 2, e = e' ∨ e = e'' ∨ e' = e'' := by decide
    rcases this e e' e'' with rfl | rfl | rfl
    exacts [hb rfl, hb1 rfl, hb2 rfl]
  | p t i e =>
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := square_p ha.symm hb h1 h2 h3 h4
    · obtain ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := square_p ha.symm hb1 h1 h5 h3 h6
      · exact hb2 rfl
      · cases h
    · obtain ⟨-, ⟨h, -⟩ | ⟨-, rfl⟩⟩ := square_p ha.symm hb1 h1 h5 h3 h6
      · cases h
      · exact hb2 rfl
  | d =>
    cases b <;> simp only [Adj] at h1
    cases b' <;> simp only [Adj] at h2
    exact absurd rfl hb

theorem sum_core {M : Type*} [AddCommMonoid M] (g : Core q → M) : ∑ c, g c =
    ∑ t, ∑ i, g (.s t i) + (∑ i, ∑ x, g (.v i x) + (∑ t, ∑ i, ∑ b, g (.p t i b) + g .d)) := by
  rw [← (coreEquiv q).symm.sum_comp g]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem sum_wt : ∑ c : Core q, wt c = 4 * (q * q * q) + 12 * q := by
  rw [sum_core]
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem card_core : Fintype.card (Core q) = 12 * (q * q * q) + 4 * q + 1 := by
  rw [Fintype.card_eq_sum_ones, sum_core]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
