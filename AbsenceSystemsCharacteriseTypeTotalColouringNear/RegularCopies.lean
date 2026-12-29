/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCriterion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Regular graphs around a small core

A symmetric relation `E` on a finite set `C`, loops allowed, stands for the bipartite graph with
two copies of `C` as its sides. If all its degrees are at most `k`, it is made `k`-regular,
without new 4-cycles, by copies of a `k`-regular bipartite graph without 4-cycles. This graph has
the vertices `(X, Y)` with `X < k`, `Y < k * k` on each side, and `(X, Y)` is adjacent to `(X',
Y')` if `Y + Y' = X * X'` modulo `k * k`. Every element of `C` has `R ≥ k` copies. In as many of
them as its degree is below `k`, the edge between the two vertices `(0, 0)` is replaced by two
edges to the element. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Regular

/-- The adjacency `Y + Y' = X * X'` modulo `k * k`, for numbers `X, X' < k` and `Y, Y' < k * k`. -/
def Inc (k X Y X' Y' : ℕ) : Prop := Y + Y' = X * X' ∨ Y + Y' = X * X' + k * k

instance (k X Y X' Y' : ℕ) : Decidable (Inc k X Y X' Y') := instDecidableOr

/-- For `X, X' < k` and `Y < k²`, the second coordinate of the neighbour of `(X, Y)` with
first coordinate `X'`. -/
def solve (k X Y X' : ℕ) : ℕ := if Y ≤ X * X' then X * X' - Y else X * X' + k * k - Y

theorem mul_lt {k X X' : ℕ} (h : X < k) (h' : X' < k) : X * X' < k * k :=
  Nat.mul_lt_mul'' h h'

theorem solve_lt {k X Y X' : ℕ} (h : X < k) (h' : X' < k) : solve k X Y X' < k * k := by
  have := mul_lt h h'
  unfold solve; split_ifs <;> omega

theorem inc_iff {k X Y X' Y' : ℕ} (h : X < k) (h' : X' < k) (hY : Y < k * k) (hY' : Y' < k * k) :
    Inc k X Y X' Y' ↔ Y' = solve k X Y X' := by
  have := mul_lt h h'
  unfold solve Inc; split_ifs <;> omega

theorem inc_comm {k X Y X' Y' : ℕ} : Inc k X Y X' Y' ↔ Inc k X' Y' X Y := by
  unfold Inc; rw [Nat.mul_comm X' X, Nat.add_comm Y' Y]

/-- The graph of the copies has no 4-cycle. -/
theorem inc_square {k X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ Y₄ : ℕ} (h1 : X₁ < k) (h2 : X₂ < k) (h3 : X₃ < k)
    (h4 : X₄ < k) (k1 : Y₁ < k * k) (k2 : Y₂ < k * k) (k3 : Y₃ < k * k) (k4 : Y₄ < k * k)
    (a : Inc k X₁ Y₁ X₃ Y₃) (b : Inc k X₁ Y₁ X₄ Y₄) (c : Inc k X₂ Y₂ X₃ Y₃)
    (d : Inc k X₂ Y₂ X₄ Y₄) : (X₁ = X₂ ∧ Y₁ = Y₂) ∨ (X₃ = X₄ ∧ Y₃ = Y₄) := by
  have key : X₁ = X₂ ∨ X₃ = X₄ := by
    have m : ((X₁ : ℤ) - X₂) * ((X₃ : ℤ) - X₄) = 0 := by
      have a1 : |((X₁ : ℤ) - X₂) * ((X₃ : ℤ) - X₄)| < (k : ℤ) * k := by
        rw [abs_mul]
        refine mul_lt_mul'' ?_ ?_ (abs_nonneg _) (abs_nonneg _) <;> rw [abs_lt] <;> omega
      rw [abs_lt] at a1
      have e : ((X₁ : ℤ) - X₂) * ((X₃ : ℤ) - X₄) = X₁ * X₃ - X₁ * X₄ - X₂ * X₃ + X₂ * X₄ := by ring
      rw [e] at a1 ⊢
      unfold Inc at a b c d
      zify at a b c d
      generalize (X₁ : ℤ) * X₃ = p1 at *
      generalize (X₁ : ℤ) * X₄ = p2 at *
      generalize (X₂ : ℤ) * X₃ = p3 at *
      generalize (X₂ : ℤ) * X₄ = p4 at *
      generalize (k : ℤ) * k = P at *
      omega
    rcases mul_eq_zero.1 m with h | h
    · left; omega
    · right; omega
  rcases key with rfl | rfl
  · left
    rw [inc_comm, inc_iff h3 h1 k3 k1] at a
    rw [inc_comm, inc_iff h3 h1 k3 k2] at c
    exact ⟨rfl, a.trans c.symm⟩
  · right
    rw [inc_iff h1 h3 k1 k3] at a
    rw [inc_iff h1 h3 k1 k4] at b
    exact ⟨rfl, a.trans b.symm⟩

variable {C : Type} {R k : ℕ}

/-- The vertices: the elements of `C`, and `R` copies for every element. -/
abbrev Vert (C : Type) (R k : ℕ) : Type := C × Option (Fin R × Fin k × Fin (k * k))

/-- The adjacency between the two sides, both of which are `Vert C R k`. The number `dg c` stands for
the degree of `c`, and the copy `j` of `c` is linked to `c` if `j + dg c < k`. -/
def Rel (E : C → C → Prop) (dg : C → ℕ) : Vert C R k → Vert C R k → Prop
  | (c, none), (c', none) => E c c'
  | (c, none), (c', some (j, X, Y)) => c = c' ∧ (X.val = 0 ∧ Y.val = 0) ∧ j.val + dg c < k
  | (c, some (j, X, Y)), (c', none) => c = c' ∧ (X.val = 0 ∧ Y.val = 0) ∧ j.val + dg c < k
  | (c, some (j, X, Y)), (c', some (j', X', Y')) => c = c' ∧ j = j' ∧
      Inc k X.val Y.val X'.val Y'.val ∧
        ¬ ((X.val = 0 ∧ Y.val = 0) ∧ (X'.val = 0 ∧ Y'.val = 0) ∧ j.val + dg c < k)

variable {E : C → C → Prop} {dg : C → ℕ}

theorem rel_symm (hE : ∀ c c', E c c' → E c' c) (u w : Vert C R k) (h : Rel E dg u w) :
    Rel E dg w u := by
  obtain ⟨c, _ | ⟨j, X, Y⟩⟩ := u <;> obtain ⟨c', _ | ⟨j', X', Y'⟩⟩ := w
  · exact hE _ _ h
  · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  · obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨rfl, rfl, inc_comm.1 h1, fun h => h2 ⟨h.2.1, h.1, h.2.2⟩⟩

theorem card_link {d : ℕ} (hd : d ≤ k) (hR : k ≤ R) :
    (Finset.univ.filter fun j : Fin R => j.val + d < k).card = k - d := by
  rw [← Finset.card_map Fin.valEmbedding, ← Finset.card_range (k - d)]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨j, h, rfl⟩; omega
  · exact fun h => ⟨⟨i, by omega⟩, by change i + d < k; omega, rfl⟩

open Classical in
/-- Every vertex has degree `k`. -/
theorem card_rel [Fintype C] (hdg : ∀ c, (Finset.univ.filter fun c' => E c c').card = dg c)
    (hk : ∀ c, dg c ≤ k) (hR : k ≤ R) (u : Vert C R k) :
    (Finset.univ.filter fun w => Rel E dg u w).card = k := by
  obtain ⟨c, _ | ⟨j, X, Y⟩⟩ := u
  · have hk0 : ∀ j : Fin R, j.val + dg c < k → 0 < k := fun j h => by omega
    by_cases h0 : k = 0
    · have h1 := hk c
      rw [h0, Nat.le_zero, ← hdg, Finset.card_eq_zero] at h1
      refine (Finset.card_eq_zero.2 ?_).trans h0.symm
      rw [Finset.filter_eq_empty_iff] at h1 ⊢
      rintro ⟨c', _ | ⟨j, X, Y⟩⟩ - h
      · exact h1 (Finset.mem_univ c') h
      · have := X.2; omega
    let z : Fin k × Fin (k * k) := (⟨0, by omega⟩, ⟨0, by positivity⟩)
    let i1 : C → Vert C R k := fun c' => (c', none)
    let i2 : Fin R → Vert C R k := fun j => (c, some (j, z))
    have : (Finset.univ.filter fun w => Rel E dg ((c, none) : Vert C R k) w) =
        (Finset.univ.filter fun c' => E c c').image i1 ∪
          (Finset.univ.filter fun j : Fin R => j.val + dg c < k).image i2 := by
      ext ⟨c', _ | ⟨j, X, Y⟩⟩
      · simp [i1, i2, Rel]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rel, Finset.mem_union,
          Finset.mem_image, i1, i2, z, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
          false_or, Option.some.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨rfl, ⟨h1, h2⟩, h3⟩
          exact ⟨j, h3, rfl, rfl, h1.symm, h2.symm⟩
        · rintro ⟨j', h, rfl, h1, h2, h3⟩
          rw [h1] at h
          exact ⟨rfl, ⟨h2.symm, h3.symm⟩, h⟩
    rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective, hdg,
      Finset.card_image_of_injective, card_link (hk c) hR]
    · have := hk c; omega
    · intro a b h; simpa [i2] using h
    · intro a b h; simpa [i1] using h
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, not_exists, not_and, i1, i2]
      rintro _ ⟨a, -, rfl⟩ b - h
      simp at h
  · let att : Prop := (X.val = 0 ∧ Y.val = 0) ∧ j.val + dg c < k
    let g : Fin k → Vert C R k := fun X' => if att ∧ X'.val = 0 then (c, none) else
      (c, some (j, X', ⟨solve k X Y X', solve_lt X.2 X'.2⟩))
    have hs0 : X.val = 0 → Y.val = 0 → ∀ X', solve k X Y X' = 0 := fun h1 h2 X' => by
      simp [solve, h1, h2]
    have : (Finset.univ.filter fun w => Rel E dg ((c, some (j, X, Y)) : Vert C R k) w) =
        Finset.univ.image g := by
      ext ⟨c', _ | ⟨j', X', Y'⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Rel, Finset.mem_image, Finset.mem_univ, true_and, g]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨⟨0, X.pos⟩, by rw [ite_eq_left ⟨h, rfl⟩]⟩
        · rintro ⟨X', h⟩
          split_ifs at h with h'
          · simp only [Prod.mk.injEq, and_true] at h; exact ⟨h, h'.1⟩
          · simp at h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Rel, Finset.mem_image, Finset.mem_univ, true_and, g, inc_iff X.2 X'.2 Y.2 Y'.2]
        constructor
        · rintro ⟨rfl, rfl, h1, h2⟩
          refine ⟨X', ?_⟩
          rw [ite_eq_right]
          · simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff]; exact h1.symm
          · rintro ⟨⟨h3, h4⟩, h5⟩
            exact h2 ⟨h3, ⟨h5, h1.trans (hs0 h3.1 h3.2 _)⟩, h4⟩
        · rintro ⟨X'', h⟩
          split_ifs at h with h'
          · simp at h
          · simp only [Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨rfl, rfl, rfl, fun h => h' ⟨⟨h.1, h.2.2⟩, h.2.1.1⟩⟩
    rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b h
    simp only [g] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (h1.2.trans h2.2.symm)
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h; exact h.1

/-- All 4-cycles lie in the core. -/
theorem rel_square (hE : ∀ c c', E c c' → E c' c) {u u' w w' : Vert C R k} (hu : u ≠ u')
    (hw : w ≠ w') (a : Rel E dg u w) (b : Rel E dg u w') (c : Rel E dg u' w)
    (d : Rel E dg u' w') : u.2 = none ∧ u'.2 = none ∧ w.2 = none ∧ w'.2 = none := by
  -- an element of the core next to a vertex of a copy
  have key : ∀ (c₁ : C) (g u' w' : Vert C R k), g.2 ≠ none → (c₁, none) ≠ u' → g ≠ w' →
      Rel E dg (c₁, none) g → Rel E dg (c₁, none) w' → Rel E dg u' g → Rel E dg u' w' → False := by
    rintro c₁ ⟨c₂, _ | ⟨j, X, Y⟩⟩ ⟨c₃, _ | ⟨j3, X3, Y3⟩⟩ ⟨c₄, _ | ⟨j4, X4, Y4⟩⟩ h1 h2 h3 h4 h5 h6 h7
    · exact h1 rfl
    · exact h1 rfl
    · exact h1 rfl
    · exact h1 rfl
    · exact h2 (by rw [h4.1, h6.1])
    · exact h2 (by rw [h4.1, h6.1])
    · obtain ⟨rfl, g1, g2⟩ := h4
      obtain ⟨rfl, rfl, g3, g4⟩ := h6
      obtain ⟨rfl, g5, g6⟩ := h7
      exact g4 ⟨g5, g1, g6⟩
    · obtain ⟨rfl, g1, g2⟩ := h4
      obtain ⟨rfl, rfl, g3, g4⟩ := h6
      obtain ⟨rfl, rfl, g5, g6⟩ := h7
      obtain ⟨-, g7, g8⟩ := h5
      exact h3 (by
        simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff]
        exact ⟨g1.1.trans g7.1.symm, g1.2.trans g7.2.symm⟩)
  have cop : ∀ u w : Vert C R k, u.2 ≠ none → w.2 ≠ none → Rel E dg u w →
      ∃ (c : C) (j : Fin R) (X X' : Fin k) (Y Y' : Fin (k * k)), u = (c, some (j, X, Y)) ∧
        w = (c, some (j, X', Y')) ∧ Inc k X Y X' Y' := by
    rintro ⟨c₁, _ | ⟨j, X, Y⟩⟩ ⟨c₂, _ | ⟨j', X', Y'⟩⟩ h1 h2 h
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact absurd rfl h2
    · obtain ⟨rfl, rfl, h, -⟩ := h
      exact ⟨c₁, j, X, X', Y, Y', rfl, rfl, h⟩
  have eq : ∀ u : Vert C R k, u.2 = none → u = (u.1, none) := fun u h => Prod.ext rfl h
  have s := @rel_symm C R k E dg hE
  by_cases hu0 : u.2 = none
  · rw [eq u hu0] at a b hu
    have h1 : w.2 = none := by
      by_contra h; exact key _ w u' w' h hu hw a b c d
    have h2 : w'.2 = none := by
      by_contra h; exact key _ w' u' w h hu hw.symm b a d c
    refine ⟨hu0, ?_, h1, h2⟩
    rw [eq w h1] at a c hw
    by_contra h; exact key _ u' w' _ h hw hu.symm (s _ _ c) (s _ _ a) (s _ _ d) (s _ _ b)
  · by_cases hw0 : w.2 = none
    · rw [eq w hw0] at a c hw
      exact absurd (s _ _ a) fun h => key _ u w' u' hu0 hw hu h (s _ _ c) (s _ _ b) (s _ _ d)
    · by_cases hw0' : w'.2 = none
      · rw [eq w' hw0'] at b d hw
        exact absurd (s _ _ b) fun h =>
          key _ u w u' hu0 hw.symm hu h (s _ _ d) (s _ _ a) (s _ _ c)
      · by_cases hu0' : u'.2 = none
        · rw [eq u' hu0'] at c d hu
          exact absurd c fun h => key _ w u w' hw0 hu.symm hw h d a b
        · exfalso
          obtain ⟨c₁, j, X1, X3, Y1, Y3, rfl, rfl, i1⟩ := cop _ _ hu0 hw0 a
          obtain ⟨c₂, j2, X2, X3', Y2, Y3', rfl, e2, i2⟩ := cop _ _ hu0' hw0 c
          obtain ⟨c₃, j3, X1', X4, Y1', Y4, e3, rfl, i3⟩ := cop _ _ hu0 hw0' b
          obtain ⟨c₄, j4, X2', X4', Y2', Y4', e4, e5, i4⟩ := cop _ _ hu0' hw0' d
          simp only [Prod.mk.injEq, Option.some.injEq] at e2 e3 e4 e5
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e4
          obtain ⟨-, -, rfl, rfl⟩ := e5
          rcases inc_square X1.2 X2.2 X3.2 X4.2 Y1.2 Y2.2 Y3.2 Y4.2 i1 i3 i2 i4 with h | h
          · exact hu (by
              simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff]; exact h)
          · exact hw (by
              simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff]; exact h)

/-! ## Perfect matchings of the copies -/

/-- An involution of a copy that sends every vertex to a neighbour, and moves `(0, 0)` if `k ≥ 2`. -/
def flipCopy [NeZero k] (p : Fin k × Fin (k * k)) : Fin k × Fin (k * k) :=
  (Equiv.swap (0 : Fin k) 1 p.1,
    ⟨solve k p.1 p.2 (Equiv.swap (0 : Fin k) 1 p.1), solve_lt p.1.2 (Fin.is_lt _)⟩)

theorem flipCopy_inc [NeZero k] (p : Fin k × Fin (k * k)) :
    Inc k p.1 p.2 (flipCopy p).1 (flipCopy p).2 :=
  (inc_iff p.1.2 (Fin.is_lt _) p.2.2 (Fin.is_lt _)).2 rfl

theorem flipCopy_flipCopy [NeZero k] (p : Fin k × Fin (k * k)) : flipCopy (flipCopy p) = p := by
  have h1 : (flipCopy (flipCopy p)).1 = p.1 := Equiv.swap_apply_self _ _ _
  have h2 := flipCopy_inc p
  have h3 := flipCopy_inc (flipCopy p)
  rw [h1, inc_iff (Fin.is_lt _) p.1.2 (Fin.is_lt _) (Fin.is_lt _)] at h3
  rw [inc_comm, inc_iff (Fin.is_lt _) p.1.2 (Fin.is_lt _) p.2.2] at h2
  exact Prod.ext h1 (Fin.ext (h3.trans h2.symm))

theorem flipCopy_ne [NeZero k] (hk : 2 ≤ k) (p : Fin k × Fin (k * k)) (h : p.1.val = 0) :
    (flipCopy p).1.val ≠ 0 := by
  have h0 : p.1 = 0 := Fin.ext (by simpa using h)
  change (Equiv.swap (0 : Fin k) 1 p.1).val ≠ 0
  rw [h0, Equiv.swap_apply_left]
  change 1 % k ≠ 0
  rw [Nat.mod_eq_of_lt (by omega)]
  exact one_ne_zero

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
