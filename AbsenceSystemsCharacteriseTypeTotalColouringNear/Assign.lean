/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-! # Largest assignments with capacities

A partial assignment sends elements of `X` to neighbours in `Y`, and `y` receives at most `κ y`
elements. A largest assignment comes with the set of the elements that alternating paths reach from
the unassigned ones. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

/-- The number of elements that `φ` assigns to `y`. -/
def load (φ : X → Option Y) (y : Y) : ℕ := (Finset.univ.filter fun x => φ x = some y).card

theorem load_update_some {φ : X → Option Y} {x : X} (h : φ x = none) (y y' : Y) :
    load (update φ x (some y)) y' = load φ y' + if y' = y then 1 else 0 := by
  unfold load
  by_cases hy : y' = y
  · subst hy
    rw [ite_eq_left rfl, ← Finset.card_insert_of_notMem (a := x) (by simp [h])]
    congr 1
    ext z
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz]
  · rw [ite_eq_right hy, add_zero]
    congr 1
    ext z
    by_cases hz : z = x
    · subst hz; simp [h, Ne.symm hy]
    · simp [hz]

theorem load_update_none {φ : X → Option Y} {x : X} {y : Y} (h : φ x = some y) (y' : Y) :
    load (update φ x none) y' + (if y' = y then 1 else 0) = load φ y' := by
  have := load_update_some (φ := update φ x none) (x := x) (by simp) y y'
  rw [← this, update_idem, ← h, update_eq_self]

/-- The elements that are reached from the unassigned ones by at most `n` steps, where one step goes
from `x` to an element that is assigned to a neighbour of `x`. -/
def layer (E : X → Y → Prop) (φ : X → Option Y) : ℕ → Set X
  | 0 => {x | φ x = none}
  | n + 1 => layer E φ n ∪ {x | ∃ x' ∈ layer E φ n, ∃ y, E x' y ∧ φ x = some y}

variable {E : X → Y → Prop}

/-- Along an alternating path a reached element can be made unassigned without a change of the
loads. -/
theorem exists_shift (φ : X → Option Y) (hφ : ∀ x y, φ x = some y → E x y) (n : ℕ) :
    ∀ x ∈ layer E φ n, ∃ φ' : X → Option Y, (∀ x y, φ' x = some y → E x y) ∧
      (∀ y, load φ' y = load φ y) ∧ φ' x = none ∧ ∀ z, z ∉ layer E φ n → φ' z = φ z := by
  induction n with
  | zero => exact fun x hx => ⟨φ, hφ, fun _ => rfl, hx, fun _ _ => rfl⟩
  | succ n ih =>
    intro x hx
    by_cases hx0 : x ∈ layer E φ n
    · obtain ⟨φ', h1, h2, h3, h4⟩ := ih x hx0
      exact ⟨φ', h1, h2, h3, fun z hz => h4 z fun h => hz (Or.inl h)⟩
    · obtain ⟨x', hx', y, hE, hy⟩ := hx.resolve_left hx0
      obtain ⟨φ', h1, h2, h3, h4⟩ := ih x' hx'
      have hne : x ≠ x' := fun h => hx0 (h ▸ hx')
      have h5 : φ' x = some y := (h4 x hx0).trans hy
      refine ⟨update (update φ' x' (some y)) x none, ?_, ?_, by simp, ?_⟩
      · intro z y' hz
        by_cases e : z = x
        · subst e; simp at hz
        · rw [update_of_ne e] at hz
          by_cases e' : z = x'
          · subst e'
            rw [update_self] at hz
            cases hz
            exact hE
          · rw [update_of_ne e'] at hz
            exact h1 z y' hz
      · intro y'
        have k1 := load_update_none (φ := update φ' x' (some y)) (x := x) (y := y)
          (by rw [update_of_ne hne]; exact h5) y'
        rw [load_update_some h3, h2] at k1
        exact Nat.add_right_cancel k1
      · intro z hz
        have hz1 : z ≠ x := fun h => hz (h ▸ hx)
        have hz2 : z ≠ x' := fun h => hz (Or.inl (h ▸ hx'))
        rw [update_of_ne hz1, update_of_ne hz2]
        exact h4 z fun h => hz (Or.inl h)

/-- An assignment `φ₀` can be augmented to a largest one, without lowering any load. The set `S`
contains the unassigned elements, its neighbours are filled up to their capacity from inside `S`, and
`S` is the least set that is closed in this way. -/
theorem exists_max_assignment [Fintype Y] (κ : Y → ℕ) (φ₀ : X → Option Y)
    (h₀ : ∀ x y, φ₀ x = some y → E x y) (hκ : ∀ y, load φ₀ y ≤ κ y) :
    ∃ (φ : X → Option Y) (S : Set X), (∀ x y, φ x = some y → E x y) ∧ (∀ y, load φ y ≤ κ y) ∧
      (∀ y, load φ₀ y ≤ load φ y) ∧ (∀ x, φ x = none → x ∈ S) ∧
      (∀ x ∈ S, ∀ y, E x y → load φ y = κ y ∧ ∀ x', φ x' = some y → x' ∈ S) ∧
      ∀ S' : Set X, (∀ x, φ x = none → x ∈ S') →
        (∀ x ∈ S', ∀ y, E x y → ∀ x', φ x' = some y → x' ∈ S') → S ⊆ S' := by
  classical
  let good : Finset (X → Option Y) := Finset.univ.filter fun φ =>
    (∀ x y, φ x = some y → E x y) ∧ (∀ y, load φ y ≤ κ y) ∧ ∀ y, load φ₀ y ≤ load φ y
  obtain ⟨φ, hφ, hmax⟩ := good.exists_max_image (fun φ => ∑ y, load φ y)
    ⟨φ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀, hκ, fun _ => le_rfl⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hφ
  refine ⟨φ, {x | ∃ n, x ∈ layer E φ n}, h1, h2, h3, fun x hx => ⟨0, hx⟩, ?_, ?_⟩
  · rintro x ⟨n, hx⟩ y hE
    refine ⟨?_, fun x' hx' => ⟨n + 1, Or.inr ⟨x, hx, y, hE, hx'⟩⟩⟩
    by_contra hne
    obtain ⟨φ', k1, k2, k3, -⟩ := exists_shift φ h1 n x hx
    have hl := load_update_some k3 y
    have hmem : update φ' x (some y) ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun y' => ?_, fun y' => ?_⟩
      · intro z y' hz
        by_cases e : z = x
        · subst e
          rw [update_self] at hz
          cases hz
          exact hE
        · rw [update_of_ne e] at hz
          exact k1 z y' hz
      · rw [hl, k2]
        have := h2 y'
        split_ifs with e
        · subst e; omega
        · omega
      · rw [hl, k2]
        exact (h3 y').trans (Nat.le_add_right _ _)
    have h4 := hmax _ hmem
    simp only [hl, k2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h4
    omega
  · rintro S' hS1 hS2 x ⟨n, hx⟩
    induction n generalizing x with
    | zero => exact hS1 x hx
    | succ n ih =>
      rcases hx with hx | ⟨x', hx', y, hE, hy⟩
      · exact ih hx
      · exact hS2 x' (ih hx') y hE x hy

omit [DecidableEq X] in
/-- The number of the unassigned elements and the loads add up to the size of `X`. -/
theorem card_none_add_sum_load [Fintype Y] (φ : X → Option Y) :
    (Finset.univ.filter fun x => φ x = none).card + ∑ y, load φ y = Fintype.card X := by
  have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  rw [Fintype.sum_option] at this
  exact this.symm

omit [DecidableEq X] in
/-- The analogue of `card_none_add_sum_load` for a set `S` as in `exists_max_assignment`. -/
theorem card_closed [Fintype Y] (φ : X → Option Y) (S : Finset X) (W : Finset Y)
    (h0 : ∀ x, φ x = none → x ∈ S) (h1 : ∀ x ∈ S, ∀ y, φ x = some y → y ∈ W)
    (h2 : ∀ y ∈ W, ∀ x, φ x = some y → x ∈ S) :
    S.card = (Finset.univ.filter fun x => φ x = none).card + ∑ y ∈ W, load φ y := by
  have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := S) (t := insert none (W.map .some)) ?_
  · rw [this, Finset.sum_insert (by simp), Finset.sum_map]
    congr 1
    · congr 1
      ext x
      simpa using h0 x
    · refine Finset.sum_congr rfl fun y hy => ?_
      unfold load
      congr 1
      ext x
      simpa using h2 y hy x
  · intro x hx
    cases h : φ x with
    | none => simp
    | some y => simpa using h1 x hx y h

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
