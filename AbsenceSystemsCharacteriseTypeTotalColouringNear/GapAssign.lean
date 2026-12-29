/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Assign
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! # Assignments with two elements per receiver in the proof of (4a)

A largest matching of the bipartite complement is enlarged to an assignment in which a receiver gets
at most two elements. The number `α` of the elements left over is bounded by a count of the edges
between a closed set and its neighbours. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- The elements of `S` are unassigned or are assigned into `W`. -/
theorem card_le_none_add_load (φ : X → Option Y) (S : Finset X) (W : Finset Y)
    (h : ∀ x ∈ S, ∀ y, φ x = some y → y ∈ W) :
    S.card ≤ (S.filter fun x => φ x = none).card +
      ∑ y ∈ W, (S.filter fun x => φ x = some y).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (S.filter fun x => φ x = none) ∪
    W.biUnion fun y => S.filter fun x => φ x = some y) ?_) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  intro x hx
  cases e : φ x with
  | none => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, e⟩)
  | some y =>
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_biUnion.2 ⟨y, h x hx y e, Finset.mem_filter.2 ⟨hx, e⟩⟩

omit [Fintype Y] in
/-- If all elements that are assigned into `W` lie in `S`, the loads on `W` add up to at most the
size of `S`. -/
theorem sum_load_le (φ : X → Option Y) (S : Finset X) (W : Finset Y)
    (h : ∀ y ∈ W, ∀ x, φ x = some y → x ∈ S) : ∑ y ∈ W, load φ y ≤ S.card := by
  unfold load
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun x hx => ?_
    obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 hx
    exact h y hy x (Finset.mem_filter.1 hx).2
  · intro y _ y' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    have := (Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2
    exact hne (Option.some_injective _ this)

omit [DecidableEq X] [Fintype Y] in
/-- A matching fills a set `S` with `|S| ≥ |W| + u`, where `u` is the number of the unassigned
elements, in the only possible way. -/
theorem tight (φ : X → Option Y) (S : Finset X) (W : Finset Y)
    (h : ∀ x ∈ S, ∀ y, φ x = some y → y ∈ W) (h1 : ∀ y, load φ y ≤ 1)
    (hS : (Finset.univ.filter fun x => φ x = none).card + W.card ≤ S.card) :
    (∀ x, φ x = none → x ∈ S) ∧ ∀ y ∈ W, load φ y = 1 ∧ ∀ x, φ x = some y → x ∈ S := by
  have h2 := card_le_none_add_load φ S W h
  have h3 : (S.filter fun x => φ x = none) ⊆ Finset.univ.filter fun x => φ x = none :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have h4 : ∀ y, (S.filter fun x => φ x = some y) ⊆ Finset.univ.filter fun x => φ x = some y :=
    fun y => Finset.filter_subset_filter _ (Finset.subset_univ _)
  have h5 : ∀ y ∈ W, (S.filter fun x => φ x = some y).card ≤ 1 := fun y _ =>
    (Finset.card_le_card (h4 y)).trans (h1 y)
  have h6 : ∑ y ∈ W, (S.filter fun x => φ x = some y).card ≤ ∑ y ∈ W, 1 := Finset.sum_le_sum h5
  have h7 := Finset.card_le_card h3
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h6
  constructor
  · intro x hx
    have := Finset.eq_of_subset_of_card_le h3 (by omega)
    have hx : x ∈ Finset.univ.filter fun x => φ x = none :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [← this] at hx
    exact (Finset.mem_filter.1 hx).1
  · intro y hy
    have h8 : ∑ y ∈ W, (S.filter fun x => φ x = some y).card = ∑ y ∈ W, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have h9 := (Finset.sum_eq_sum_iff_of_le h5).1 h8 y hy
    have h10 := h1 y
    unfold load at h10 ⊢
    have h11 := Finset.eq_of_subset_of_card_le (h4 y) (by omega)
    rw [h11] at h9
    refine ⟨h9, fun x hx => ?_⟩
    have hx : x ∈ Finset.univ.filter fun x => φ x = some y :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [← h11] at hx
    exact (Finset.mem_filter.1 hx).1

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
/-- A count of the edges from `T` into `W`. -/
theorem edge_bound (J : X → Y → Prop) [∀ x y, Decidable (J x y)] (T : Finset X) (W : Finset Y)
    (h m : ℕ) (δ : Y → ℕ) (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δ y)
    (hm : ∀ x ∈ T, m ≤ (W.filter fun y => J x y).card) :
    T.card * m ≤ W.card * h + ∑ y ∈ W, δ y := by
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := W) J
  have h2 : T.card * m ≤ ∑ x ∈ T, (W.filter fun y => J x y).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hm
  refine h2.trans (h1.le.trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← hY y]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- The assignment in which a receiver gets at most two elements, and only one if it carries the
whole of `∑ δ`. It lowers no load of the matching `φ` and differs from it only on the closed set `S`.
If `α > 0` elements are left over, then `h + α ≤ u`, and the values of `δ` other than any one of them
add up to more than `α`. -/
theorem exists_double (J : X → Y → Prop) [∀ x y, Decidable (J x y)] (φ : X → Option Y) (S : Set X)
    (hφ : ∀ x y, φ x = some y → J x y) (h1 : ∀ y, load φ y ≤ 1) (hS0 : ∀ x, φ x = none → x ∈ S)
    (hS : ∀ x ∈ S, ∀ y, J x y → load φ y = 1 ∧ ∀ x', φ x' = some y → x' ∈ S)
    {h : ℕ} (h2 : 2 ≤ h) (δ : Y → ℕ) (hd : 0 < ∑ y, δ y)
    (hX : ∀ x, h ≤ (Finset.univ.filter fun y => J x y).card)
    (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δ y) :
    ∃ p : X → Option Y, (∀ x y, p x = some y → J x y) ∧ (∀ x, x ∉ S → p x = φ x) ∧
      (∀ y, load φ y ≤ load p y) ∧ (∀ y, load p y ≤ 2) ∧ (∀ y, load p y = 2 → δ y < ∑ y, δ y) ∧
      (0 < (Finset.univ.filter fun x => p x = none).card →
        h + (Finset.univ.filter fun x => p x = none).card ≤
            (Finset.univ.filter fun x => φ x = none).card ∧
          ∀ y₀, (Finset.univ.filter fun x => p x = none).card + 1 ≤
            ∑ y ∈ Finset.univ.erase y₀, δ y) := by
  classical
  let κ : Y → ℕ := fun y => if δ y = ∑ y, δ y then 1 else 2
  have hκ : ∀ y, κ y = if δ y = ∑ y, δ y then 1 else 2 := fun _ => rfl
  let E : X → Y → Prop := fun x y => J x y ∧ (x ∈ S ∨ φ x = some y)
  obtain ⟨p, Q, p1, p2, p3, p4, p5, p6⟩ := exists_max_assignment (E := E) κ φ
    (fun x y h => ⟨hφ x y h, Or.inr h⟩) fun y => (h1 y).trans (by rw [hκ]; split_ifs <;> omega)
  have hout : ∀ x, x ∉ S → p x = φ x := by
    intro x hx
    cases e : φ x with
    | none => exact absurd (hS0 x e) hx
    | some y =>
      have l1 : 0 < load φ y := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩⟩
      obtain ⟨x', hx'⟩ := Finset.card_pos.1 (l1.trans_le (p3 y))
      have hx' := (Finset.mem_filter.1 hx').2
      obtain ⟨a1, a2 | a2⟩ := p1 x' y hx'
      · exact absurd ((hS x' a2 y a1).2 x e) hx
      · have := Finset.card_le_one.1 (h1 y) x (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩) x'
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, a2⟩)
        rw [this]
        exact hx'
  have hQS : Q ⊆ S := by
    refine p6 S (fun x hx => ?_) fun x hx y hE x' hx' => ?_
    · by_contra hn
      exact hn (hS0 x ((hout x hn).symm.trans hx))
    · by_contra hn
      exact hn ((hS x hx y hE.1).2 x' ((hout x' hn).symm.trans hx'))
  refine ⟨p, fun x y h => (p1 x y h).1, hout, p3, fun y => (p2 y).trans ?_, fun y hy => ?_, ?_⟩
  · rw [hκ]; split_ifs <;> omega
  · have l1 := p2 y
    rw [hκ, hy] at l1
    refine lt_of_le_of_ne (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)) ?_
    intro e
    rw [ite_eq_left e] at l1
    omega
  intro hα
  let U : Finset X := Finset.univ.filter fun x => x ∈ Q
  let W : Finset Y := Finset.univ.filter fun y => ∃ x ∈ Q, J x y
  have hU : ∀ x, x ∈ U ↔ x ∈ Q := fun x => by simp [U]
  have hW : ∀ x ∈ Q, ∀ y, J x y → y ∈ W := fun x hx y h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, h⟩
  have hWQ : ∀ y ∈ W, load p y = κ y ∧ ∀ x, p x = some y → x ∈ Q := by
    intro y hy
    obtain ⟨x, hx, hJ⟩ := (Finset.mem_filter.1 hy).2
    exact p5 x hx y ⟨hJ, Or.inl (hQS hx)⟩
  have c1 := card_closed p U W (fun x hx => (hU x).2 (p4 x hx))
    (fun x hx y hy => hW x ((hU x).1 hx) y (p1 x y hy).1)
    (fun y hy x hx => (hU x).2 ((hWQ y hy).2 x hx))
  rw [Finset.sum_congr rfl fun y hy => (hWQ y hy).1] at c1
  have c2 := card_le_none_add_load φ U W fun x hx y hy => hW x ((hU x).1 hx) y (hφ x y hy)
  have c3 : ∑ y ∈ W, (U.filter fun x => φ x = some y).card ≤ W.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y _ => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (h1 y)
  have c4 : (U.filter fun x => φ x = none).card ≤ (Finset.univ.filter fun x => φ x = none).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hnb : ∀ x ∈ U, (W.filter fun y => J x y) = Finset.univ.filter fun y => J x y := by
    intro x hx
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact hW x ((hU x).1 hx) y
  have c5 : h ≤ W.card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hα
    have hx := (hU x).2 (p4 x (Finset.mem_filter.1 hx).2)
    exact (hX x).trans ((hnb x hx).symm ▸ Finset.card_filter_le _ _)
  have c6 := edge_bound J U W h h δ hY fun x hx => (hnb x hx).symm ▸ hX x
  have c7 : ∀ y₀, U.card * (h - 1) ≤ (W.erase y₀).card * h + ∑ y ∈ W.erase y₀, δ y := fun y₀ =>
    edge_bound J U (W.erase y₀) h (h - 1) δ hY fun x hx => by
      have := hX x
      rw [← hnb x hx] at this
      rw [Finset.filter_erase]
      exact (Nat.sub_le_sub_right this 1).trans Finset.pred_card_le_card_erase
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  generalize (Finset.univ.filter fun x => p x = none).card = α at *
  -- no receiver of `W` carries the whole of `∑ δ`
  have hfull : ∀ y ∈ W, κ y = 2 := by
    intro y hy
    rw [hκ]
    split_ifs with e
    · exfalso
      have e1 := Finset.add_sum_erase Finset.univ δ (Finset.mem_univ y)
      have e2 : ∑ z ∈ W.erase y, δ z ≤ ∑ z ∈ Finset.univ.erase y, δ z :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have e3 : ∀ z ∈ W.erase y, κ z = 2 := by
        intro z hz
        have := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _)
          (Finset.erase_subset_erase y (Finset.subset_univ W) hz)
        rw [hκ, ite_eq_right (by omega)]
      have e4 := c7 y
      rw [← Finset.add_sum_erase _ _ hy, Finset.sum_congr rfl e3, ite_eq_left e,
        Finset.sum_const, smul_eq_mul] at c1
      rw [show ∑ z ∈ W.erase y, δ z = 0 by omega, c1] at e4
      generalize (W.erase y).card = w at e4
      simp only [Nat.add_succ_sub_one] at e4
      nlinarith [Nat.zero_le (k * w), Nat.zero_le (k * α)]
    · rfl
  rw [Finset.sum_congr rfl hfull, Finset.sum_const, smul_eq_mul] at c1
  refine ⟨by omega, fun y₀ => ?_⟩
  by_cases hy : y₀ ∈ W
  · have e2 : ∑ z ∈ W.erase y₀, δ z ≤ ∑ z ∈ Finset.univ.erase y₀, δ z :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
    have e4 := c7 y₀
    have e5 := Finset.card_erase_add_one hy
    refine le_trans ?_ e2
    rw [c1, ← e5] at e4
    generalize (W.erase y₀).card = w at e4
    simp only [Nat.add_succ_sub_one] at e4
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (k * α)]
  · have e2 : ∑ z ∈ W, δ z ≤ ∑ z ∈ Finset.univ.erase y₀, δ z :=
      Finset.sum_le_sum_of_subset fun z hz =>
        Finset.mem_erase.2 ⟨fun e => hy (e ▸ hz), Finset.mem_univ _⟩
    refine le_trans ?_ e2
    rw [c1] at c6
    nlinarith [Nat.zero_le (k * W.card), Nat.zero_le (k * α)]

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
