/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Matching
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-! # Forcing a partition into cherries by the number of classes

The two sides of the graph `J` of the reduction have the same labels: the vertices of a graph `E` on
`W`, one hub, the leaves `X` and the ends `I` of isolated edges. The hub of each side is joined to the
leaves of the other side, and `w` on one side is joined to `w'` on the other side if `E w w'`. In the
reduction `E` is a bipartite graph without isolated vertices and without 4-cycles, `|W| = 3 μ` and
`|X| = 2 ∑ w, spare E w + μ + 1`. With these numbers a class system with as many colours as there are
labels on one side splits the two copies of `W` into cherries, that is, stars with three vertices.
The converse, from a partition of `W` into cherries to a class system, is in `HardnessSystem.lean`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

/-- The labels of one side. -/
abbrev Lab (W X I : Type) : Type := W ⊕ Unit ⊕ X ⊕ I

/-- The adjacency in `J` between a label on one side and a label on the other side. -/
def rel {W X I : Type} (E : W → W → Prop) : Lab W X I → Lab W X I → Prop
  | .inl w, .inl w' => E w w'
  | .inr (.inl _), .inr (.inr (.inl _)) => True
  | .inr (.inr (.inl _)), .inr (.inl _) => True
  | .inr (.inr (.inr i)), .inr (.inr (.inr i')) => i = i'
  | _, _ => False

/-- The number of the elements with the colour `c`. -/
def cnt {Z C : Type} [Fintype Z] [DecidableEq C] (g : Z → C) (c : C) : ℕ :=
  (Finset.univ.filter fun z => g z = c).card

section
variable {Z C : Type} [Fintype Z] [DecidableEq C]

theorem sum_cnt [Fintype C] (g : Z → C) : ∑ c, cnt g c = Fintype.card Z :=
  (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _).symm

theorem cnt_pos {g : Z → C} {c : C} : 0 < cnt g c ↔ ∃ z, g z = c := by
  simp [cnt, Finset.card_pos, Finset.filter_nonempty_iff]

theorem cnt_eq_zero {g : Z → C} {c : C} (h : ∀ z, g z ≠ c) : cnt g c = 0 := by
  simp [cnt, h]

theorem cnt_le_one {g : Z → C} {c : C} (h : ∀ z z', g z = c → g z' = c → z = z') : cnt g c ≤ 1 :=
  Finset.card_le_one.2 fun z hz z' hz' =>
    h z z' (Finset.mem_filter.1 hz).2 (Finset.mem_filter.1 hz').2

theorem one_lt_cnt {g : Z → C} {c : C} (h : 1 < cnt g c) : ∃ z z', z ≠ z' ∧ g z = c ∧ g z' = c := by
  obtain ⟨z, hz, z', hz', hne⟩ := Finset.one_lt_card.1 h
  exact ⟨z, z', hne, (Finset.mem_filter.1 hz).2, (Finset.mem_filter.1 hz').2⟩

theorem cnt_sum {Z' : Type} [Fintype Z'] (g : Z ⊕ Z' → C) (c : C) :
    cnt g c = cnt (fun z => g (.inl z)) c + cnt (fun z => g (.inr z)) c := by
  simp only [cnt, Finset.card_filter, Fintype.sum_sum_type]

theorem cnt_unit (g : Unit → C) (c : C) : cnt g c = if g () = c then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fintype.univ_unit, Finset.sum_singleton]

end

variable {W X I C : Type} [Fintype W] [Fintype X] [Fintype I] [DecidableEq C]

theorem cnt_lab (g : Lab W X I → C) (c : C) : cnt g c = cnt (fun w => g (.inl w)) c +
    ((if g (.inr (.inl ())) = c then 1 else 0) + (cnt (fun x => g (.inr (.inr (.inl x)))) c +
      cnt (fun i => g (.inr (.inr (.inr i)))) c)) := by
  rw [cnt_sum, cnt_sum, cnt_sum, cnt_unit]

/-- The hub of a side. -/
abbrev hub : Lab W X I := .inr (.inl ())

variable {E : W → W → Prop}

/-- One class of the class system. The inequality is an equality at a class that meets the copies of
`W` only if the class is a cherry in these copies. -/
theorem class_bound
    (hsq : ∀ x x' y y', x ≠ x' → y ≠ y' → E x y → E x y' → E x' y → ¬ E x' y')
    (fA fB : Lab W X I → C) (h : ∀ x y, fA x = fB y → rel E x y) (c : C) :
    3 * (cnt fA c + cnt fB c) + 3 * (cnt (fun x => fA (.inr (.inr (.inl x)))) c +
        cnt (fun x => fB (.inr (.inr (.inl x)))) c) +
      6 * ((if cnt fB c < cnt fA c ∧ fB hub ≠ c then 1 else 0) +
        if cnt fA c < cnt fB c ∧ fA hub ≠ c then 1 else 0) ≤
      6 * ((cnt fA c - cnt fB c) + (cnt fB c - cnt fA c)) + 6 +
        3 * ((if fA hub = c then 1 else 0) + if fB hub = c then 1 else 0) +
        (cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c) ∧
    (3 * (cnt fA c + cnt fB c) + 3 * (cnt (fun x => fA (.inr (.inr (.inl x)))) c +
        cnt (fun x => fB (.inr (.inr (.inl x)))) c) +
      6 * ((if cnt fB c < cnt fA c ∧ fB hub ≠ c then 1 else 0) +
        if cnt fA c < cnt fB c ∧ fA hub ≠ c then 1 else 0) =
      6 * ((cnt fA c - cnt fB c) + (cnt fB c - cnt fA c)) + 6 +
        3 * ((if fA hub = c then 1 else 0) + if fB hub = c then 1 else 0) +
        (cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c) →
      0 < cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c →
      cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c = 3 ∧
        0 < cnt (fun w => fA (.inl w)) c ∧ 0 < cnt (fun w => fB (.inl w)) c) := by
  have eA := cnt_lab fA c
  have eB := cnt_lab fB c
  by_cases hB : ∀ y, fB y ≠ c
  · have h1 := cnt_eq_zero (fun w => hB (.inl w))
    have h2 := cnt_eq_zero hB
    have h3 := cnt_eq_zero (fun w => hB (.inr (.inr (.inl w))))
    have h4 : ¬ fB hub = c := hB _
    simp only [h1, h2, h3, h4, ite_false, ne_eq, not_false_eq_true, and_true] at eA ⊢
    split_ifs at eA ⊢ <;> omega
  by_cases hA : ∀ y, fA y ≠ c
  · have h1 := cnt_eq_zero (fun w => hA (.inl w))
    have h2 := cnt_eq_zero hA
    have h3 := cnt_eq_zero (fun w => hA (.inr (.inr (.inl w))))
    have h4 : ¬ fA hub = c := hA _
    simp only [h1, h2, h3, h4, ite_false, ne_eq, not_false_eq_true, and_true] at eB ⊢
    split_ifs at eB ⊢ <;> omega
  push Not at hA hB
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  have hr : ∀ x y, fA x = c → fB y = c → rel E x y := fun x y h1 h2 => h x y (h1.trans h2.symm)
  rcases x with w | ⟨⟩ | j | i
  · -- a class inside the copies of `W`
    have b2 : ¬ fB hub = c := fun e => hr _ _ hx e
    have b3 : cnt (fun x => fB (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    have b4 : cnt (fun x => fB (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    rcases y with v | ⟨⟩ | j | i
    · have a2 : ¬ fA hub = c := fun e => hr _ _ e hy
      have a3 : cnt (fun x => fA (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a4 : cnt (fun x => fA (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a1 : 0 < cnt (fun w => fA (.inl w)) c := cnt_pos.2 ⟨w, hx⟩
      have b1 : 0 < cnt (fun w => fB (.inl w)) c := cnt_pos.2 ⟨v, hy⟩
      have hs : cnt (fun w => fA (.inl w)) c ≤ 1 ∨ cnt (fun w => fB (.inl w)) c ≤ 1 := by
        by_contra hn
        push Not at hn
        obtain ⟨x, x', h1, h2, h3⟩ := one_lt_cnt hn.1
        obtain ⟨y, y', k1, k2, k3⟩ := one_lt_cnt hn.2
        exact hsq x x' y y' h1 k1 (hr _ _ h2 k2) (hr _ _ h2 k3) (hr _ _ h3 k2) (hr _ _ h3 k3)
      simp only [a2, a3, a4, b2, b3, b4, ite_false, ne_eq, not_false_eq_true, and_true] at eA eB ⊢
      split_ifs <;> omega
    · exact absurd hy b2
    · exact (hr _ _ hx hy).elim
    · exact (hr _ _ hx hy).elim
  · -- the class of the hub on the first side
    have b1 : cnt (fun x => fB (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    have b2 : ¬ fB hub = c := fun e => hr _ _ hx e
    have b4 : cnt (fun x => fB (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    rcases y with v | ⟨⟩ | j | i
    · exact (hr _ _ hx hy).elim
    · exact absurd hy b2
    · have a1 : cnt (fun x => fA (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a3 : cnt (fun x => fA (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a4 : cnt (fun x => fA (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have b3 : 0 < cnt (fun x => fB (.inr (.inr (.inl x)))) c := cnt_pos.2 ⟨j, hy⟩
      have a2 : fA hub = c := hx
      simp only [a1, a2, a3, a4, b1, b2, b4, ite_false, ite_true, ne_eq, not_false_eq_true,
        and_true, not_true_eq_false, and_false] at eA eB ⊢
      split_ifs <;> omega
    · exact (hr _ _ hx hy).elim
  · -- the class of the hub on the second side
    have b1 : cnt (fun x => fB (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    have b3 : cnt (fun x => fB (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    have b4 : cnt (fun x => fB (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    rcases y with v | ⟨⟩ | j | i
    · exact (hr _ _ hx hy).elim
    · have a1 : cnt (fun x => fA (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a2 : ¬ fA hub = c := fun e => hr _ _ e hy
      have a4 : cnt (fun x => fA (.inr (.inr (.inr x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a3 : 0 < cnt (fun x => fA (.inr (.inr (.inl x)))) c := cnt_pos.2 ⟨j, hx⟩
      have b2 : fB hub = c := hy
      simp only [a1, a2, a4, b1, b2, b3, b4, ite_false, ite_true, ne_eq, not_false_eq_true,
        and_true, not_true_eq_false, and_false] at eA eB ⊢
      split_ifs <;> omega
    · exact (hr _ _ hx hy).elim
    · exact (hr _ _ hx hy).elim
  · -- an isolated edge
    have b1 : cnt (fun x => fB (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    have b2 : ¬ fB hub = c := fun e => hr _ _ hx e
    have b3 : cnt (fun x => fB (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ hx e
    rcases y with v | ⟨⟩ | j | i'
    · exact (hr _ _ hx hy).elim
    · exact absurd hy b2
    · exact (hr _ _ hx hy).elim
    · have a1 : cnt (fun x => fA (.inl x)) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a2 : ¬ fA hub = c := fun e => hr _ _ e hy
      have a3 : cnt (fun x => fA (.inr (.inr (.inl x)))) c = 0 := cnt_eq_zero fun z e => hr _ _ e hy
      have a4 : cnt (fun x => fA (.inr (.inr (.inr x)))) c = 1 :=
        le_antisymm (cnt_le_one fun z z' e e' => by
          have k1 : z = i' := hr _ _ e hy
          have k2 : z' = i' := hr _ _ e' hy
          rw [k1, k2]) (cnt_pos.2 ⟨i, hx⟩)
      have b4 : cnt (fun x => fB (.inr (.inr (.inr x)))) c = 1 :=
        le_antisymm (cnt_le_one fun z z' e e' => by
          have k1 : i = z := hr _ _ hx e
          have k2 : i = z' := hr _ _ hx e'
          rw [← k1, ← k2]) (cnt_pos.2 ⟨i', hy⟩)
      simp only [a1, a2, a3, a4, b1, b2, b3, b4, ite_false, ne_eq, not_false_eq_true,
        and_true] at eA eB ⊢
      split_ifs <;> omega

/-- The number of the neighbours in `E` minus one. -/
noncomputable def spare (E : W → W → Prop) (w : W) : ℕ :=
  open Classical in (Finset.univ.filter fun w' => E w w').card - 1

/-- The supply on one side: at most `∑ w, spare E w` units lie outside the hub, and the hub has at most
one unit of each class that it can serve. -/
theorem supply_le [Fintype C] (fA fB : Lab W X I → C) (SB : Lab W X I → Finset C)
    (hB : ∀ y, fB y ∉ SB y) (h1 : ∀ w, (SB (.inl w)).card ≤ spare E w)
    (h2 : ∀ z, (SB (.inr (.inr z))).card = 0)
    (h3 : ∀ c, (Finset.univ.filter fun y => c ∈ SB y).card = cnt fA c - cnt fB c) :
    ∑ c, (cnt fA c - cnt fB c) ≤
      ∑ w, spare E w + ∑ c, if cnt fB c < cnt fA c ∧ fB hub ≠ c then 1 else 0 := by
  have e : ∑ c, (cnt fA c - cnt fB c) = ∑ y, (SB y).card := by
    rw [sum_card_eq_sum_count]
    exact Finset.sum_congr rfl fun c _ => (h3 c).symm
  rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton, h2, Finset.sum_const_zero, add_zero]
  refine Nat.add_le_add (Finset.sum_le_sum fun w _ => h1 w) ?_
  rw [← Finset.card_filter]
  refine Finset.card_le_card fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
  · have : 0 < (Finset.univ.filter fun y => c ∈ SB y).card :=
      Finset.card_pos.2 ⟨hub, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
    rw [h3] at this
    omega
  · rintro rfl
    exact hB _ hc

/-- A class system with as many colours as labels on one side splits the two copies of `W` into
cherries. -/
theorem cherries_of_system [Fintype C] {μ : ℕ}
    (hsq : ∀ x x' y y', x ≠ x' → y ≠ y' → E x y → E x y' → E x' y → ¬ E x' y')
    (fA fB : Lab W X I → C) (h : ∀ x y, fA x = fB y → rel E x y) (SA SB : Lab W X I → Finset C)
    (hA : ∀ x, fA x ∉ SA x) (hB : ∀ y, fB y ∉ SB y)
    (hA1 : ∀ w, (SA (.inl w)).card ≤ spare E w) (hB1 : ∀ w, (SB (.inl w)).card ≤ spare E w)
    (hA2 : ∀ z, (SA (.inr (.inr z))).card = 0) (hB2 : ∀ z, (SB (.inr (.inr z))).card = 0)
    (hA3 : ∀ c, (Finset.univ.filter fun x => c ∈ SA x).card = cnt fB c - cnt fA c)
    (hB3 : ∀ c, (Finset.univ.filter fun y => c ∈ SB y).card = cnt fA c - cnt fB c)
    (hC : Fintype.card C = Fintype.card (Lab W X I)) (hW : Fintype.card W = 3 * μ)
    (hX : Fintype.card X = 2 * ∑ w, spare E w + μ + 1) (c : C)
    (hc : 0 < cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c) :
    cnt (fun w => fA (.inl w)) c + cnt (fun w => fB (.inl w)) c = 3 ∧
      0 < cnt (fun w => fA (.inl w)) c ∧ 0 < cnt (fun w => fB (.inl w)) c := by
  have hle := fun c => (class_bound hsq fA fB h c).1
  have s1 := supply_le fA fB SB hB hB1 hB2 hB3
  have s2 := supply_le fB fA SA hA hA1 hA2 hA3
  have hub1 : ∀ g : Lab W X I → C, ∑ c, (if g hub = c then 1 else 0) = 1 := fun g => by simp
  refine (class_bound hsq fA fB h c).2
    ((Finset.sum_eq_sum_iff_of_le fun c _ => hle c).1 ?_ c (Finset.mem_univ _)) hc
  refine le_antisymm (Finset.sum_le_sum fun c _ => hle c) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cnt, hub1]
  have e1 : Fintype.card (Lab W X I) =
      Fintype.card W + (1 + (Fintype.card X + Fintype.card I)) := by
    simp [Fintype.card_sum]
  have e2 : ∑ _c : C, 6 = Fintype.card (Lab W X I) * 6 := by
    simp [hC]
  rw [e2, hW, hX, e1, hW, hX]
  omega

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
