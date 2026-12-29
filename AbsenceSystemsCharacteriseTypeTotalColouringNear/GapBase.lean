/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GapAssign

/-! # The first partition in the proof of (4a)

A largest matching of the bipartite complement `J` and the two assignments of `GapAssign` give a
partition into single edges, stars with two leaves, and pairs or single vertices on one side. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

/-- The elements of a finite set in pairs, with at most one single element. -/
theorem exists_pairs {X : Type*} [Fintype X] [DecidableEq X] (N : Finset X) :
    ∃ g : X → ℕ, (∀ x ∈ N, g x < (N.card + 1) / 2) ∧ ∀ i, (N.filter fun x => g x = i).card ≤ 2 := by
  let e := N.equivFin
  let r : X → ℕ := fun x => if h : x ∈ N then (e ⟨x, h⟩).val else 0
  have hr : ∀ x (h : x ∈ N), r x = (e ⟨x, h⟩).val := fun x h => dite_eq_left h
  refine ⟨fun x => r x / 2, fun x hx => ?_, fun i => ?_⟩
  · have := (e ⟨x, hx⟩).2
    rw [← hr x hx] at this
    change r x / 2 < _
    omega
  · refine (Finset.card_le_card_of_injOn (t := {2 * i, 2 * i + 1}) r ?_ ?_).trans Finset.card_le_two
    · intro x hx
      have : r x / 2 = i := (Finset.mem_filter.1 hx).2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
    · intro x hx y hy he
      have hx := (Finset.mem_filter.1 hx).1
      have hy := (Finset.mem_filter.1 hy).1
      rw [hr x hx, hr y hy] at he
      exact congrArg Subtype.val (e.injective (Fin.ext he))

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [Fintype Y] in
theorem load_eq_one {φ : X → Option Y} (h1 : ∀ y, load φ y ≤ 1) {x x' : X} {y : Y}
    (h : φ x = some y) (h' : φ x' = some y) : x = x' :=
  Finset.card_le_one.1 (h1 y) x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) x'
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)

omit [DecidableEq X] [Fintype Y] in
theorem load_pos {φ : X → Option Y} {x : X} {y : Y} (h : φ x = some y) : 0 < load φ y :=
  Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq X] [Fintype Y] in
theorem exists_of_load_pos {φ : X → Option Y} {y : Y} (h : 0 < load φ y) : ∃ x, φ x = some y := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

/-- A largest matching, as a function `φ` from `X` and as a function `ψ` from `Y`, with closed sets
`S` and `R` that contain the unmatched vertices of either side. No edge joins `S` and `R`. -/
theorem exists_regions (J : X → Y → Prop) (hXY : Fintype.card X = Fintype.card Y) :
    ∃ (φ : X → Option Y) (ψ : Y → Option X) (S : Set X) (R : Set Y),
      (∀ x y, φ x = some y ↔ ψ y = some x) ∧ (∀ x y, φ x = some y → J x y) ∧
      (∀ x, φ x = none → x ∈ S) ∧
      (∀ x ∈ S, ∀ y, J x y → load φ y = 1 ∧ ∀ x', φ x' = some y → x' ∈ S) ∧
      (∀ y, ψ y = none → y ∈ R) ∧
      (∀ y ∈ R, ∀ x, J x y → load ψ x = 1 ∧ ∀ y', ψ y' = some x → y' ∈ R) ∧
      (∀ x ∈ S, ∀ y ∈ R, ¬ J x y) ∧
      (Finset.univ.filter fun x => φ x = none).card =
        (Finset.univ.filter fun y => ψ y = none).card := by
  classical
  obtain ⟨φ, S, f1, f2, -, f4, f5, f6⟩ := exists_max_assignment (E := J) (fun _ => 1)
    (fun _ => none) (fun _ _ h => by cases h) fun _ => by simp [load]
  have hψ : ∀ y, ∃ o : Option X, ∀ x, o = some x ↔ φ x = some y := by
    intro y
    by_cases h : ∃ x, φ x = some y
    · obtain ⟨x, hx⟩ := h
      exact ⟨some x, fun x' => ⟨fun e => Option.some_injective _ e ▸ hx, fun h' =>
        congrArg some (load_eq_one f2 hx h')⟩⟩
    · exact ⟨none, fun x => ⟨fun e => (by cases e), fun h' => absurd ⟨x, h'⟩ h⟩⟩
  choose ψ hψ using hψ
  have g1 : ∀ x, load ψ x ≤ 1 := fun x => Finset.card_le_one.2 fun y hy y' hy' => by
    have h1 := (hψ y x).1 (Finset.mem_filter.1 hy).2
    have h2 := (hψ y' x).1 (Finset.mem_filter.1 hy').2
    exact Option.some_injective _ (h1.symm.trans h2)
  obtain ⟨ψ', R, k1, k2, k3, k4, k5, -⟩ := exists_max_assignment (E := fun y x => J x y)
    (fun _ => 1) ψ (fun y x h => f1 x y ((hψ y x).1 h)) g1
  let S' : Finset X := Finset.univ.filter fun x => x ∈ S
  let N : Finset Y := Finset.univ.filter fun y => ∃ x ∈ S, J x y
  let R' : Finset Y := Finset.univ.filter fun y => y ∈ R
  let P : Finset X := Finset.univ.filter fun x => ∃ y ∈ R, J x y
  have mS : ∀ x, x ∈ S' ↔ x ∈ S := fun x => by simp [S']
  have mR : ∀ x, x ∈ R' ↔ x ∈ R := fun x => by simp [R']
  have hN : ∀ x ∈ S, ∀ y, J x y → y ∈ N := fun x hx y h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, h⟩
  have hP : ∀ y ∈ R, ∀ x, J x y → x ∈ P := fun y hy x h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, h⟩
  have hNS : ∀ y ∈ N, load φ y = 1 ∧ ∀ x, φ x = some y → x ∈ S := fun y hy => by
    obtain ⟨x, hx, h⟩ := (Finset.mem_filter.1 hy).2
    exact f5 x hx y h
  have hPR : ∀ x ∈ P, load ψ' x = 1 ∧ ∀ y, ψ' y = some x → y ∈ R := fun x hx => by
    obtain ⟨y, hy, h⟩ := (Finset.mem_filter.1 hx).2
    exact k5 y hy x h
  have c1 := card_closed φ S' N (fun x hx => (mS x).2 (f4 x hx))
    (fun x hx y h => hN x ((mS x).1 hx) y (f1 x y h)) fun y hy x h => (mS x).2 ((hNS y hy).2 x h)
  rw [Finset.sum_congr rfl fun y hy => (hNS y hy).1, Finset.sum_const, smul_eq_mul, mul_one] at c1
  have c2 := card_closed ψ' R' P (fun x hx => (mR x).2 (k4 x hx))
    (fun x hx y h => hP x ((mR x).1 hx) y (k1 x y h)) fun y hy x h => (mR x).2 ((hPR y hy).2 x h)
  rw [Finset.sum_congr rfl fun y hy => (hPR y hy).1, Finset.sum_const, smul_eq_mul, mul_one] at c2
  -- the matching `ψ'` leaves at least as many vertices as `φ`
  have c3 := card_none_add_sum_load ψ'
  have c4 : ∑ x ∈ S', load ψ' x ≤ N.card := sum_load_le ψ' N S' fun x hx y h =>
    hN x ((mS x).1 hx) y (k1 y x h)
  have c5 : ∑ x ∈ S'ᶜ, load ψ' x ≤ S'ᶜ.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x _ => k2 x
  have c6 := Finset.sum_add_sum_compl S' (load ψ')
  have c7 := Finset.card_add_card_compl S'
  have c8 := card_none_add_sum_load ψ
  have c9 : (Finset.univ.filter fun x => ¬ φ x = none).card = ∑ x, load ψ x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := g1 x
    split_ifs with h
    · refine (Nat.eq_zero_of_not_pos fun hp => ?_).symm
      obtain ⟨y, hy⟩ := exists_of_load_pos hp
      rw [(hψ y x).1 hy] at h
      cases h
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
      have := load_pos ((hψ y x).2 hy)
      omega
  have c10 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    fun x => φ x = none
  rw [Finset.card_univ] at c10
  obtain ⟨t1, t2⟩ := tight ψ R' P (fun y hy x h => hP y ((mR y).1 hy) x (f1 x y ((hψ y x).1 h))) g1
    (by omega)
  have hdisj : S ⊆ {x | x ∉ P} := by
    refine f6 _ (fun x hx hxP => ?_) fun x hx y hJ x' hx' hxP => ?_
    · obtain ⟨y, hy⟩ := exists_of_load_pos (Nat.lt_of_lt_of_eq Nat.one_pos (t2 x hxP).1.symm)
      rw [(hψ y x).1 hy] at hx
      cases hx
    · have := (t2 x' hxP).2 y ((hψ y x').2 hx')
      exact hx (hP y ((mR y).1 this) x hJ)
  refine ⟨φ, ψ, S, R, fun x y => (hψ y x).symm, f1, f4, f5, fun y hy => (mR y).1 (t1 y hy),
    fun y hy x hJ => ⟨(t2 x (hP y hy x hJ)).1,
      fun y' h => (mR y').1 ((t2 x (hP y hy x hJ)).2 y' h)⟩,
    fun x hx y hy hJ => hdisj hx (hP y hy x hJ), by omega⟩

/-- The first partition. The labels `inl (inl y)` and `inl (inr x)` belong to the stars with the
centres `y` and `x`, and the other labels to the classes on one side. There are `α` and `β` vertices
in the classes on one side, and `u` is the number of vertices that a largest matching misses on
either side. -/
theorem exists_base (J : X → Y → Prop) [∀ x y, Decidable (J x y)] {h : ℕ} (h2 : 2 ≤ h)
    (hXY : Fintype.card X = Fintype.card Y) (δX : X → ℕ) (δY : Y → ℕ)
    (hX : ∀ x, (Finset.univ.filter fun y => J x y).card = h + δX x)
    (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δY y)
    (hdX : 0 < ∑ x, δX x) (hdY : 0 < ∑ y, δY y) :
    ∃ (u α β : ℕ) (M : Finset (Y ⊕ X)) (f : X → (Y ⊕ X) ⊕ (ℕ ⊕ ℕ)) (g : Y → (Y ⊕ X) ⊕ (ℕ ⊕ ℕ)),
      (∀ x y, f x = g y → J x y) ∧ u * h ≤ ∑ y, δY y ∧ M.card + u = Fintype.card X ∧
      (0 < α → h + α ≤ u ∧ ∀ y₀, α + 1 ≤ ∑ y ∈ Finset.univ.erase y₀, δY y) ∧
      (0 < β → h + β ≤ u ∧ ∀ x₀, β + 1 ≤ ∑ x ∈ Finset.univ.erase x₀, δX x) ∧
      (∀ c ∈ M, 0 < (Finset.univ.filter fun x => f x = Sum.inl c).card ∧
        0 < (Finset.univ.filter fun y => g y = Sum.inl c).card ∧
        (Finset.univ.filter fun x => f x = Sum.inl c).card +
          (Finset.univ.filter fun y => g y = Sum.inl c).card ≤ 3 ∧
        ((Finset.univ.filter fun x => f x = Sum.inl c).card = 2 →
          ∀ y, g y = Sum.inl c → δY y < ∑ y, δY y) ∧
        ((Finset.univ.filter fun y => g y = Sum.inl c).card = 2 →
          ∀ x, f x = Sum.inl c → δX x < ∑ x, δX x)) ∧
      (∀ x, (∃ c ∈ M, f x = Sum.inl c) ∨ ∃ i < (α + 1) / 2, f x = Sum.inr (Sum.inl i)) ∧
      (∀ y, (∃ c ∈ M, g y = Sum.inl c) ∨ ∃ i < (β + 1) / 2, g y = Sum.inr (Sum.inr i)) ∧
      (∀ i, (Finset.univ.filter fun x => f x = Sum.inr (Sum.inl i)).card ≤ 2) ∧
      ∀ i, (Finset.univ.filter fun y => g y = Sum.inr (Sum.inr i)).card ≤ 2 := by
  classical
  obtain ⟨φ, ψ, S, R, hφψ, hφ, hS0, hS, hR0, hR, hSR, hu⟩ := exists_regions J hXY
  have φ1 : ∀ y, load φ y ≤ 1 := fun y => Finset.card_le_one.2 fun x hx x' hx' => by
    have h1 := (hφψ x y).1 (Finset.mem_filter.1 hx).2
    have h2 := (hφψ x' y).1 (Finset.mem_filter.1 hx').2
    exact Option.some_injective _ (h1.symm.trans h2)
  have ψ1 : ∀ x, load ψ x ≤ 1 := fun x => Finset.card_le_one.2 fun y hy y' hy' => by
    have h1 := (hφψ x y).2 (Finset.mem_filter.1 hy).2
    have h2 := (hφψ x y').2 (Finset.mem_filter.1 hy').2
    exact Option.some_injective _ (h1.symm.trans h2)
  obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := exists_double J φ S hφ φ1 hS0 hS h2 δY hdY
    (fun x => (Nat.le_add_right _ _).trans (hX x).ge) hY
  obtain ⟨q, q1, q2, q3, q4, q5, q6⟩ := exists_double (fun y x => J x y) ψ R
    (fun y x h => hφ x y ((hφψ x y).2 h)) ψ1 hR0 hR h2 δX hdX
    (fun x => (Nat.le_add_right _ _).trans (hY x).ge) hX
  -- `P` is the set of the neighbours of `R`
  let P : Finset X := Finset.univ.filter fun x => ∃ y ∈ R, J x y
  have hP : ∀ x, x ∈ P ↔ ∃ y ∈ R, J x y := fun x => by simp [P]
  have hPS : ∀ x ∈ P, x ∉ S := fun x hx hxS => by
    obtain ⟨y, hy, hJ⟩ := (hP x).1 hx
    exact hSR x hxS y hy hJ
  -- the matching joins `P` to vertices of `R`
  have hPψ : ∀ x ∈ P, ∃ y ∈ R, ψ y = some x := fun x hx => by
    obtain ⟨y, hy, hJ⟩ := (hP x).1 hx
    obtain ⟨k1, k2⟩ := hR y hy x hJ
    obtain ⟨y', hy'⟩ := exists_of_load_pos (φ := ψ) (y := x) (by omega)
    exact ⟨y', k2 y' hy', hy'⟩
  have hpP : ∀ x y, p x = some y → y ∉ R → x ∉ P := fun x y hx hy hxP => by
    rw [p2 x (hPS x hxP)] at hx
    obtain ⟨y', hy', hψ⟩ := hPψ x hxP
    have := Option.some_injective _ (hx.symm.trans ((hφψ x y').2 hψ))
    exact hy (this ▸ hy')
  have hqR : ∀ y x, q y = some x → x ∈ P → y ∈ R := fun y x hy hx => by
    by_contra hyR
    rw [q2 y hyR] at hy
    obtain ⟨y', hy', hJ⟩ := (hP x).1 hx
    exact hyR ((hR y' hy' x hJ).2 y hy)
  obtain ⟨a, a1, a2⟩ := exists_pairs (Finset.univ.filter fun x => p x = none)
  obtain ⟨b, b1, b2⟩ := exists_pairs (Finset.univ.filter fun y => q y = none)
  let f : X → (Y ⊕ X) ⊕ (ℕ ⊕ ℕ) := fun x => if x ∈ P then Sum.inl (Sum.inr x) else
    (p x).elim (Sum.inr (Sum.inl (a x))) fun y => Sum.inl (Sum.inl y)
  let g : Y → (Y ⊕ X) ⊕ (ℕ ⊕ ℕ) := fun y => if y ∈ R then
    (q y).elim (Sum.inr (Sum.inr (b y))) fun x => Sum.inl (Sum.inr x) else Sum.inl (Sum.inl y)
  have f1 : ∀ x ∈ P, f x = Sum.inl (Sum.inr x) := fun x hx => ite_eq_left hx
  have f2 : ∀ x ∉ P, ∀ y, p x = some y → f x = Sum.inl (Sum.inl y) := fun x hx y h => by
    simp only [f, hx, h, ite_false, Option.elim_some]
  have f3 : ∀ x ∉ P, p x = none → f x = Sum.inr (Sum.inl (a x)) := fun x hx h => by
    simp only [f, hx, h, ite_false, Option.elim_none]
  have g1 : ∀ y ∉ R, g y = Sum.inl (Sum.inl y) := fun x hx => ite_eq_right hx
  have g2 : ∀ y ∈ R, ∀ x, q y = some x → g y = Sum.inl (Sum.inr x) := fun x hx y h => by
    simp only [g, hx, h, ite_true, Option.elim_some]
  have g3 : ∀ y ∈ R, q y = none → g y = Sum.inr (Sum.inr (b y)) := fun x hx h => by
    simp only [g, hx, h, ite_true, Option.elim_none]
  -- the fibres
  have f4 : ∀ x y, f x = Sum.inl (Sum.inl y) ↔ x ∉ P ∧ p x = some y := by
    intro x y
    constructor
    · intro h
      by_cases hx : x ∈ P
      · rw [f1 x hx] at h; cases h
      · refine ⟨hx, ?_⟩
        cases e : p x with
        | none => rw [f3 x hx e] at h; cases h
        | some y' => rw [f2 x hx y' e] at h; cases h; rfl
    · exact fun h => f2 x h.1 y h.2
  have f5 : ∀ x x', f x = Sum.inl (Sum.inr x') ↔ x = x' ∧ x' ∈ P := by
    intro x x'
    constructor
    · intro h
      by_cases hx : x ∈ P
      · rw [f1 x hx] at h; cases h; exact ⟨rfl, hx⟩
      · cases e : p x with
        | none => rw [f3 x hx e] at h; cases h
        | some y' => rw [f2 x hx y' e] at h; cases h
    · rintro ⟨rfl, h⟩
      exact f1 x h
  have g4 : ∀ y x, g y = Sum.inl (Sum.inr x) ↔ y ∈ R ∧ q y = some x := by
    intro y x
    constructor
    · intro h
      by_cases hy : y ∈ R
      · refine ⟨hy, ?_⟩
        cases e : q y with
        | none => rw [g3 y hy e] at h; cases h
        | some y' => rw [g2 y hy y' e] at h; cases h; rfl
      · rw [g1 y hy] at h; cases h
    · exact fun h => g2 y h.1 x h.2
  have g5 : ∀ y y', g y = Sum.inl (Sum.inl y') ↔ y = y' ∧ y' ∉ R := by
    intro y y'
    constructor
    · intro h
      by_cases hy : y ∈ R
      · cases e : q y with
        | none => rw [g3 y hy e] at h; cases h
        | some y' => rw [g2 y hy y' e] at h; cases h
      · rw [g1 y hy] at h; cases h; exact ⟨rfl, hy⟩
    · rintro ⟨rfl, h⟩
      exact g1 y h
  let R' : Finset Y := Finset.univ.filter fun y => y ∈ R
  have mR : ∀ y, y ∈ R' ↔ y ∈ R := fun y => by simp [R']
  let S' : Finset X := Finset.univ.filter fun x => x ∈ S
  have mS : ∀ x, x ∈ S' ↔ x ∈ S := fun x => by simp [S']
  let N : Finset Y := Finset.univ.filter fun y => ∃ x ∈ S, J x y
  have hN : ∀ y, y ∈ N ↔ ∃ x ∈ S, J x y := fun x => by simp [N]
  have c1 := card_closed φ S' N (fun x hx => (mS x).2 (hS0 x hx))
    (fun x hx y h => (hN y).2 ⟨x, (mS x).1 hx, hφ x y h⟩) fun y hy x h => by
      obtain ⟨x', hx', hJ⟩ := (hN y).1 hy
      exact (mS x).2 ((hS x' hx' y hJ).2 x h)
  rw [Finset.sum_congr rfl fun y hy => show load φ y = 1 by
    obtain ⟨x', hx', hJ⟩ := (hN y).1 hy
    exact (hS x' hx' y hJ).1, Finset.sum_const, smul_eq_mul, mul_one] at c1
  have c2 := card_closed ψ R' P (fun x hx => (mR x).2 (hR0 x hx))
    (fun x hx y h => (hP y).2 ⟨x, (mR x).1 hx, hφ y x ((hφψ y x).2 h)⟩) fun y hy x h => by
      obtain ⟨x', hx', hJ⟩ := (hP y).1 hy
      exact (mR x).2 ((hR x' hx' y hJ).2 x h)
  rw [Finset.sum_congr rfl fun y hy => show load ψ y = 1 by
    obtain ⟨x', hx', hJ⟩ := (hP y).1 hy
    exact (hR x' hx' y hJ).1, Finset.sum_const, smul_eq_mul, mul_one] at c2
  refine ⟨_, _, (Finset.univ.filter fun y => q y = none).card, R'ᶜ.disjSum P, f, g, ?_, ?_, ?_, p6,
    fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : x ∈ P
    · rw [f1 x hx] at he
      exact q1 y x ((g4 y x).1 he.symm).2
    · cases e : p x with
      | none =>
        rw [f3 x hx e] at he
        by_cases hy : y ∈ R
        · cases e' : q y with
          | none => rw [g3 y hy e'] at he; cases he
          | some x' => rw [g2 y hy x' e'] at he; cases he
        · rw [g1 y hy] at he; cases he
      | some y' =>
        rw [f2 x hx y' e] at he
        obtain ⟨rfl, -⟩ := (g5 y y').1 he.symm
        exact p1 x y e
  · have e1 := edge_bound J S' N h h δY hY fun x hx => by
      refine (Nat.le_add_right h (δX x)).trans ((hX x).ge.trans (Finset.card_le_card ?_))
      intro y hy
      have hy := (Finset.mem_filter.1 hy).2
      exact Finset.mem_filter.2 ⟨(hN y).2 ⟨x, (mS x).1 hx, hy⟩, hy⟩
    have e2 : ∑ y ∈ N, δY y ≤ ∑ y, δY y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [c1, add_mul] at e1
    omega
  · have := Finset.card_add_card_compl R'
    rw [Finset.card_disjSum]
    omega
  · rw [hu]
    exact q6 h
  · intro c hc
    rcases c with y | x
    · have hy : y ∉ R := fun h => Finset.mem_compl.1 (Finset.inl_mem_disjSum.1 hc) ((mR y).2 h)
      have e1 : (Finset.univ.filter fun x => f x = Sum.inl (Sum.inl y)).card = load p y := by
        unfold load
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f4]
        exact ⟨fun h => h.2, fun h => ⟨hpP x y h hy, h⟩⟩
      have e2 : (Finset.univ.filter fun z => g z = Sum.inl (Sum.inl y)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨y, ?_⟩
        ext z
        simp [g5, hy]
      have e3 : 0 < load φ y := by
        cases e : ψ y with
        | none => exact absurd (hR0 y e) hy
        | some x => exact load_pos ((hφψ x y).2 e)
      have e4 := p3 y
      have e5 := p4 y
      rw [e1, e2]
      refine ⟨by omega, by omega, by omega, fun h z hz => ?_, fun h => by omega⟩
      rw [((g5 z y).1 hz).1]
      exact p5 y h
    · have hx : x ∈ P := Finset.inr_mem_disjSum.1 hc
      have e1 : (Finset.univ.filter fun y => g y = Sum.inl (Sum.inr x)).card = load q x := by
        unfold load
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g4]
        exact ⟨fun h => h.2, fun h => ⟨hqR y x h hx, h⟩⟩
      have e2 : (Finset.univ.filter fun z => f z = Sum.inl (Sum.inr x)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨x, ?_⟩
        ext z
        simp [f5, hx]
      have e3 : 0 < load ψ x := by
        obtain ⟨y, -, hy⟩ := hPψ x hx
        exact load_pos hy
      have e4 := q3 x
      have e5 := q4 x
      rw [e1, e2]
      refine ⟨by omega, by omega, by omega, fun h => by omega, fun h z hz => ?_⟩
      rw [((f5 z x).1 hz).1]
      exact q5 x h
  · intro x
    by_cases hx : x ∈ P
    · exact Or.inl ⟨_, Finset.inr_mem_disjSum.2 hx, f1 x hx⟩
    · cases e : p x with
      | none => exact Or.inr ⟨a x, a1 x (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩), f3 x hx e⟩
      | some y =>
        refine Or.inl ⟨_, Finset.inl_mem_disjSum.2 (Finset.mem_compl.2 fun hy => hx ?_),
          f2 x hx y e⟩
        exact (hP x).2 ⟨y, (mR y).1 hy, p1 x y e⟩
  · intro y
    by_cases hy : y ∈ R
    · cases e : q y with
      | none => exact Or.inr ⟨b y, b1 y (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩), g3 y hy e⟩
      | some x =>
        exact Or.inl ⟨_, Finset.inr_mem_disjSum.2 ((hP x).2 ⟨y, hy, q1 y x e⟩), g2 y hy x e⟩
    · exact Or.inl ⟨_, Finset.inl_mem_disjSum.2 (Finset.mem_compl.2 fun h => hy ((mR y).1 h)),
        g1 y hy⟩
  · intro i
    refine (Finset.card_le_card fun x hx => ?_).trans (a2 i)
    have hx := (Finset.mem_filter.1 hx).2
    by_cases hxP : x ∈ P
    · rw [f1 x hxP] at hx; cases hx
    · cases e : p x with
      | none =>
        rw [f3 x hxP e] at hx
        cases hx
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩
      | some y => rw [f2 x hxP y e] at hx; cases hx
  · intro i
    refine (Finset.card_le_card fun y hy => ?_).trans (b2 i)
    have hy := (Finset.mem_filter.1 hy).2
    by_cases hyR : y ∈ R
    · cases e : q y with
      | none =>
        rw [g3 y hyR e] at hy
        cases hy
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩
      | some x => rw [g2 y hyR x e] at hy; cases hy
    · rw [g1 y hyR] at hy; cases hy

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
