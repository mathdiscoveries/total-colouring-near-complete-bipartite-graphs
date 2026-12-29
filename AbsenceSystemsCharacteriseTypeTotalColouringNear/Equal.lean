/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes

/-! # The criterion on equal sides

Let `G` be near-complete with equal sides of size `n ≥ n₀`, where `10¹² ≤ n₀` and `PaletteBound n₀`
holds. If `G` has an absence system, then one with the least sum of the squares of the column sizes
has at most `n / 70` elements in every column. The palette theorem then realises it. This is the
sufficiency in part (2) for equal sides. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Equal

section col
variable {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]

/-- The size of the column `c`: the number of `x` with `c` in `P x`. -/
def col (P : X → Finset C) (c : C) : ℕ := (Finset.univ.filter fun x => c ∈ P x).card

/-- The family `P` in which `x` gets the colour `d` in place of `c`. -/
def rep (P : X → Finset C) (x : X) (c d : C) : X → Finset C :=
  update P x (insert d ((P x).erase c))

omit [Fintype X] in
theorem mem_rep_self {P : X → Finset C} {x : X} {c d k : C} :
    k ∈ rep P x c d x ↔ k = d ∨ (k ≠ c ∧ k ∈ P x) := by
  simp [rep]

omit [Fintype X] in
theorem rep_of_ne {P : X → Finset C} {x y : X} (h : y ≠ x) (c d : C) :
    rep P x c d y = P y := update_of_ne h _ _

omit [Fintype X] in
theorem card_rep {P : X → Finset C} {x : X} {c d : C} (hc : c ∈ P x) (hd : d ∉ P x) (y : X) :
    (rep P x c d y).card = (P y).card := by
  by_cases h : y = x
  · subst h
    rw [rep, update_self, Finset.card_insert_of_notMem fun h => hd (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hc]
  · rw [rep_of_ne h]

theorem col_rep {P : X → Finset C} {x : X} {c d : C} (hc : c ∈ P x) (hd : d ∉ P x) (k : C) :
    col (rep P x c d) k + (if k = c then 1 else 0) = col P k + if k = d then 1 else 0 := by
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  have key : ∀ Q : X → Finset C,
      col Q k = (if k ∈ Q x then 1 else 0) + ∑ y ∈ Finset.univ.erase x, if k ∈ Q y then 1 else 0 := by
    intro Q
    rw [col, Finset.card_filter,
      Finset.add_sum_erase _ (fun y => if k ∈ Q y then 1 else 0) (Finset.mem_univ x)]
  rw [key, key P, Finset.sum_congr rfl fun y hy => by rw [rep_of_ne (Finset.ne_of_mem_erase hy)]]
  simp only [mem_rep_self]
  by_cases h1 : k = c
  · subst h1
    simp [hcd, hc]
    omega
  · by_cases h2 : k = d
    · subst h2
      simp [hd, h1]
      omega
    · simp [h1, h2]

/-- Moving one occurrence from a column to one that is smaller by at least two lowers the sum of the
squares. -/
theorem sum_sq_lt [Fintype C] {u v : C → ℕ} {c i : C} (hne : c ≠ i)
    (h : ∀ k, v k + (if k = c then 1 else 0) = u k + if k = i then 1 else 0) (hu : u i + 2 ≤ u c) :
    ∑ k, v k ^ 2 < ∑ k, u k ^ 2 := by
  have hi : i ∈ (Finset.univ : Finset C).erase c :=
    Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
  have key : ∀ w : C → ℕ, ∑ k, w k ^ 2 =
      w c ^ 2 + (w i ^ 2 + ∑ k ∈ (Finset.univ.erase c).erase i, w k ^ 2) := fun w => by
    rw [Finset.add_sum_erase _ (fun k => w k ^ 2) hi,
      Finset.add_sum_erase _ (fun k => w k ^ 2) (Finset.mem_univ c)]
  rw [key, key u, Finset.sum_congr rfl fun k hk => ?_]
  · have h1 := h c
    have h2 := h i
    rw [ite_eq_left rfl, ite_eq_right hne] at h1
    rw [ite_eq_left rfl, ite_eq_right hne.symm] at h2
    obtain ⟨z, hz⟩ : ∃ z, u c = u i + 2 + z := ⟨_, (Nat.add_sub_cancel' hu).symm⟩
    have e1 : v c = u i + 1 + z := by omega
    have e2 : v i = u i + 1 := by omega
    rw [hz, e1, e2, ← add_assoc, ← add_assoc]
    refine Nat.add_lt_add_right ?_ _
    nlinarith
  · have h1 := h k
    rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
      ite_eq_right (Finset.ne_of_mem_erase hk)] at h1
    exact congrArg (· ^ 2) h1

omit [DecidableEq X] in
theorem exists_lacking {P : X → Finset C} {c i : C} (h : col P i < col P c) :
    ∃ x, c ∈ P x ∧ i ∉ P x := by
  by_contra hn
  push Not at hn
  refine absurd (Finset.card_le_card fun x hx => ?_) (not_le.2 h)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hn x (Finset.mem_filter.1 hx).2⟩

omit [DecidableEq X] in
theorem exists_of_col_pos {P : X → Finset C} {c : C} (h : 0 < col P c) : ∃ x, c ∈ P x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

omit [DecidableEq X] in
theorem col_pos {P : X → Finset C} {c : C} {x : X} (h : c ∈ P x) : 0 < col P c :=
  Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq X] in
theorem sum_col [Fintype C] (P : X → Finset C) : ∑ c, col P c = ∑ x, (P x).card :=
  (sum_card_eq_sum_count P).symm

end col

variable {X Y C : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [DecidableEq C]

/-- An absence system for the two sides `X`, `Y` and the colours `C`: `R x y` allows `x` and `y` to
have a common own colour, and `p`, `r` are the sizes of the sets. -/
structure Sys (R : X → Y → Prop) (p : X → ℕ) (r : Y → ℕ) (PA : X → Finset C) (PB : Y → Finset C)
    (fA : X → C) (fB : Y → C) : Prop where
  cardA : ∀ x, (PA x).card = p x
  cardB : ∀ y, (PB y).card = r y
  proper : ∀ x y, fA x = fB y → R x y
  memA : ∀ x, fA x ∈ PA x
  memB : ∀ y, fB y ∈ PB y
  bal : ∀ c, col PA c = col PB c

variable {R : X → Y → Prop} {p : X → ℕ} {r : Y → ℕ} {PA : X → Finset C} {PB : Y → Finset C}
  {fA : X → C} {fB : Y → C}

omit [DecidableEq X] [DecidableEq Y] [Fintype C] in
theorem Sys.swap (h : Sys R p r PA PB fA fB) : Sys (fun y x => R x y) r p PB PA fB fA :=
  ⟨h.cardB, h.cardA, fun _ _ e => h.proper _ _ e.symm, h.memB, h.memA, fun c => (h.bal c).symm⟩

/-- The sum of the squares of the column sizes of `PA` is at most that of every system with the given
data. That `PA` belongs to such a system is not part of this definition. -/
def Least (R : X → Y → Prop) (p : X → ℕ) (r : Y → ℕ) (PA : X → Finset C) : Prop :=
  ∀ (PA' : X → Finset C) (PB' : Y → Finset C) (fA' : X → C) (fB' : Y → C),
    Sys R p r PA' PB' fA' fB' → ∑ k, col PA k ^ 2 ≤ ∑ k, col PA' k ^ 2

omit [DecidableEq X] [DecidableEq Y] in
theorem Least.swap (hs : Sys R p r PA PB fA fB) (h : Least R p r PA) :
    Least (fun y x => R x y) r p PB := by
  intro PB' PA' fB' fA' h'
  have := h PA' PB' fA' fB' h'.swap
  rw [Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (hs.bal k),
    Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (h'.swap.bal k)] at this
  exact this

/-- The numerical assumptions: both sides have size `n ≥ 10¹²`, there are at least `0.99999 n` and at
most `n + 1` colours, the sets have at most `n / 10⁵ + 1` elements, and `R` has degrees at most
`n / 10⁵`. -/
structure Bounds (R : X → Y → Prop) (p : X → ℕ) (r : Y → ℕ) (C : Type*) [Fintype C] (n : ℕ) :
    Prop where
  large : 10 ^ 12 ≤ n
  cardX : Fintype.card X = n
  cardY : Fintype.card Y = n
  le_C : 99999 * n ≤ 100000 * Fintype.card C
  C_le : Fintype.card C ≤ n + 1
  hp : ∀ x, 100000 * p x ≤ n + 100000
  hr : ∀ y, 100000 * r y ≤ n + 100000
  degX : ∀ x (W : Finset Y), (∀ y ∈ W, R x y) → 100000 * W.card ≤ n
  degY : ∀ y (W : Finset X), (∀ x ∈ W, R x y) → 100000 * W.card ≤ n

omit [DecidableEq X] [DecidableEq Y] [DecidableEq C] in
theorem Bounds.swap {n : ℕ} (h : Bounds R p r C n) : Bounds (fun y x => R x y) r p C n :=
  ⟨h.large, h.cardY, h.cardX, h.le_C, h.C_le, h.hr, h.hp, h.degY, h.degX⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- There are few large columns. -/
theorem card_large {n : ℕ} (hb : Bounds R p r C n) (hs : Sys R p r PA PB fA fB) :
    100000 * (Finset.univ.filter fun k => n ≤ 140 * col PA k).card ≤ 140 * n + 14000000 := by
  have h1 : (Finset.univ.filter fun k => n ≤ 140 * col PA k).card * n ≤ 140 * ∑ k, col PA k := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have h2 : 100000 * ∑ k, col PA k ≤ n * (n + 100000) := by
    rw [sum_col, Finset.mul_sum]
    calc _ ≤ ∑ _x : X, (n + 100000) :=
          Finset.sum_le_sum fun x _ => by rw [hs.cardA]; exact hb.hp x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hb.cardX, smul_eq_mul]
  have hn : 0 < n := by have := hb.large; omega
  refine Nat.le_of_mul_le_mul_right ?_ hn
  calc _ = 100000 * ((Finset.univ.filter fun k => n ≤ 140 * col PA k).card * n) := by ring
    _ ≤ 100000 * (140 * ∑ k, col PA k) := Nat.mul_le_mul_left _ h1
    _ = 140 * (100000 * ∑ k, col PA k) := by ring
    _ ≤ 140 * (n * (n + 100000)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- In a least system a large column does not have units on both sides. -/
theorem not_units_both {n : ℕ} (hb : Bounds R p r C n) (hs : Sys R p r PA PB fA fB)
    (hl : Least R p r PA) {c : C} (hc : n < 70 * col PA c) {a : X} {b : Y} (ha : c ∈ PA a)
    (ha' : fA a ≠ c) (hb1 : c ∈ PB b) (hb' : fB b ≠ c) : False := by
  have hn := hb.large
  obtain ⟨i, hi⟩ : ∃ i, i ∉ (Finset.univ.filter fun k => n ≤ 140 * col PA k) ∪ (PA a ∪ PB b) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun k _ => h k : (Finset.univ : Finset C) ⊆ _)
    have h2 := h1.trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le (PA a) (PB b)
    have h4 := card_large hb hs
    have h5 := hb.hp a
    have h6 := hb.hr b
    have h7 := hb.le_C
    rw [← hs.cardA] at h5
    rw [← hs.cardB] at h6
    rw [Finset.card_univ] at h2
    omega
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hi
  obtain ⟨hi1, hi2, hi3⟩ := hi
  have hci : c ≠ i := fun h => hi2 (h ▸ ha)
  refine absurd (hl (rep PA a c i) (rep PB b c i) fA fB ⟨fun x => ?_, fun y => ?_, hs.proper,
    fun x => ?_, fun y => ?_, fun k => ?_⟩) (not_le.2 (sum_sq_lt hci (col_rep ha hi2) (by omega)))
  · rw [card_rep ha hi2, hs.cardA]
  · rw [card_rep hb1 hi3, hs.cardB]
  · by_cases h : x = a
    · subst h; exact mem_rep_self.2 (Or.inr ⟨ha', hs.memA x⟩)
    · rw [rep_of_ne h]; exact hs.memA x
  · by_cases h : y = b
    · subst h; exact mem_rep_self.2 (Or.inr ⟨hb', hs.memB y⟩)
    · rw [rep_of_ne h]; exact hs.memB y
  · have h1 := col_rep ha hi2 k
    have h2 := col_rep hb1 hi3 k
    have h3 := hs.bal k
    omega

/-- In a least system there is no large column in which all the absences on one side are own
colours. -/
theorem not_all_own {n : ℕ} (hb : Bounds R p r C n) (hs : Sys R p r PA PB fA fB)
    (hl : Least R p r PA) {c : C} (hc : n < 70 * col PA c) (hown : ∀ x, c ∈ PA x → fA x = c) :
    False := by
  have hn := hb.large
  have hBc : ∀ y, fB y ≠ c := by
    intro y hy
    have h1 := hb.degY y (Finset.univ.filter fun x => c ∈ PA x) fun x hx =>
      hs.proper x y ((hown x (Finset.mem_filter.1 hx).2).trans hy.symm)
    unfold col at hc
    omega
  -- a small column owns a vertex on the other side
  have hB : ∀ i, 140 * col PA i < n → ∃ y, fB y = i := by
    intro i hi
    by_contra hno
    push Not at hno
    obtain ⟨a, ha, hai⟩ := exists_lacking (P := PA) (c := c) (i := i) (by omega)
    obtain ⟨b, hb1, hbi⟩ := exists_lacking (P := PB) (c := c) (i := i)
      (by rw [← hs.bal, ← hs.bal]; omega)
    have hci : c ≠ i := fun h => hai (h ▸ ha)
    refine absurd (hl (rep PA a c i) (rep PB b c i) (update fA a i) fB ⟨fun x => ?_, fun y => ?_,
      fun x y e => ?_, fun x => ?_, fun y => ?_, fun k => ?_⟩)
      (not_le.2 (sum_sq_lt hci (col_rep ha hai) (by omega)))
    · rw [card_rep ha hai, hs.cardA]
    · rw [card_rep hb1 hbi, hs.cardB]
    · by_cases h : x = a
      · subst h; rw [update_self] at e; exact absurd e.symm (hno y)
      · rw [update_of_ne h] at e; exact hs.proper x y e
    · by_cases h : x = a
      · subst h; rw [update_self]; exact mem_rep_self.2 (Or.inl rfl)
      · rw [rep_of_ne h, update_of_ne h]; exact hs.memA x
    · by_cases h : y = b
      · subst h; exact mem_rep_self.2 (Or.inr ⟨hBc y, hs.memB y⟩)
      · rw [rep_of_ne h]; exact hs.memB y
    · have h1 := col_rep ha hai k
      have h2 := col_rep hb1 hbi k
      have h3 := hs.bal k
      omega
  -- many small columns own a single vertex, on the other side
  let L : Finset C := Finset.univ.filter fun k => n ≤ 140 * col PA k
  let W : Finset C := Finset.univ.image fA
  let ow : C → ℕ := fun k => (Finset.univ.filter fun y => fB y = k).card
  let Z : Finset C := Finset.univ.filter fun k => 2 ≤ ow k
  have hL : 100000 * L.card ≤ 140 * n + 14000000 := card_large hb hs
  have hW : W.card + col PA c ≤ n + 1 := by
    have h1 : W ⊆ insert c ((Finset.univ.filter fun x => c ∉ PA x).image fA) := by
      intro k hk
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      by_cases h : c ∈ PA x
      · rw [hown x h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using h))
    have h2 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
    have h3 := Finset.card_image_le (s := Finset.univ.filter fun x => c ∉ PA x) (f := fA)
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (fun x => c ∈ PA x)
    rw [Finset.card_univ, hb.cardX] at h4
    unfold col
    omega
  have hZ : Fintype.card C + Z.card ≤ n + L.card := by
    have h1 : ∑ k, ow k = n := by
      have := Finset.card_eq_sum_card_fiberwise (f := fB) (s := Finset.univ) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _
      rw [Finset.card_univ, hb.cardY] at this
      exact this.symm
    have h2 : ∀ k, 1 + (if k ∈ Z then 1 else 0) ≤ ow k + if k ∈ L then 1 else 0 := by
      intro k
      by_cases hk : k ∈ L
      · rw [ite_eq_left hk]
        split_ifs with h
        · have := (Finset.mem_filter.1 h).2
          omega
        · omega
      · have h3 : 0 < ow k := by
          obtain ⟨y, hy⟩ := hB k (by simpa [L] using hk)
          exact Finset.card_pos.2 ⟨y, by simpa using hy⟩
        rw [ite_eq_right hk]
        split_ifs with h
        · exact (Finset.mem_filter.1 h).2
        · omega
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset C)) => h2 k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h3
    simpa using h3
  have hC := hb.le_C
  have pick : ∀ V : Finset C, 100 * V.card ≤ n →
      ∃ i, i ∉ V ∧ i ∉ L ∧ i ∉ W ∧ i ∉ Z := by
    intro V hV
    by_contra h
    push Not at h
    have h1 : (Finset.univ : Finset C) ⊆ V ∪ (L ∪ (W ∪ Z)) := by
      intro k _
      simp only [Finset.mem_union]
      by_cases k1 : k ∈ V; · exact Or.inl k1
      by_cases k2 : k ∈ L; · exact Or.inr (Or.inl k2)
      by_cases k3 : k ∈ W; · exact Or.inr (Or.inr (Or.inl k3))
      exact Or.inr (Or.inr (Or.inr (h k k1 k2 k3)))
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le L (W ∪ Z)
    have h4 := Finset.card_union_le W Z
    rw [Finset.card_univ] at h2
    omega
  obtain ⟨i, -, hiL, hiW, hiZ⟩ := pick ∅ (by simp)
  have hiL' : 140 * col PA i < n := by simpa [L] using hiL
  obtain ⟨bi, hbi⟩ := hB i hiL'
  have hiu : ∀ y, fB y = i → y = bi := by
    intro y hy
    by_contra hne
    refine hiZ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact Finset.one_lt_card.2 ⟨y, by simpa using hy, bi, by simpa using hbi, hne⟩
  have hibi : i ∈ PB bi := hbi ▸ hs.memB bi
  obtain ⟨ai, hai⟩ := exists_of_col_pos ((hs.bal i).symm ▸ col_pos hibi)
  have hWn : ∀ k, k ∉ W → ∀ x, fA x ≠ k := fun k hk x h =>
    hk (Finset.mem_image.2 ⟨x, Finset.mem_univ _, h⟩)
  obtain ⟨j, hjV, hjL, hjW, -⟩ := pick (insert i (PA ai)) (by
    have h1 := Finset.card_insert_le i (PA ai)
    have h2 := hb.hp ai
    rw [← hs.cardA] at h2
    omega)
  have hjL' : 140 * col PA j < n := by simpa [L] using hjL
  rw [Finset.mem_insert, not_or] at hjV
  obtain ⟨hji, hjai⟩ := hjV
  obtain ⟨a, ha, hia⟩ := exists_lacking (P := PA) (c := c) (i := i) (by omega)
  obtain ⟨b, hb1, hib⟩ := exists_lacking (P := PB) (c := c) (i := i)
    (by rw [← hs.bal, ← hs.bal]; omega)
  have hci : c ≠ i := fun h => hia (h ▸ ha)
  have hcj : c ≠ j := fun h => by rw [← h] at hjL'; omega
  have hbbi : b ≠ bi := fun h => hib (h ▸ hibi)
  have haai : a ≠ ai := fun h => hia (h ▸ hai)
  have hprop : ∀ x y, update fA a i x = update fB bi j y → R x y := by
    intro x y e
    by_cases h : x = a
    · subst h
      rw [update_self] at e
      by_cases h' : y = bi
      · subst h'; rw [update_self] at e; exact absurd e.symm hji
      · rw [update_of_ne h'] at e; exact absurd (hiu y e.symm) h'
    · rw [update_of_ne h] at e
      by_cases h' : y = bi
      · subst h'; rw [update_self] at e; exact absurd e (hWn j hjW x)
      · rw [update_of_ne h'] at e; exact hs.proper x y e
  by_cases hjb : j ∈ PB bi
  · refine absurd (hl (rep PA a c i) (rep PB b c i) (update fA a i) (update fB bi j)
      ⟨fun x => ?_, fun y => ?_, hprop, fun x => ?_, fun y => ?_, fun k => ?_⟩)
      (not_le.2 (sum_sq_lt hci (col_rep ha hia) (by omega)))
    · rw [card_rep ha hia, hs.cardA]
    · rw [card_rep hb1 hib, hs.cardB]
    · by_cases h : x = a
      · subst h; rw [update_self]; exact mem_rep_self.2 (Or.inl rfl)
      · rw [rep_of_ne h, update_of_ne h]; exact hs.memA x
    · by_cases h : y = b
      · subst h
        rw [update_of_ne hbbi]
        exact mem_rep_self.2 (Or.inr ⟨hBc y, hs.memB y⟩)
      · rw [rep_of_ne h]
        by_cases h' : y = bi
        · subst h'; rw [update_self]; exact hjb
        · rw [update_of_ne h']; exact hs.memB y
    · have h1 := col_rep ha hia k
      have h2 := col_rep hb1 hib k
      have h3 := hs.bal k
      omega
  · -- `ai` and `bi` exchange `i` for `j` first
    have ha2 : c ∈ rep PA ai i j a := by rwa [rep_of_ne haai]
    have hia2 : i ∉ rep PA ai i j a := by rwa [rep_of_ne haai]
    have hb2 : c ∈ rep PB bi i j b := by rwa [rep_of_ne hbbi]
    have hib2 : i ∉ rep PB bi i j b := by rwa [rep_of_ne hbbi]
    have hcA : ∀ k, col (rep (rep PA ai i j) a c i) k + (if k = c then 1 else 0) =
        col PA k + if k = j then 1 else 0 := fun k =>
      (col_rep ha2 hia2 k).trans (col_rep hai hjai k)
    have hcB : ∀ k, col (rep (rep PB bi i j) b c i) k + (if k = c then 1 else 0) =
        col PB k + if k = j then 1 else 0 := fun k =>
      (col_rep hb2 hib2 k).trans (col_rep hibi hjb k)
    refine absurd (hl (rep (rep PA ai i j) a c i) (rep (rep PB bi i j) b c i) (update fA a i)
      (update fB bi j) ⟨fun x => ?_, fun y => ?_, hprop, fun x => ?_, fun y => ?_, fun k => ?_⟩)
      (not_le.2 (sum_sq_lt hcj hcA (by omega)))
    · rw [card_rep ha2 hia2, card_rep hai hjai, hs.cardA]
    · rw [card_rep hb2 hib2, card_rep hibi hjb, hs.cardB]
    · by_cases h : x = a
      · subst h; rw [update_self]; exact mem_rep_self.2 (Or.inl rfl)
      · rw [rep_of_ne h, update_of_ne h]
        by_cases h' : x = ai
        · subst h'; exact mem_rep_self.2 (Or.inr ⟨hWn i hiW x, hs.memA x⟩)
        · rw [rep_of_ne h']; exact hs.memA x
    · by_cases h : y = b
      · subst h
        rw [update_of_ne hbbi, mem_rep_self, rep_of_ne hbbi]
        exact Or.inr ⟨hBc y, hs.memB y⟩
      · rw [rep_of_ne h]
        by_cases h' : y = bi
        · subst h'; rw [update_self]; exact mem_rep_self.2 (Or.inl rfl)
        · rw [update_of_ne h', rep_of_ne h']; exact hs.memB y
    · have h1 := hcA k
      have h2 := hcB k
      have h3 := hs.bal k
      omega

/-- If there is a system, there is one in which every column has at most `n / 70` elements. -/
theorem exists_small {n : ℕ} (hb : Bounds R p r C n) (hs : Sys R p r PA PB fA fB) :
    ∃ (PA : X → Finset C) (PB : Y → Finset C) (fA : X → C) (fB : Y → C),
      Sys R p r PA PB fA fB ∧ ∀ c, 70 * col PA c ≤ n := by
  classical
  have hex : ∃ s : ℕ, ∃ (PA : X → Finset C) (PB : Y → Finset C) (fA : X → C) (fB : Y → C),
      Sys R p r PA PB fA fB ∧ ∑ k, col PA k ^ 2 = s := ⟨_, PA, PB, fA, fB, hs, rfl⟩
  obtain ⟨PA, PB, fA, fB, hs, he⟩ := Nat.find_spec hex
  have hl : Least R p r PA := fun PA' PB' fA' fB' h => by
    rw [he]
    exact Nat.find_min' hex ⟨PA', PB', fA', fB', h, rfl⟩
  refine ⟨PA, PB, fA, fB, hs, fun c => ?_⟩
  by_contra hc
  rw [not_le] at hc
  by_cases h1 : ∀ x, c ∈ PA x → fA x = c
  · exact not_all_own hb hs hl hc h1
  · by_cases h2 : ∀ y, c ∈ PB y → fB y = c
    · exact not_all_own hb.swap hs.swap (hl.swap hs) (by rwa [← hs.bal]) h2
    · push Not at h1 h2
      obtain ⟨a, ha, ha'⟩ := h1
      obtain ⟨b, hb1, hb'⟩ := h2
      exact not_units_both hb hs hl hc ha ha' hb1 hb'

end Equal

namespace BipGraph
variable {G : BipGraph}

theorem NearComplete.maxDeg_ge (hG : G.NearComplete) (hab : G.a = G.b) :
    99999 * G.a ≤ 100000 * G.maxDeg := by
  have h1 := hG.inl ⟨0, G.a_pos⟩
  have h2 := G.compl_deg_add_maxDeg_inl ⟨0, G.a_pos⟩
  omega

theorem NearComplete.deficiency_le (hG : G.NearComplete) (hab : G.a = G.b) (v : G.V) :
    100000 * G.deficiency v ≤ G.a := by
  have hD : G.maxDeg ≤ G.a := by
    obtain ⟨v, hv⟩ := G.exists_deg_eq_maxDeg
    rcases v with x | y
    · have := G.compl_deg_inl x; omega
    · have := G.compl_deg_inr y; omega
  rcases v with x | y
  · have h1 := hG.inl x
    have h2 := G.compl_deg_add_maxDeg_inl x
    omega
  · have h1 := hG.inr y
    have h2 := G.compl_deg_add_maxDeg_inr y
    omega

/-- Sufficiency in the criterion (2) for equal sides. -/
theorem type_one_of_absence_equal {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀)
    (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete) (hab : G.a = G.b)
    (h : G.HasAbsenceSystem) : G.chi = G.maxDeg + 1 := by
  classical
  obtain ⟨P, f, hP1, hf, hfP, hbal⟩ := h
  have hNa : G.N = G.a := by unfold N; omega
  rw [hNa] at hN
  have hDa : G.maxDeg ≤ G.a := by
    obtain ⟨v, hv⟩ := G.exists_deg_eq_maxDeg
    rcases v with x | y
    · have := G.compl_deg_inl x; omega
    · have := G.compl_deg_inr y; omega
  have hle : ∀ (n : ℕ) (i : Fin n → G.V) (c : Fin (G.maxDeg + 1)) (P : G.V → Finset _),
      (Finset.univ.filter fun x => c ∈ P (i x)).card ≤ n := fun n i c P =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hs : Equal.Sys (fun x y => ¬ G.adj x y) (fun x => G.maxDeg + 1 - G.deg (Sum.inl x))
      (fun y => G.maxDeg + 1 - G.deg (Sum.inr y)) (fun x => P (Sum.inl x)) (fun y => P (Sum.inr y))
      (fun x => f (Sum.inl x)) fun y => f (Sum.inr y) := by
    refine ⟨fun x => hP1 _, fun y => hP1 _, fun x y e ha => proper_iff.1 hf x y ha e,
      fun x => hfP _, fun y => hfP _, fun c => ?_⟩
    have h1 : G.a - Equal.col (fun x => P (Sum.inl x)) c =
      G.b - Equal.col (fun x => P (Sum.inr x)) c := hbal c
    have h2 : Equal.col (fun x => P (Sum.inl x)) c ≤ G.a := hle _ Sum.inl c P
    have h3 : Equal.col (fun x => P (Sum.inr x)) c ≤ G.b := hle _ Sum.inr c P
    omega
  have hb : Equal.Bounds (fun x y => ¬ G.adj x y) (fun x => G.maxDeg + 1 - G.deg (Sum.inl x))
      (fun y => G.maxDeg + 1 - G.deg (Sum.inr y)) (Fin (G.maxDeg + 1)) G.a := by
    refine ⟨hn.trans hN, Fintype.card_fin _, (Fintype.card_fin _).trans hab.symm, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · have := hG.maxDeg_ge hab
      rw [Fintype.card_fin]; omega
    · rw [Fintype.card_fin]; omega
    · intro x
      have h1 := hG.deficiency_le hab (Sum.inl x)
      have h2 := G.deg_add_deficiency (Sum.inl x)
      change 100000 * (G.maxDeg + 1 - G.deg (Sum.inl x)) ≤ _
      omega
    · intro x
      have h1 := hG.deficiency_le hab (Sum.inr x)
      have h2 := G.deg_add_deficiency (Sum.inr x)
      change 100000 * (G.maxDeg + 1 - G.deg (Sum.inr x)) ≤ _
      omega
    · intro x W hW
      have h1 := hG.inl x
      rw [compl_deg_inl'] at h1
      have := Finset.card_le_card (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ y, hW y hy⟩ :
        W ⊆ Finset.univ.filter fun y => ¬ G.adj x y)
      omega
    · intro y W hW
      have h1 := hG.inr y
      rw [compl_deg_inr'] at h1
      have := Finset.card_le_card (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hW x hx⟩ :
        W ⊆ Finset.univ.filter fun x => ¬ G.adj x y)
      omega
  obtain ⟨PA, PB, fA, fB, hs, hsmall⟩ := Equal.exists_small hb hs
  let P' : G.V → Finset (Fin (G.maxDeg + 1)) := Sum.elim PA PB
  have eA : ∀ c, G.absentA P' c = Equal.col PA c := fun c => rfl
  have eB : ∀ c, G.absentB P' c = Equal.col PB c := fun c => rfl
  refine type_one_of_realised (P := P') (f := Sum.elim fA fB)
    (proper_iff.2 fun x y ha e => hs.proper x y e ha) ?_ (hP G (by omega) _ _ ?_)
  · rintro (x | y); exacts [hs.memA x, hs.memB y]
  · refine ⟨fun v => ?_, Nat.le_succ _, ?_, ?_, fun c => ?_, ∅, ?_, fun c _ => ?_, ?_⟩
    · have h1 := hG.deficiency_le hab v
      have h2 := G.deg_add_deficiency v
      have h3 := hG.maxDeg_ge hab
      have : 99 * G.a ≤ 100 * G.deg v := by omega
      rw [hNa]
      have : (99 * G.a : ℚ) ≤ 100 * G.deg v := by exact_mod_cast this
      linarith
    · have : 100 * (G.maxDeg + 1) ≤ 101 * G.a := by omega
      rw [hNa]
      have : (100 * (G.maxDeg + 1 : ℕ) : ℚ) ≤ 101 * G.a := by exact_mod_cast this
      linarith
    · rintro (x | y); exacts [hs.cardA x, hs.cardB y]
    · rw [eA, eB, hs.bal, hab]
    · rw [Finset.card_empty, Nat.cast_zero]
      positivity
    · have h1 := hsmall c
      have h2 := hs.bal c
      rw [eA, eB, ← h2, hNa]
      have : (70 * Equal.col PA c : ℚ) ≤ G.a := by exact_mod_cast h1
      constructor <;> linarith
    · simp

/-- Sufficiency in the criterion for equal sides, with a class system in place of an absence
system. -/
theorem type_one_of_classSystem {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀)
    (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete) (hab : G.a = G.b)
    (h : G.HasClassSystem) : G.chi = G.maxDeg + 1 := by
  have hNa : G.N = G.a := by unfold N; omega
  refine type_one_of_absence_equal hP hn G hN hG hab
    (h.hasAbsenceSystem hab (M := G.a / 100000) (fun v => ?_) ?_)
  · have := hG.deficiency_le hab v
    omega
  · have := hG.maxDeg_ge hab
    omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
