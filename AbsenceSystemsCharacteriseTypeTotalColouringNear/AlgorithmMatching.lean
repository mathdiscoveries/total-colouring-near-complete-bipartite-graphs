/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Toolkit.Arith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Perfect matchings in polynomial time

An auction decides whether a relation on the numbers below `n` contains a perfect matching. Every
right vertex has a price and at most one owner. In each round the first left vertex that owns nothing
takes a cheapest neighbour, also from an owner, and raises its price by one. If every left vertex owns
something, or if this first one has no neighbour, the round changes nothing. If there is a perfect
matching then no price exceeds `n`, so no vertex is free after `n ^ 2 + 1` rounds. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm

/-- The state of the auction: the price and the owner of every right vertex. -/
abbrev Auction := List (ℕ × Option ℕ)

/-- The price of `y`. -/
def price (s : Auction) (y : ℕ) : ℕ := (s.getD y (0, none)).1

/-- The owner of `y`. -/
def owner (s : Auction) (y : ℕ) : Option ℕ := (s.getD y (0, none)).2

/-- The left vertices that own nothing. -/
def free (n : ℕ) (s : Auction) : List ℕ :=
  (List.range n).filter fun x => (List.range n).all fun y => !decide (owner s y = some x)

/-- The cheapest neighbours of `x`. -/
def best (n : ℕ) (r : ℕ → ℕ → Bool) (s : Auction) (x : ℕ) : List ℕ :=
  (List.range n).filter fun y => (decide (x < n) && r x y) &&
    (List.range n).all fun y' => !r x y' || decide (price s y ≤ price s y')

/-- One round. Without a free vertex, or without a neighbour, it writes at the position `n`, which
changes nothing. -/
def bid (n : ℕ) (r : ℕ → ℕ → Bool) (s : Auction) : Auction :=
  let x := (free n s).headD n
  let y := (best n r s x).headD n
  s.set y (price s y + 1, some x)

/-- The state after `k` rounds. -/
def rounds (n : ℕ) (r : ℕ → ℕ → Bool) (k : ℕ) : Auction :=
  (bid n r)^[k] (List.replicate n (0, none))

/-- The decision: after `n ^ 2 + 1` rounds every left vertex owns a right vertex. -/
def hasPerfect (n : ℕ) (r : ℕ → ℕ → Bool) : Bool := (free n (rounds n r (n * n + 1))).isEmpty

theorem price_set {s : Auction} {y : ℕ} (hy : y < s.length) (e : ℕ × Option ℕ) (z : ℕ) :
    price (s.set y e) z = if z = y then e.1 else price s z := by
  unfold price
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : y = z
  · subst h; simp [hy]
  · simp [h, Ne.symm h]

theorem owner_set {s : Auction} {y : ℕ} (hy : y < s.length) (e : ℕ × Option ℕ) (z : ℕ) :
    owner (s.set y e) z = if z = y then e.2 else owner s z := by
  unfold owner
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : y = z
  · subst h; simp [hy]
  · simp [h, Ne.symm h]

theorem mem_free {n : ℕ} {s : Auction} {x : ℕ} :
    x ∈ free n s ↔ x < n ∧ ∀ y < n, owner s y ≠ some x := by
  simp [free]

theorem mem_best {n : ℕ} {r : ℕ → ℕ → Bool} {s : Auction} {x y : ℕ} : y ∈ best n r s x ↔
    y < n ∧ (x < n ∧ r x y = true) ∧ ∀ y' < n, r x y' = true → price s y ≤ price s y' := by
  simp only [best, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, imp_iff_not_or]

/-- What holds after `k` rounds. -/
structure Inv (n : ℕ) (r : ℕ → ℕ → Bool) (s : Auction) (k : ℕ) : Prop where
  len : s.length = n
  own : ∀ y < n, ∀ x, owner s y = some x → x < n ∧ r x y = true ∧
    ∀ y' < n, r x y' = true → price s y ≤ price s y' + 1
  inj : ∀ y < n, ∀ y' < n, ∀ x, owner s y = some x → owner s y' = some x → y = y'
  pos : ∀ y < n, 0 < price s y → ∃ x, owner s y = some x
  le : ∀ y, price s y ≤ k

/-- A round changes nothing, or a free vertex `x` buys its cheapest neighbour `y`. -/
theorem bid_cases (n : ℕ) (r : ℕ → ℕ → Bool) (s : Auction) (hs : s.length = n) :
    (bid n r s = s ∧ (free n s = [] ∨ ∃ x ∈ free n s, ∀ y < n, r x y = false)) ∨
      ∃ x ∈ free n s, ∃ y ∈ best n r s x, bid n r s = s.set y (price s y + 1, some x) := by
  unfold bid
  cases hf : free n s with
  | nil =>
    left
    refine ⟨?_, Or.inl rfl⟩
    have : best n r s n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      exact fun y hy => absurd (mem_best.1 hy).2.1.1 (lt_irrefl n)
    simp only [List.headD_nil, this]
    exact List.set_eq_of_length_le hs.le
  | cons x l =>
    simp only [List.headD_cons]
    cases hb : best n r s x with
    | nil =>
      left
      refine ⟨by simp only [List.headD_nil]; exact List.set_eq_of_length_le hs.le,
        Or.inr ⟨x, by simp, ?_⟩⟩
      by_contra hn
      push Not at hn
      obtain ⟨y, hy, hr⟩ := hn
      obtain ⟨z, hz, hm⟩ := ((Finset.range n).filter fun z => r x z = true).exists_min_image
        (price s) ⟨y, by simpa [hy] using hr⟩
      have hx : x < n := (mem_free.1 (hf ▸ List.mem_cons_self : x ∈ free n s)).1
      simp only [Finset.mem_filter, Finset.mem_range] at hz hm
      have : z ∈ best n r s x :=
        mem_best.2 ⟨hz.1, ⟨hx, hz.2⟩, fun y' h1 h2 => hm y' ⟨h1, h2⟩⟩
      simp [hb] at this
    | cons y m => right; exact ⟨x, by simp, y, by simp [hb], by simp⟩

theorem Inv.bid {n : ℕ} {r : ℕ → ℕ → Bool} {s : Auction} {k : ℕ} (h : Inv n r s k) :
    Inv n r (bid n r s) (k + 1) := by
  rcases bid_cases n r s h.len with ⟨e, -⟩ | ⟨x, hx, y, hy, e⟩
  · rw [e]
    exact ⟨h.len, h.own, h.inj, h.pos, fun y => (h.le y).trans (Nat.le_succ k)⟩
  · obtain ⟨hy0, ⟨hx0, hr⟩, hm⟩ := mem_best.1 hy
    have hfree := (mem_free.1 hx).2
    have hl : y < s.length := h.len ▸ hy0
    have hmono : ∀ z, price s z ≤ price (s.set y (price s y + 1, some x)) z := by
      intro z
      rw [price_set hl]
      split_ifs with hz
      · subst hz; exact Nat.le_succ _
      · exact le_rfl
    rw [e]
    refine ⟨by rw [List.length_set]; exact h.len, ?_, ?_, ?_, ?_⟩
    · intro z hz x' ho
      rw [owner_set hl] at ho
      rw [price_set hl]
      split_ifs at ho ⊢ with hzy
      · subst hzy
        cases ho
        exact ⟨hx0, hr, fun y' h1 h2 => Nat.succ_le_succ ((hm y' h1 h2).trans (hmono y'))⟩
      · obtain ⟨k1, k2, k3⟩ := h.own z hz x' ho
        exact ⟨k1, k2, fun y' h1 h2 => (k3 y' h1 h2).trans (Nat.succ_le_succ (hmono y'))⟩
    · intro z hz z' hz' x' ho ho'
      rw [owner_set hl] at ho ho'
      split_ifs at ho ho' with h1 h2 h2
      · rw [h1, h2]
      · cases ho; exact absurd ho' (hfree z' hz')
      · cases ho'; exact absurd ho (hfree z hz)
      · exact h.inj z hz z' hz' x' ho ho'
    · intro z hz hp
      rw [price_set hl] at hp
      rw [owner_set hl]
      split_ifs at hp ⊢ with h1
      · exact ⟨x, rfl⟩
      · exact h.pos z hz hp
    · intro z
      rw [price_set hl]
      split_ifs
      · exact Nat.succ_le_succ (h.le y)
      · exact (h.le z).trans (Nat.le_succ k)

theorem inv_rounds (n : ℕ) (r : ℕ → ℕ → Bool) (k : ℕ) : Inv n r (rounds n r k) k := by
  induction k with
  | zero =>
    have h : ∀ y, (List.replicate n ((0, none) : ℕ × Option ℕ)).getD y (0, none) = (0, none) := by
      intro y
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    have h1 : ∀ y, price (rounds n r 0) y = 0 := fun y => congrArg Prod.fst (h y)
    have h2 : ∀ y, owner (rounds n r 0) y = none := fun y => congrArg Prod.snd (h y)
    refine ⟨by simp [rounds], ?_, ?_, ?_, fun y => (h1 y).le⟩
    · intro y _ x hx; rw [h2] at hx; cases hx
    · intro y _ y' _ x hx; rw [h2] at hx; cases hx
    · intro y _ hp; rw [h1] at hp; exact absurd hp (lt_irrefl 0)
  | succ k ih =>
    rw [rounds, iterate_succ_apply']
    exact ih.bid

/-- With a perfect matching `σ`, the partner of a free vertex has a price below `n`: from one price
level to the next, the owners' partners avoid the partner of the free vertex. -/
theorem Inv.price_lt {n : ℕ} {r : ℕ → ℕ → Bool} {s : Auction} {k : ℕ} (h : Inv n r s k)
    (σ : Fin n ≃ Fin n) (hσ : ∀ i : Fin n, r i (σ i) = true) (x : Fin n)
    (hx : x.val ∈ free n s) : price s (σ x) < n := by
  classical
  let L : ℕ → Finset (Fin n) := fun j => Finset.univ.filter fun y => j ≤ price s y
  have hstep : ∀ j, j + 1 ≤ price s (σ x) → (L (j + 1)).card + 1 ≤ (L j).card := by
    intro j hj
    have h1 : ∀ y ∈ L (j + 1), ∃ z : Fin n, owner s y = some z.val := by
      intro y hy
      obtain ⟨z, hz⟩ := h.pos y y.2 (lt_of_lt_of_le (Nat.succ_pos j) (Finset.mem_filter.1 hy).2)
      exact ⟨⟨z, (h.own y y.2 z hz).1⟩, hz⟩
    have : Nonempty (Fin n) := ⟨x⟩
    choose! o ho using h1
    have hxL : σ x ∈ L j := Finset.mem_filter.2 ⟨Finset.mem_univ _, (Nat.le_succ j).trans hj⟩
    rw [← Finset.card_erase_add_one hxL]
    refine Nat.succ_le_succ (Finset.card_le_card_of_injOn (fun y => σ (o y)) ?_ ?_)
    · intro y hy
      have hy' : y ∈ L (j + 1) := hy
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => ?_,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)
      · have := ho y hy'
        rw [σ.injective e] at this
        exact (mem_free.1 hx).2 y y.2 this
      · have := (h.own y y.2 _ (ho y hy')).2.2 _ (σ (o y)).2 (hσ _)
        have := (Finset.mem_filter.1 hy').2
        change j ≤ price s (σ (o y))
        omega
    · intro y hy y' hy' e
      have e := σ.injective e
      have h1 := ho y hy
      have h2 := ho y' hy'
      rw [← e] at h2
      exact Fin.ext (h.inj y y.2 y' y'.2 _ h1 h2)
  have hall : ∀ j, j ≤ price s (σ x) → (L j).card + j ≤ n := by
    intro j
    induction j with
    | zero =>
      intro _
      have := Finset.card_le_univ (L 0)
      rwa [Fintype.card_fin] at this
    | succ j ih =>
      intro hj
      have := ih ((Nat.le_succ j).trans hj)
      have := hstep j hj
      omega
  have h1 := hall _ le_rfl
  have h2 : 0 < (L (price s (σ x))).card :=
    Finset.card_pos.2 ⟨σ x, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  omega

theorem progress {n : ℕ} {r : ℕ → ℕ → Bool} (σ : Fin n ≃ Fin n)
    (hσ : ∀ i : Fin n, r i (σ i) = true) (k : ℕ) :
    (∀ y, price (rounds n r k) y ≤ n) ∧ (free n (rounds n r k) = [] ∨
      ∑ y : Fin n, price (rounds n r k) y = k) := by
  induction k with
  | zero =>
    have h := (inv_rounds n r 0).le
    exact ⟨fun y => (h y).trans (Nat.zero_le n), Or.inr
      (Finset.sum_eq_zero fun y _ => Nat.le_zero.1 (h y))⟩
  | succ k ih =>
    have hi := inv_rounds n r k
    have e0 : rounds n r (k + 1) = bid n r (rounds n r k) := by
      rw [rounds, iterate_succ_apply']; rfl
    rw [e0]
    generalize rounds n r k = s at ih hi
    rcases bid_cases n r s hi.len with ⟨e, h1⟩ | ⟨x, hx, y, hy, e⟩
    · rw [e]
      refine ⟨ih.1, Or.inl (h1.resolve_right ?_)⟩
      rintro ⟨x, hx, h2⟩
      have := h2 _ (σ ⟨x, (mem_free.1 hx).1⟩).2
      rw [hσ ⟨x, (mem_free.1 hx).1⟩] at this
      cases this
    · obtain ⟨hy0, ⟨hx0, hr⟩, hm⟩ := mem_best.1 hy
      have hl : y < s.length := hi.len ▸ hy0
      have hlt := (hm _ (σ ⟨x, hx0⟩).2 (hσ ⟨x, hx0⟩)).trans_lt (hi.price_lt σ hσ ⟨x, hx0⟩ hx)
      rw [e]
      refine ⟨fun z => ?_, Or.inr ?_⟩
      · rw [price_set hl]
        split_ifs
        · exact hlt
        · exact ih.1 z
      · have h2 := ih.2.resolve_left (List.ne_nil_of_mem hx)
        have h3 : ∀ z : Fin n, price (s.set y (price s y + 1, some x)) z =
            price s z + if z = ⟨y, hy0⟩ then 1 else 0 := by
          intro z
          rw [price_set hl]
          by_cases hz : z.val = y
          · rw [ite_eq_left hz, ite_eq_left (Fin.ext hz), hz]
          · rw [ite_eq_right hz, ite_eq_right fun h => hz (congrArg Fin.val h), add_zero]
        simp only [h3, Finset.sum_add_distrib, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The auction decides whether there is a perfect matching. -/
theorem hasPerfect_iff (n : ℕ) (r : ℕ → ℕ → Bool) :
    hasPerfect n r = true ↔ ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, r i (σ i) = true := by
  classical
  rw [hasPerfect, List.isEmpty_iff]
  constructor
  · intro h
    have hi := inv_rounds n r (n * n + 1)
    generalize rounds n r (n * n + 1) = s at h hi
    have h1 : ∀ x : Fin n, ∃ y : Fin n, owner s y = some x.val := by
      intro x
      by_contra hn
      push Not at hn
      have : x.val ∈ free n s := mem_free.2 ⟨x.2, fun y hy => hn ⟨y, hy⟩⟩
      simp [h] at this
    choose g hg using h1
    have hinj : Injective g := by
      intro x x' e
      have h1 := hg x
      rw [e, hg x'] at h1
      exact Fin.ext (Option.some.inj h1).symm
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj),
      fun x => (hi.own _ (g x).2 _ (hg x)).2.1⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨h1, h2⟩ := progress σ hσ (n * n + 1)
    refine h2.resolve_right fun h3 => ?_
    have := Finset.sum_le_sum fun (y : Fin n) (_ : y ∈ Finset.univ) => h1 y
    rw [h3] at this
    simp at this

/-! ## Running time -/

section
variable {α : Type*} [Enc α]

theorem polyTime_bid {u : α → Unary} {r : α → ℕ → ℕ → Bool} (hu : PolyTime u)
    (hr : PolyTime fun p : (α × ℕ) × ℕ => r p.1.1 p.1.2 p.2) :
    PolyTime fun p : α × Auction => bid (u p.1).val (r p.1) p.2 := by
  have hn : PolyTime fun p : α × Auction => List.range (u p.1).val :=
    PolyTime.range (hu.comp' (PolyTime.fst PolyTime.id'))
  have hx : PolyTime fun p : α × Auction => (free (u p.1).val p.2).headD (u p.1).val := by
    unfold free owner
    refine PolyTime.headD (PolyTime.filter hn
      (PolyTime.all (hn.comp' (by with_reducible_and_instances fun_prop)) ?_)) ?_ <;>
    with_reducible_and_instances fun_prop
  have hr' : PolyTime fun p : ((α × Auction) × ℕ) × ℕ => r p.1.1.1 p.1.2 p.2 :=
    hr.comp' (f := fun p : ((α × Auction) × ℕ) × ℕ => ((p.1.1.1, p.1.2), p.2))
      (by with_reducible_and_instances fun_prop)
  have hr2 : PolyTime fun p : (((α × Auction) × ℕ) × ℕ) × ℕ => r p.1.1.1.1 p.1.1.2 p.2 :=
    hr.comp' (f := fun p : (((α × Auction) × ℕ) × ℕ) × ℕ => ((p.1.1.1.1, p.1.1.2), p.2))
      (by with_reducible_and_instances fun_prop)
  have hb : PolyTime fun p : (α × Auction) × ℕ => best (u p.1.1).val (r p.1.1) p.1.2 p.2 := by
    unfold best price
    refine PolyTime.filter (hn.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.and (PolyTime.and ?_ hr')
        (PolyTime.all (hn.comp' (by with_reducible_and_instances fun_prop))
          (PolyTime.or (PolyTime.not hr2) ?_)))
    · with_reducible_and_instances fun_prop
    · with_reducible_and_instances fun_prop
  have hy : PolyTime fun p : α × Auction => (best (u p.1).val (r p.1) p.2
      ((free (u p.1).val p.2).headD (u p.1).val)).headD (u p.1).val :=
    PolyTime.headD (hb.comp' (PolyTime.pair PolyTime.id' hx))
      (by with_reducible_and_instances fun_prop)
  unfold bid price
  exact PolyTime.set (by with_reducible_and_instances fun_prop) hy
    (PolyTime.pair (by with_reducible_and_instances fun_prop) (PolyTime.some' hx))

theorem size_rounds (n : ℕ) (r : ℕ → ℕ → Bool) (k : ℕ) :
    size (rounds n r k) ≤ 1 + n * (6 * k + 6 * n + 6) := by
  have hi := inv_rounds n r k
  generalize rounds n r k = s at hi
  have h := size_list_le (l := s) (B := 6 * k + 6 * n + 5) fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.1 he
    have h1 : price s y = (s[y]).1 := by simp [price, hy]
    have h2 : owner s y = (s[y]).2 := by simp [owner, hy]
    have h3 := size_nat_le (s[y]).1
    have h4 := hi.le y
    rw [h1] at h4
    rw [size_prod]
    cases ho : (s[y]).2 with
    | none => rw [size_none]; omega
    | some x =>
      have h5 := (hi.own y (hi.len ▸ hy) x (h2.trans ho)).1
      have h6 := size_nat_le x
      rw [size_some]; omega
  rw [hi.len] at h
  refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  omega

theorem polyTime_hasPerfect {u : α → Unary} {r : α → ℕ → ℕ → Bool} (hu : PolyTime u)
    (hr : PolyTime fun p : (α × ℕ) × ℕ => r p.1.1 p.1.2 p.2) :
    PolyTime fun a => hasPerfect (u a).val (r a) := by
  obtain ⟨q, hq⟩ := hu.size_le
  have hun : PolyTime fun a => Unary.mk (u a).val := hu
  have hN : PolyTime fun a => Unary.mk ((u a).val * (u a).val + 1) :=
    PolyTime.mk_add (PolyTime.mk_mul hun hun) (PolyTime.const' _)
  have h1 : PolyTime fun a => rounds (u a).val (r a) ((u a).val * (u a).val + 1) := by
    refine PolyTime.iterate_of_bound (g := fun a => bid (u a).val (r a))
      (u := fun a => Unary.mk ((u a).val * (u a).val + 1))
      (i := fun a => List.replicate (u a).val (0, none)) (polyTime_bid hu hr) hN
      (PolyTime.replicate hu (PolyTime.const' _)) (1 + q * (6 * (q * q + 1) + 6 * q + 6))
      fun a k hk => ?_
    have h2 := hq a
    rw [size_unary] at h2
    have h3 : (u a).val ≤ q.eval (size a) := by omega
    refine (size_rounds _ _ k).trans ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    have h4 : k ≤ (u a).val * (u a).val + 1 := hk
    gcongr
    exact h4.trans (by gcongr)
  unfold hasPerfect free owner
  have hn : PolyTime fun a => List.range (u a).val := PolyTime.range hu
  refine PolyTime.isEmpty (PolyTime.filter hn
    (PolyTime.all (hn.comp' (by with_reducible_and_instances fun_prop)) ?_))
  have h2 : PolyTime fun p : (α × ℕ) × ℕ =>
      rounds (u p.1.1).val (r p.1.1) ((u p.1.1).val * (u p.1.1).val + 1) :=
    h1.comp' (by with_reducible_and_instances fun_prop)
  with_reducible_and_instances fun_prop

end

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
end
end
