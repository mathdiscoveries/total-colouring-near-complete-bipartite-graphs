/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes

/-! # Short certificates for class systems

For fixed `h` and shortfall at most `h`, a class system with the largest number of nonempty
classes consists of single edges of `J`, except for a number of vertices that is bounded in terms of
`h`. A certificate lists the exceptional classes and the units, and asks for a perfect matching of
`J` on the other vertices. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
open Function BipGraph

variable (G : BipGraph) {C : ℕ}

/-- A certificate for `G`: exceptional classes `α`, `β` on the two sides with colours in `Fin C`,
units `SA`, `SB` with the same colours, and a perfect matching that pairs the vertices without a
colour along edges of the bipartite complement. -/
structure Certificate (α : Fin G.a → Option (Fin C)) (β : Fin G.b → Option (Fin C))
    (SA : Fin G.a → Finset (Fin C)) (SB : Fin G.b → Finset (Fin C)) : Prop where
  proper : ∀ x y c, G.adj x y → α x = some c → β y ≠ some c
  unitA : ∀ x, ∀ c ∈ SA x, α x ≠ some c
  unitB : ∀ y, ∀ c ∈ SB y, β y ≠ some c
  capA : ∀ x, (SA x).card ≤ G.deficiency (Sum.inl x)
  capB : ∀ y, (SB y).card ≤ G.deficiency (Sum.inr y)
  bal : ∀ c, (Finset.univ.filter fun x => α x = some c).card +
      (Finset.univ.filter fun x => c ∈ SA x).card =
    (Finset.univ.filter fun y => β y = some c).card + (Finset.univ.filter fun y => c ∈ SB y).card
  count : (Finset.univ.filter fun c => (∃ x, α x = some c) ∨ ∃ y, β y = some c).card +
    (Finset.univ.filter fun x => α x = none).card ≤ G.maxDeg + 1
  pairs : ∃ σ : Fin G.a ≃ Fin G.b, ∀ x, (α x = none ∧ β (σ x) = none ∧ ¬ G.adj x (σ x)) ∨
    (α x ≠ none ∧ β (σ x) ≠ none)

variable {G}

/-- A certificate gives a class system: the exceptional classes, and one class for each pair of the
matching. -/
theorem Certificate.hasClassSystem {α : Fin G.a → Option (Fin C)} {β : Fin G.b → Option (Fin C)}
    {SA : Fin G.a → Finset (Fin C)} {SB : Fin G.b → Finset (Fin C)}
    (h : Certificate G α β SA SB) : G.HasClassSystem := by
  classical
  obtain ⟨σ, hσ⟩ := h.pairs
  let used : Fin C → Prop := fun c => (∃ x, α x = some c) ∨ ∃ y, β y = some c
  let K := {c : Fin C // used c} ⊕ {x : Fin G.a // α x = none}
  have h1 : ∀ x : Fin G.a, ∃ k : K, (∀ c, α x = some c ↔ ∃ hc, k = Sum.inl ⟨c, hc⟩) ∧
      ∀ z : {x : Fin G.a // α x = none}, k = Sum.inr z ↔ z.1 = x := by
    intro x
    cases hx : α x with
    | none =>
      refine ⟨Sum.inr ⟨x, hx⟩, fun c => by simp, fun z => ?_⟩
      rw [Sum.inr.injEq, Subtype.ext_iff, eq_comm]
    | some c =>
      refine ⟨Sum.inl ⟨c, Or.inl ⟨x, hx⟩⟩, fun c' => ?_, fun z => ⟨fun h => (by cases h), ?_⟩⟩
      · constructor
        · rintro h; cases h; exact ⟨_, rfl⟩
        · rintro ⟨hc, h⟩; cases h; rfl
      · intro h; have := z.2; rw [h, hx] at this; cases this
  have h2 : ∀ y : Fin G.b, ∃ k : K, (∀ c, β y = some c ↔ ∃ hc, k = Sum.inl ⟨c, hc⟩) ∧
      ∀ z : {x : Fin G.a // α x = none}, k = Sum.inr z ↔ σ z.1 = y := by
    intro y
    cases hy : β y with
    | none =>
      have h3 : α (σ.symm y) = none := by
        rcases hσ (σ.symm y) with h | h
        · exact h.1
        · rw [σ.apply_symm_apply] at h; exact absurd hy h.2
      refine ⟨Sum.inr ⟨σ.symm y, h3⟩, fun c => by simp, fun z => ?_⟩
      rw [Sum.inr.injEq, Subtype.ext_iff, σ.symm_apply_eq, eq_comm]
    | some c =>
      refine ⟨Sum.inl ⟨c, Or.inr ⟨y, hy⟩⟩, fun c' => ?_, fun z => ⟨fun h => (by cases h), ?_⟩⟩
      · constructor
        · rintro h; cases h; exact ⟨_, rfl⟩
        · rintro ⟨hc, h⟩; cases h; rfl
      · intro h
        rcases hσ z.1 with h4 | h4
        · rw [h, hy] at h4; cases h4.2.1
        · exact absurd z.2 h4.1
  choose fA hA1 hA2 using h1
  choose fB hB1 hB2 using h2
  let pull : Finset (Fin C) → Finset K := fun S => (S.subtype used).map ⟨Sum.inl, Sum.inl_injective⟩
  have hpull : ∀ S (c : {c : Fin C // used c}), (Sum.inl c : K) ∈ pull S ↔ c.1 ∈ S := by
    intro S c
    simp only [pull, Finset.mem_map, Finset.mem_subtype, Embedding.coeFn_mk]
    exact ⟨fun ⟨c', h, h'⟩ => by cases h'; exact h, fun h => ⟨c, h, rfl⟩⟩
  have hpull' : ∀ S (z : {x : Fin G.a // α x = none}), (Sum.inr z : K) ∉ pull S := by
    intro S z hz
    simp only [pull, Finset.mem_map, Embedding.coeFn_mk] at hz
    obtain ⟨c, -, h⟩ := hz
    cases h
  have hcard : ∀ S, (pull S).card ≤ S.card := by
    intro S
    rw [Finset.card_map, Finset.card_subtype]
    exact Finset.card_filter_le _ _
  have hK : Fintype.card K ≤ G.maxDeg + 1 := by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    exact h.count
  let f : G.V → K := Sum.elim fA fB
  let S : G.V → Finset K := Sum.elim (fun x => pull (SA x)) fun y => pull (SB y)
  have oA : ∀ c : {c : Fin C // used c}, G.ownA f (Sum.inl c) =
      (Finset.univ.filter fun x => α x = some c.1).card := by
    intro c
    refine congrArg _ (Finset.filter_congr fun x _ => ?_)
    rw [hA1]
    exact ⟨fun e => ⟨c.2, e⟩, fun ⟨_, e⟩ => e⟩
  have oB : ∀ c : {c : Fin C // used c}, G.ownB f (Sum.inl c) =
      (Finset.univ.filter fun x => β x = some c.1).card := by
    intro c
    refine congrArg _ (Finset.filter_congr fun x _ => ?_)
    rw [hB1]
    exact ⟨fun e => ⟨c.2, e⟩, fun ⟨_, e⟩ => e⟩
  have uA : ∀ c : {c : Fin C // used c}, G.holdA S (Sum.inl c) =
      (Finset.univ.filter fun x => c.1 ∈ SA x).card := fun c =>
    congrArg _ (Finset.filter_congr fun x _ => hpull _ _)
  have uB : ∀ c : {c : Fin C // used c}, G.holdB S (Sum.inl c) =
      (Finset.univ.filter fun x => c.1 ∈ SB x).card := fun c =>
    congrArg _ (Finset.filter_congr fun x _ => hpull _ _)
  have rA : ∀ z : {x : Fin G.a // α x = none}, G.ownA f (Sum.inr z) = 1 := by
    intro z
    refine Finset.card_eq_one.2 ⟨z.1, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (hA2 x z).trans eq_comm
  have rB : ∀ z : {x : Fin G.a // α x = none}, G.ownB f (Sum.inr z) = 1 := by
    intro z
    refine Finset.card_eq_one.2 ⟨σ z.1, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (hB2 x z).trans eq_comm
  refine hasClassSystem_of_supplies hK f S ?_ ?_ ?_ ?_ ?_
  · intro x y hxy e
    change fA x = fB y at e
    rcases hc : fB y with c | z
    · rw [hc] at e
      exact h.proper x y c.1 hxy ((hA1 x c.1).2 ⟨c.2, e⟩) ((hB1 y c.1).2 ⟨c.2, hc⟩)
    · rw [hc] at e
      have e1 := (hA2 x z).1 e
      have e2 := (hB2 y z).1 hc
      rcases hσ z.1 with h4 | h4
      · rw [e1] at h4 e2
        rw [e2] at h4
        exact h4.2.2 hxy
      · exact h4.1 z.2
  · rintro (x | y) hm
    · change fA x ∈ pull (SA x) at hm
      rcases hc : fA x with c | z
      · rw [hc, hpull] at hm
        exact h.unitA x _ hm ((hA1 x c.1).2 ⟨c.2, hc⟩)
      · rw [hc] at hm; exact hpull' _ _ hm
    · change fB y ∈ pull (SB y) at hm
      rcases hc : fB y with c | z
      · rw [hc, hpull] at hm
        exact h.unitB y _ hm ((hB1 y c.1).2 ⟨c.2, hc⟩)
      · rw [hc] at hm; exact hpull' _ _ hm
  · rintro (x | y)
    · exact (hcard _).trans (h.capA x)
    · exact (hcard _).trans (h.capB y)
  · rintro (c | z)
    · rw [oA, oB, uB]; have := h.bal c.1; omega
    · rw [rA, rB]; exact Nat.le_add_right _ _
  · rintro (c | z)
    · rw [oA, oB, uA]; have := h.bal c.1; omega
    · rw [rA, rB]; exact Nat.le_add_right _ _

/-! ## The certificate of a largest class system -/

theorem card_filter_update_own {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (g : I → K) (i : I) (c k : K) :
    (Finset.univ.filter fun j => update g i c j = k).card + (if g i = k then 1 else 0) =
      (Finset.univ.filter fun j => g j = k).card + if c = k then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if g j = k then 1 else 0) (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, (if update g i c x = k then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, if g x = k then 1 else 0 :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, update_self]
  omega

/-- A class system in the normal form of `HasClassSystem.normal`. -/
structure Normal (f : G.V → Fin (G.maxDeg + 1)) (S : G.V → Finset (Fin (G.maxDeg + 1))) : Prop where
  proper : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y)
  own : ∀ v, f v ∉ S v
  cap : ∀ v, (S v).card ≤ G.deficiency v
  holdA : ∀ c, G.holdA S c = G.ownB f c - G.ownA f c
  holdB : ∀ c, G.holdB S c = G.ownA f c - G.ownB f c

/-- An edge can be split off a class that contains two vertices of each side, if a colour is
unused. -/
theorem Normal.split {f : G.V → Fin (G.maxDeg + 1)} {S : G.V → Finset (Fin (G.maxDeg + 1))}
    (h : Normal f S) {c c₀ : Fin (G.maxDeg + 1)} (h1 : 2 ≤ G.ownA f c) (h2 : 2 ≤ G.ownB f c)
    (h3 : G.ownA f c₀ = 0) (h4 : G.ownB f c₀ = 0) : ∃ f' : G.V → Fin (G.maxDeg + 1), Normal f' S ∧
      (Finset.univ.filter fun k => 0 < G.ownA f k + G.ownB f k).card <
        (Finset.univ.filter fun k => 0 < G.ownA f' k + G.ownB f' k).card := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.two_pos h1)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.two_pos h2)
  have hx := (Finset.mem_filter.1 hx).2
  have hy := (Finset.mem_filter.1 hy).2
  let fA := update (fun x => f (Sum.inl x)) x c₀
  let fB := update (fun y => f (Sum.inr y)) y c₀
  let f' : G.V → Fin (G.maxDeg + 1) := Sum.elim fA fB
  have eA : ∀ k, G.ownA f' k + (if c = k then 1 else 0) = G.ownA f k + if c₀ = k then 1 else 0 := by
    intro k
    have := card_filter_update_own (fun x => f (Sum.inl x)) x c₀ k
    rw [hx] at this
    exact this
  have eB : ∀ k, G.ownB f' k + (if c = k then 1 else 0) = G.ownB f k + if c₀ = k then 1 else 0 := by
    intro k
    have := card_filter_update_own (fun x => f (Sum.inr x)) y c₀ k
    rw [hy] at this
    exact this
  have nA : ∀ x, f (Sum.inl x) ≠ c₀ := fun x e =>
    absurd (Finset.card_eq_zero.1 h3 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, e⟩)
      (Finset.notMem_empty x)
  have nB : ∀ x, f (Sum.inr x) ≠ c₀ := fun x e =>
    absurd (Finset.card_eq_zero.1 h4 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, e⟩)
      (Finset.notMem_empty x)
  have sA : ∀ x, c₀ ∉ S (Sum.inl x) := fun x e => by
    have : G.holdA S c₀ = 0 := by rw [h.holdA, h4, Nat.zero_sub]
    exact absurd (Finset.card_eq_zero.1 this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, e⟩)
      (Finset.notMem_empty x)
  have sB : ∀ x, c₀ ∉ S (Sum.inr x) := fun x e => by
    have : G.holdB S c₀ = 0 := by rw [h.holdB, h3, Nat.zero_sub]
    exact absurd (Finset.card_eq_zero.1 this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, e⟩)
      (Finset.notMem_empty x)
  have hne : c ≠ c₀ := fun e => by rw [e, h3] at h1; omega
  refine ⟨f', ⟨?_, ?_, h.cap, fun k => ?_, fun k => ?_⟩, ?_⟩
  · intro x' y' hxy
    change update (fun x => f (Sum.inl x)) x c₀ x' ≠ update (fun y => f (Sum.inr y)) y c₀ y'
    by_cases e : x' = x
    · subst e
      by_cases e' : y' = y
      · subst e'
        exact absurd (hx.trans hy.symm) (h.proper _ _ hxy)
      · rw [update_self, update_of_ne e']
        exact (nB _).symm
    · rw [update_of_ne e]
      by_cases e' : y' = y
      · subst e'
        rw [update_self]
        exact nA _
      · rw [update_of_ne e']
        exact h.proper _ _ hxy
  · rintro (x' | y')
    · change update (fun x => f (Sum.inl x)) x c₀ x' ∉ _
      by_cases e : x' = x
      · subst e; rw [update_self]; exact sA _
      · rw [update_of_ne e]; exact h.own _
    · change update (fun x => f (Sum.inr x)) y c₀ y' ∉ _
      by_cases e : y' = y
      · subst e; rw [update_self]; exact sB _
      · rw [update_of_ne e]; exact h.own _
  · rw [h.holdA]; have := eA k; have := eB k; omega
  · rw [h.holdB]; have := eA k; have := eB k; omega
  · refine Finset.card_lt_card (Finset.ssubset_iff.2 ⟨c₀, by simp [h3, h4], ?_⟩)
    intro k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have a1 := eA k
    rcases Finset.mem_insert.1 hk with e | e
    · subst e
      rw [ite_eq_right hne, ite_eq_left rfl] at a1
      omega
    · have := (Finset.mem_filter.1 e).2
      by_cases e' : c = k
      · subst e'
        rw [ite_eq_left rfl] at a1
        omega
      · have a2 := eB k
        rw [ite_eq_right e'] at a1 a2
        omega

/-- The largest class systems: every class has at most one vertex on one of the sides, or every
colour is used. -/
theorem exists_largest (h : G.HasClassSystem) : ∃ (f : G.V → Fin (G.maxDeg + 1))
    (S : G.V → Finset (Fin (G.maxDeg + 1))), Normal f S ∧
      ((∀ c, G.ownA f c ≤ 1 ∨ G.ownB f c ≤ 1) ∨ ∀ c, 0 < G.ownA f c + G.ownB f c) := by
  classical
  obtain ⟨f₀, S₀, a1, a2, a3, a4, a5⟩ := h.normal
  obtain ⟨p, hp, hmax⟩ := (Finset.univ.filter fun p : (G.V → Fin (G.maxDeg + 1)) ×
      (G.V → Finset (Fin (G.maxDeg + 1))) => Normal p.1 p.2).exists_max_image
    (fun p => (Finset.univ.filter fun k => 0 < G.ownA p.1 k + G.ownB p.1 k).card)
    ⟨(f₀, S₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, a2, a3, a4, a5⟩⟩
  have hp := (Finset.mem_filter.1 hp).2
  refine ⟨p.1, p.2, hp, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨⟨c, h1, h2⟩, c₀, h3⟩ := hn
  obtain ⟨f', h4, h5⟩ := hp.split h1 h2 (c₀ := c₀) (by omega) (by omega)
  exact absurd (hmax (f', p.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)) (not_le.2 h5)

/-- A class that is neither empty nor a single edge of `J`. -/
def Exc (f : G.V → Fin (G.maxDeg + 1)) (c : Fin (G.maxDeg + 1)) : Prop :=
  0 < G.ownA f c + G.ownB f c ∧ ¬ (G.ownA f c = 1 ∧ G.ownB f c = 1)

noncomputable instance (f : G.V → Fin (G.maxDeg + 1)) : DecidablePred (Exc f) :=
  fun c => inferInstanceAs (Decidable (0 < G.ownA f c + G.ownB f c ∧
    ¬ (G.ownA f c = 1 ∧ G.ownB f c = 1)))

theorem sum_excess (hab : G.a = G.b) {f : G.V → Fin (G.maxDeg + 1)}
    {S : G.V → Finset (Fin (G.maxDeg + 1))} (hN : Normal f S) :
    ∑ x, (S (Sum.inl x)).card ≤ G.shortfall ∧ ∑ y, (S (Sum.inr y)).card ≤ G.shortfall ∧
    ∑ c, (G.ownB f c - G.ownA f c) ≤ G.shortfall ∧ ∑ c, (G.ownA f c - G.ownB f c) ≤ G.shortfall := by
  have hd := G.shortfall_eq hab
  have h1 : ∑ x, (S (Sum.inl x)).card ≤ G.shortfall :=
    hd.1 ▸ Finset.sum_le_sum fun x _ => hN.cap _
  have h2 : ∑ y, (S (Sum.inr y)).card ≤ G.shortfall :=
    hd.2 ▸ Finset.sum_le_sum fun x _ => hN.cap _
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← sum_holdA] at h1
    simpa only [hN.holdA] using h1
  · rw [← sum_holdB] at h2
    simpa only [hN.holdB] using h2

/-- In a largest class system the classes other than single edges have few vertices. -/
theorem sum_exceptional (hab : G.a = G.b) {h : ℕ} (hD : G.maxDeg + h = G.a) (hd : G.shortfall ≤ h)
    {f : G.V → Fin (G.maxDeg + 1)} {S : G.V → Finset (Fin (G.maxDeg + 1))} (hN : Normal f S)
    (hf : (∀ c, G.ownA f c ≤ 1 ∨ G.ownB f c ≤ 1) ∨ ∀ c, 0 < G.ownA f c + G.ownB f c) :
    ∑ c ∈ Finset.univ.filter (Exc f), G.ownA f c ≤ 10 * h ∧
      ∑ c ∈ Finset.univ.filter (Exc f), G.ownB f c ≤ 10 * h := by
  obtain ⟨-, -, e1, e2⟩ := sum_excess hab hN
  have hg : ∑ c, (min (G.ownA f c) (G.ownB f c) - 1) ≤ 2 * h := by
    rcases hf with hf | hf
    · rw [Finset.sum_eq_zero fun c _ => by have := hf c; omega]
      exact Nat.zero_le _
    · have k1 : ∑ c, (min (G.ownA f c) (G.ownB f c) - 1 + 1) ≤
          ∑ c, (G.ownA f c + (G.ownB f c - G.ownA f c)) :=
        Finset.sum_le_sum fun c _ => by have := hf c; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ownA] at k1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at k1
      omega
  have key : ∀ t : Fin (G.maxDeg + 1) → ℕ, (∀ c, Exc f c → t c ≤
      2 * (min (G.ownA f c) (G.ownB f c) - 1) + 3 * (G.ownB f c - G.ownA f c) +
        3 * (G.ownA f c - G.ownB f c)) →
      ∑ c ∈ Finset.univ.filter (Exc f), t c ≤ 10 * h := by
    intro t ht
    have k1 := Finset.sum_le_sum fun c (hc : c ∈ Finset.univ.filter (Exc f)) =>
      ht c (Finset.mem_filter.1 hc).2
    have k2 := Finset.sum_le_sum_of_subset (f := fun c =>
      2 * (min (G.ownA f c) (G.ownB f c) - 1) + 3 * (G.ownB f c - G.ownA f c) +
        3 * (G.ownA f c - G.ownB f c)) (Finset.filter_subset (Exc f) Finset.univ)
    refine k1.trans (k2.trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    omega
  constructor
  · refine key _ fun c hc => ?_
    obtain ⟨h1, h2⟩ := hc
    omega
  · refine key _ fun c hc => ?_
    obtain ⟨h1, h2⟩ := hc
    omega

/-- For fixed `h` and shortfall at most `h`, a class system has a certificate of bounded size. -/
theorem exists_certificate (hab : G.a = G.b) {h : ℕ} (hD : G.maxDeg + h = G.a)
    (hd : G.shortfall ≤ h) (hcs : G.HasClassSystem) :
    ∃ (α : Fin G.a → Option (Fin (20 * h))) (β : Fin G.b → Option (Fin (20 * h)))
      (SA : Fin G.a → Finset (Fin (20 * h))) (SB : Fin G.b → Finset (Fin (20 * h))),
      Certificate G α β SA SB ∧ (Finset.univ.filter fun x => α x ≠ none).card ≤ 20 * h ∧
        (Finset.univ.filter fun y => β y ≠ none).card ≤ 20 * h ∧
        ∑ x, (SA x).card ≤ 20 * h ∧ ∑ y, (SB y).card ≤ 20 * h := by
  classical
  obtain ⟨f, S, hN, hf⟩ := exists_largest hcs
  obtain ⟨z1, z2⟩ := sum_exceptional hab hD hd hN hf
  obtain ⟨e1, e2, -, -⟩ := sum_excess hab hN
  have fibA : (Finset.univ.filter fun x => Exc f (f (Sum.inl x))).card =
      ∑ c ∈ Finset.univ.filter (Exc f), G.ownA f c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => f (Sum.inl x))
      (t := Finset.univ.filter (Exc f)) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun c hc => congrArg _ ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  have fibB : (Finset.univ.filter fun x => Exc f (f (Sum.inr x))).card =
      ∑ c ∈ Finset.univ.filter (Exc f), G.ownB f c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => f (Sum.inr x))
      (t := Finset.univ.filter (Exc f)) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun c hc => congrArg _ ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  have hC : Fintype.card {c // Exc f c} ≤ Fintype.card (Fin (20 * h)) := by
    rw [Fintype.card_subtype (Exc f), Fintype.card_fin, Finset.card_eq_sum_ones]
    have h1 := Finset.sum_le_sum (f := fun _ => 1) (g := fun c => G.ownA f c + G.ownB f c)
      fun c (hc : c ∈ Finset.univ.filter (Exc f)) => (Finset.mem_filter.1 hc).2.1
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans ?_
    omega
  obtain ⟨ι⟩ := Embedding.nonempty_of_card_le hC
  let own : Fin (G.maxDeg + 1) → Option (Fin (20 * h)) := fun c =>
    if hc : Exc f c then some (ι ⟨c, hc⟩) else none
  have own_none : ∀ c, own c = none ↔ ¬ Exc f c := by
    intro c
    by_cases hc : Exc f c <;> simp [own, hc]
  have own_some : ∀ (d : {c // Exc f c}) c, own c = some (ι d) ↔ c = d.1 := by
    intro d c
    by_cases hc : Exc f c
    · simp only [own, dite_eq_left hc, Option.some.injEq, ι.injective.eq_iff]
      exact Subtype.ext_iff
    · simp only [own, dite_eq_right hc]
      exact ⟨fun h => (by cases h), fun h => absurd (h ▸ d.2) hc⟩
  have own_range : ∀ c k, own c = some k → ∃ d, ι d = k := by
    intro c k hk
    by_cases hc : Exc f c
    · simp only [own, dite_eq_left hc, Option.some.injEq] at hk; exact ⟨_, hk⟩
    · simp [own, hc] at hk
  let push : Finset (Fin (G.maxDeg + 1)) → Finset (Fin (20 * h)) := fun R =>
    (R.subtype (Exc f)).map ι
  have mem_push : ∀ R (d : {c // Exc f c}), ι d ∈ push R ↔ d.1 ∈ R := by
    intro R d
    simp only [push, Finset.mem_map' ι, Finset.mem_subtype]
  have push_range : ∀ R k, k ∈ push R → ∃ d, ι d = k := by
    intro R k hk
    obtain ⟨d, -, h⟩ := Finset.mem_map.1 hk
    exact ⟨d, h⟩
  have card_push : ∀ R, (push R).card ≤ R.card := by
    intro R
    rw [Finset.card_map, Finset.card_subtype]
    exact Finset.card_filter_le _ _
  let α : Fin G.a → Option (Fin (20 * h)) := fun x => own (f (Sum.inl x))
  let β : Fin G.b → Option (Fin (20 * h)) := fun y => own (f (Sum.inr y))
  -- the classes that are single edges
  have single : ∀ c, ¬ Exc f c → 0 < G.ownA f c + G.ownB f c → G.ownA f c = 1 ∧ G.ownB f c = 1 :=
    fun c h1 h2 => by by_contra h3; exact h1 ⟨h2, h3⟩
  have posA : ∀ x, 0 < G.ownA f (f (Sum.inl x)) := fun x =>
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have posB : ∀ x, 0 < G.ownB f (f (Sum.inr x)) := fun x =>
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have sA : ∀ x, ¬ Exc f (f (Sum.inl x)) → G.ownA f (f (Sum.inl x)) = 1 ∧
      G.ownB f (f (Sum.inl x)) = 1 := fun x hx => single _ hx (Nat.add_pos_left (posA x) _)
  have sB : ∀ x, ¬ Exc f (f (Sum.inr x)) → G.ownA f (f (Sum.inr x)) = 1 ∧
      G.ownB f (f (Sum.inr x)) = 1 := fun x hx => single _ hx (Nat.add_pos_right _ (posB x))
  have injA : ∀ x x', ¬ Exc f (f (Sum.inl x)) → f (Sum.inl x) = f (Sum.inl x') → x = x' := by
    intro x x' hx e
    refine Finset.card_le_one.1 (sA x hx).1.le x ?_ x' ?_ <;> simp [e]
  have injB : ∀ x x', ¬ Exc f (f (Sum.inr x)) → f (Sum.inr x) = f (Sum.inr x') → x = x' := by
    intro x x' hx e
    refine Finset.card_le_one.1 (sB x hx).2.le x ?_ x' ?_ <;> simp [e]
  refine ⟨α, β, fun x => push (S (Sum.inl x)), fun y => push (S (Sum.inr y)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y k hxy h1 h2
    obtain ⟨d, rfl⟩ := own_range _ _ h1
    exact hN.proper x y hxy (((own_some d _).1 h1).trans ((own_some d _).1 h2).symm)
  · intro x k hk h1
    obtain ⟨d, rfl⟩ := own_range _ _ h1
    rw [mem_push] at hk
    exact hN.own _ (((own_some d _).1 h1).symm ▸ hk)
  · intro x k hk h1
    obtain ⟨d, rfl⟩ := own_range _ _ h1
    rw [mem_push] at hk
    exact hN.own _ (((own_some d _).1 h1).symm ▸ hk)
  · exact fun x => (card_push _).trans (hN.cap _)
  · exact fun x => (card_push _).trans (hN.cap _)
  · intro k
    by_cases hk : ∃ d, ι d = k
    · obtain ⟨d, rfl⟩ := hk
      simp only [α, β, own_some, mem_push]
      have h1 := hN.holdA d.1
      have h2 := hN.holdB d.1
      change G.ownA f d.1 + G.holdA S d.1 = G.ownB f d.1 + G.holdB S d.1
      omega
    · rw [Finset.filter_false_of_mem fun x _ h => hk (own_range _ _ h),
        Finset.filter_false_of_mem fun x _ h => hk (own_range _ _ h),
        Finset.filter_false_of_mem fun x _ h => hk (push_range _ _ h),
        Finset.filter_false_of_mem fun x _ h => hk (push_range _ _ h)]
      simp
  · have h1 : (Finset.univ.filter fun c => (∃ x, α x = some c) ∨ ∃ y, β y = some c).card ≤
        (Finset.univ.filter (Exc f)).card := by
      rw [← Fintype.card_subtype (Exc f), ← Finset.card_univ, ← Finset.card_map ι]
      refine Finset.card_le_card fun k hk => ?_
      rcases (Finset.mem_filter.1 hk).2 with ⟨x, h⟩ | ⟨x, h⟩ <;>
      · obtain ⟨d, rfl⟩ := own_range _ _ h
        exact Finset.mem_map_of_mem ι (Finset.mem_univ d)
    have h2 : (Finset.univ.filter fun x => α x = none).card ≤
        (Finset.univ.filter fun c => ¬ Exc f c).card := by
      refine Finset.card_le_card_of_injOn (fun x => f (Sum.inl x)) ?_ ?_
      · intro x hx
        have := (own_none _).1 (Finset.mem_filter.1 hx).2
        simpa using this
      · intro x hx x' _ e
        exact injA x x' ((own_none _).1 (Finset.mem_filter.1 hx).2) e
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (G.maxDeg + 1)))) (Exc f)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  · have h1 : ∀ x : {x // α x = none}, ∃ y : {y // β y = none},
        f (Sum.inr y.1) = f (Sum.inl x.1) := by
      intro x
      have hx := (own_none _).1 x.2
      obtain ⟨y, hy⟩ := Finset.card_pos.1 ((sA _ hx).2 ▸ Nat.one_pos)
      have hy := (Finset.mem_filter.1 hy).2
      exact ⟨⟨y, (own_none _).2 (hy ▸ hx)⟩, hy⟩
    choose g hg using h1
    have hgb : Bijective g := by
      constructor
      · intro x x' e
        exact Subtype.ext (injA _ _ ((own_none _).1 x.2) (by rw [← hg, ← hg, e]))
      · intro y
        have hy := (own_none _).1 y.2
        obtain ⟨x, hx⟩ := Finset.card_pos.1 ((sB _ hy).1 ▸ Nat.one_pos)
        have hx := (Finset.mem_filter.1 hx).2
        refine ⟨⟨x, (own_none _).2 (hx ▸ hy)⟩, Subtype.ext ?_⟩
        have := hg ⟨x, (own_none _).2 (hx ▸ hy)⟩
        exact (injB _ _ hy (hx.symm.trans this.symm)).symm
    have hc : Fintype.card {x // ¬ α x = none} = Fintype.card {y // ¬ β y = none} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_of_bijective hgb, hab]
    let e := Fintype.equivOfCardEq hc
    refine ⟨(Equiv.sumCompl _).symm.trans
      ((Equiv.sumCongr (Equiv.ofBijective g hgb) e).trans (Equiv.sumCompl _)), fun x => ?_⟩
    by_cases hx : α x = none
    · left
      have : ((Equiv.sumCompl _).symm.trans ((Equiv.sumCongr (Equiv.ofBijective g hgb) e).trans
          (Equiv.sumCompl _))) x = (g ⟨x, hx⟩).1 := by
        simp [Equiv.sumCompl_symm_apply_of_pos, hx]
      rw [this]
      exact ⟨hx, (g ⟨x, hx⟩).2, fun ha => hN.proper _ _ ha (hg ⟨x, hx⟩).symm⟩
    · right
      have : ((Equiv.sumCompl _).symm.trans ((Equiv.sumCongr (Equiv.ofBijective g hgb) e).trans
          (Equiv.sumCompl _))) x = (e ⟨x, hx⟩).1 := by
        simp [Equiv.sumCompl_symm_apply_of_neg, hx]
      rw [this]
      exact ⟨hx, (e ⟨x, hx⟩).2⟩
  · have : (Finset.univ.filter fun x => α x ≠ none) =
        Finset.univ.filter fun x => Exc f (f (Sum.inl x)) :=
      Finset.filter_congr fun x _ => by rw [Ne, own_none, not_not]
    rw [this, fibA]; omega
  · have : (Finset.univ.filter fun x => β x ≠ none) =
        Finset.univ.filter fun x => Exc f (f (Sum.inr x)) :=
      Finset.filter_congr fun x _ => by rw [Ne, own_none, not_not]
    rw [this, fibB]; omega
  · have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => card_push (S (Sum.inl x))
    change ∑ x, (push (S (Sum.inl x))).card ≤ _
    omega
  · have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => card_push (S (Sum.inr x))
    change ∑ x, (push (S (Sum.inr x))).card ≤ _
    omega

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
end
