/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularBridge
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCore

/-! # From a matching of the triples to a balanced colouring

For a triple of the matching the four squares with its coordinates are classes. For every other
triple `t` the square of the vertices `s t i` is a class, on either side, and the vertices `p t i b`
are matched to themselves. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Regular
variable {q : ℕ}

/-- The other vertex of the pair `{0, 1}` or `{2, 3}`. -/
def other (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

/-- The representative of the vertices of the same parity. -/
def parity (i : Fin 4) : Fin 4 := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1

/-- The perfect matching of the core for the matching `M`, where `τ i x` is the triple of `M` with
the coordinate `i` equal to `x`. -/
def pairing (M : Finset (Tri q)) (τ : Fin 4 → Fin q → Tri q) : Core q → Core q
  | .s t i => if t ∈ M then .p t i 0 else .s t (other i)
  | .v i x => .p (τ i x) i 1
  | .p t i b => if t ∈ M then (if b = 0 then .s t i else .v i (coord t i)) else .p t i b
  | .d => .d

/-- The representatives of the classes. -/
def repr (M : Finset (Tri q)) (τ : Fin 4 → Fin q → Tri q) : Core q → Core q
  | .s t i => if t ∈ M then .s t i else .s t (parity i)
  | .v i x => .s (τ i x) i
  | .p t i b => if t ∈ M then .p t i 0 else .p t i b
  | .d => .d

variable {M : Finset (Tri q)} {τ : Fin 4 → Fin q → Tri q}

theorem pairing_involutive (h1 : ∀ i x, τ i x ∈ M) (h2 : ∀ i x, coord (τ i x) i = x)
    (h3 : ∀ t ∈ M, ∀ i, τ i (coord t i) = t) : Involutive (pairing M τ) := by
  have ho : ∀ i, other (other i) = i := by decide
  have hb : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
  rintro (⟨t, i⟩ | ⟨i, x⟩ | ⟨t, i, b⟩ | _)
  · by_cases h : t ∈ M
    · simp [pairing, h]
    · simp [pairing, h, ho]
  · simp [pairing, h1, h2]
  · by_cases h : t ∈ M
    · by_cases h' : b = 0
      · simp [pairing, h, h']
      · simp [pairing, h, h3, hb b h']
    · simp [pairing, h]
  · rfl

theorem repr_adj {mem : Tri q → Prop} (hM : ∀ t ∈ M, mem t) (h1 : ∀ i x, τ i x ∈ M)
    (h2 : ∀ i x, coord (τ i x) i = x) (h3 : ∀ t ∈ M, ∀ i, τ i (coord t i) = t) (c c' : Core q)
    (h : repr M τ c = repr M τ c') : Adj mem c (pairing M τ c') := by
  have hp : ∀ i j : Fin 4, parity i = parity j → (i.val + (other j).val) % 2 = 1 := by decide
  have hb : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
  have sv : ∀ t i j x, repr M τ (.s t i) = repr M τ (.v j x) → t ∈ M ∧ i = j ∧ x = coord t i := by
    intro t i j x h
    by_cases ht : t ∈ M
    · simp only [repr, ite_eq_left ht, Core.s.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ht, rfl, (h2 _ _).symm⟩
    · simp only [repr, ite_eq_right ht, Core.s.injEq] at h
      exact absurd (h.1 ▸ h1 _ _) ht
  cases c with
  | s t i =>
    cases c' with
    | s t' j =>
      by_cases ht : t ∈ M <;> by_cases ht' : t' ∈ M <;>
        simp only [repr, ht, ht', ite_true, ite_false, Core.s.injEq] at h
      · obtain ⟨rfl, rfl⟩ := h
        simp only [pairing, ht, ite_true]; exact ⟨rfl, rfl⟩
      · exact absurd (h.1 ▸ ht) ht'
      · exact absurd (h.1 ▸ ht') ht
      · obtain ⟨rfl, h⟩ := h
        simp only [pairing, ht, ite_false]; exact ⟨rfl, hp _ _ h⟩
    | v j x =>
      obtain ⟨ht, rfl, rfl⟩ := sv _ _ _ _ h
      simp only [pairing, h3 t ht]; exact ⟨rfl, rfl⟩
    | p t' j b => simp only [repr] at h; split_ifs at h
    | d => simp only [repr] at h; split_ifs at h
  | v i x =>
    cases c' with
    | s t j =>
      obtain ⟨ht, rfl, rfl⟩ := sv _ _ _ _ h.symm
      simp only [pairing, ht, ite_true]; exact ⟨rfl, hM t ht, rfl⟩
    | v j y =>
      simp only [repr, Core.s.injEq] at h
      obtain ⟨h, rfl⟩ := h
      have hxy : x = y := by rw [← h2 i x, h, h2]
      subst hxy
      exact ⟨rfl, hM _ (h1 _ _), (h2 _ _).symm⟩
    | p t' j b => simp only [repr] at h; split_ifs at h
    | d => simp only [repr] at h; cases h
  | p t i b =>
    cases c' with
    | s t j => simp only [repr] at h; split_ifs at h
    | v j x => simp only [repr] at h; split_ifs at h
    | p t' j b' =>
      by_cases ht : t ∈ M <;> by_cases ht' : t' ∈ M <;>
        simp only [repr, ht, ht', ite_true, ite_false, Core.p.injEq] at h
      · obtain ⟨rfl, rfl, -⟩ := h
        by_cases hb' : b' = 0
        · simp only [pairing, ht, hb', ite_true]; exact ⟨rfl, rfl⟩
        · simp only [pairing, ht, hb', ite_true, ite_false]; exact ⟨rfl, hM t ht, rfl⟩
      · exact absurd (h.1 ▸ ht) ht'
      · exact absurd (h.1 ▸ ht') ht
      · obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [pairing, ht, ite_false]; exact ⟨rfl, rfl, rfl⟩
    | d => simp only [repr] at h; split_ifs at h
  | d =>
    cases c' with
    | s t j => simp only [repr] at h; split_ifs at h
    | v j x => simp only [repr] at h; cases h
    | p t' j b => simp only [repr] at h; split_ifs at h
    | d => trivial

/-- The vertices that represent no class. -/
def isLost (M : Finset (Tri q)) : Core q → Bool
  | .s t i => decide (t ∉ M ∧ (i = 2 ∨ i = 3))
  | .v _ _ => true
  | .p t _ b => decide (t ∈ M ∧ b = 1)
  | .d => false

/-- The set of these vertices. -/
def lost (M : Finset (Tri q)) : Finset (Core q) := Finset.univ.filter fun c => isLost M c = true

theorem repr_notMem (h1 : ∀ i x, τ i x ∈ M) (c : Core q) : repr M τ c ∉ lost M := by
  have hp : ∀ i, ¬ (parity i = 2 ∨ parity i = 3) := by decide
  unfold lost
  rw [Finset.mem_filter]
  rintro ⟨-, h⟩
  cases c with
  | s t i =>
    by_cases ht : t ∈ M
    · simp [repr, ht, isLost] at h
    · simp only [repr, ht, ite_false, isLost, decide_eq_true_eq] at h; exact hp i h.2
  | v i x => simp [repr, isLost, h1] at h
  | p t i b =>
    by_cases ht : t ∈ M
    · simp [repr, ht, isLost] at h
    · simp [repr, ht, isLost] at h
  | d => simp [repr, isLost] at h

theorem card_lost (hM : M.card = q) : (lost M).card = 2 * (q * q * q) + 6 * q := by
  classical
  have hq : M.card ≤ q * q * q := by
    refine (Finset.card_le_univ M).trans ?_
    simp [Nat.mul_assoc]
  have e1 : ∀ t : Tri q, (∑ i : Fin 4, if t ∉ M ∧ (i = 2 ∨ i = 3) then 1 else 0) +
      2 * (if t ∈ M then 1 else 0) = 2 := by
    intro t
    have h2 : (∑ i : Fin 4, if i = 2 ∨ i = 3 then 1 else 0) = 2 := by decide
    by_cases ht : t ∈ M
    · simp [ht]
    · simp only [ht, not_false_eq_true, true_and, h2, ite_false]
  have e2 : ∀ t : Tri q, (∑ _i : Fin 4, ∑ b : Fin 2, if t ∈ M ∧ b = 1 then 1 else 0) =
      4 * (if t ∈ M then 1 else 0) := by
    intro t
    by_cases ht : t ∈ M <;> simp [ht]
  have e3 : (∑ t : Tri q, if t ∈ M then 1 else 0) = q := by simp [hM]
  have e4 := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Tri q))) => e1 t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, e3] at e4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at e4
  rw [lost, Finset.card_filter, sum_core]
  simp only [isLost, decide_eq_true_eq, Bool.false_eq_true, e2, ← Finset.mul_sum, e3, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have : q * q * q = q * (q * q) := Nat.mul_assoc _ _ _
  omega

/-- A matching of the triples gives a balanced colouring with `m` colours. In the reduction
`k = degK q`, and then `m` is `n - k + 1` for `n` vertices on each side. -/
theorem exists_balanced_of_matching {R k m : ℕ} [NeZero k] {mem : Tri q → Prop} {dg : Core q → ℕ}
    (hc : M.card = q) (hM : ∀ t ∈ M, mem t) (hd : ∀ t ∈ M, ∀ u ∈ M, t ≠ u →
      t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q))
    (hk : ∀ c, dg c < k → 2 ≤ k) :
    ∃ f : Bool → Vert (Core q) R k → Fin m, Balanced (Adj mem) dg f := by
  classical
  have hinj : ∀ i, ∀ t ∈ M, ∀ u ∈ M, coord t i = coord u i → t = u := by
    intro i t ht u hu h
    by_contra hne
    have := hd t ht u hu hne
    unfold coord at h
    split_ifs at h
    exacts [this.1 h, this.2.1 h, this.2.2 h]
  have hsur : ∀ i x, ∃ t ∈ M, coord t i = x := by
    intro i x
    have : M.image (fun t => coord t i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn (hinj i), hc, Fintype.card_fin])
    exact Finset.mem_image.1 (this ▸ Finset.mem_univ x)
  choose τ h1 h2 using hsur
  have h3 : ∀ t ∈ M, ∀ i, τ i (coord t i) = t := fun t ht i => hinj i _ (h1 _ _) t ht (h2 _ _)
  exact exists_balanced (pairing_involutive h1 h2 h3) (repr_adj hM h1 h2 h3) (lost M)
    (repr_notMem h1) (by rw [card_lost hc, hm]) hk

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
