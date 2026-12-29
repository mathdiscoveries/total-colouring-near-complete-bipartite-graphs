/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessCode
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessFactor
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessGraph

/-! # The names and the labels of the vertices

For the triples in `Fin q × Fin q × Fin q` the lists of the names in the reduction contain the name of
every label exactly once, and the adjacency on the names is that on the labels. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

/-- The triples of numbers below `q`. -/
abbrev Tr (q : ℕ) : Type := Fin q × Fin q × Fin q

variable {q : ℕ}

/-- The coordinate `i` of a triple. -/
def tπ (i : Fin 3) (t : Tr q) : Fin q :=
  if i.val = 0 then t.1 else if i.val = 1 then t.2.1 else t.2.2

theorem tπ_val (i : Fin 3) (t : Tr q) :
    (tπ i t).val = coord i.val t.1.val t.2.1.val t.2.2.val := by
  unfold tπ coord
  split_ifs <;> rfl

theorem pair_lt (x y : Fin q) : x.val * q + y.val < q * q := by
  have : (x.val + 1) * q ≤ q * q := Nat.mul_le_mul_right _ x.2
  rw [Nat.succ_mul] at this
  omega

/-- The number of a triple among those with the same coordinate `i`. -/
def tι (i : Fin 3) (t : Tr q) : Fin (q * q) :=
  ⟨number q i.val t.1.val t.2.1.val t.2.2.val, by unfold number; split_ifs <;> exact pair_lt _ _⟩

theorem pair_inj {x y x' y' : Fin q} (h : x.val * q + y.val = x'.val * q + y'.val) :
    x = x' ∧ y = y' := by
  have hq : 0 < q := x.pos
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.add_comm _ y.val, Nat.add_comm _ y'.val, Nat.add_mul_div_right _ _ hq,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt y.2, Nat.div_eq_of_lt y'.2, Nat.mod_eq_of_lt y.2,
    Nat.mod_eq_of_lt y'.2, Nat.zero_add] at h1 h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

theorem bijective_tr (i : Fin 3) : Bijective fun t : Tr q => (tπ i t, tι i t) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [Prod.mk.injEq, tι, Fin.mk.injEq, tπ, number] at h
  obtain ⟨h1, h2⟩ := h
  split_ifs at h1 h2 with h3 h4
  · obtain ⟨rfl, rfl⟩ := pair_inj h2; rw [h1]
  · obtain ⟨rfl, rfl⟩ := pair_inj h2; rw [h1]
  · obtain ⟨rfl, rfl⟩ := pair_inj h2; rw [h1]

/-- The name of a vertex of the gadget graph. -/
def vcode : Vtx (Tr q) (Fin q) (q * q) → Code
  | .a i t => (0, i, t.1, t.2.1, t.2.2)
  | .l i t => (1, i, t.1, t.2.1, t.2.2)
  | .c i t => (2, i, t.1, t.2.1, t.2.2)
  | .k i v j => (3, i, v, j, 0)
  | .m i v j => (4, i, v, j, 0)
  | .u i v j => (5, i, v, j, 0)

/-- The name of a label. -/
def code {nx ni : ℕ} : Lab (Vtx (Tr q) (Fin q) (q * q)) (Fin nx) (Fin ni) → Code
  | .inl w => vcode w
  | .inr (.inl _) => (6, 0, 0, 0, 0)
  | .inr (.inr (.inl j)) => (7, j, 0, 0, 0)
  | .inr (.inr (.inr j)) => (8, j, 0, 0, 0)

theorem vcode_inj : Injective (vcode : Vtx (Tr q) (Fin q) (q * q) → Code) := by
  intro w w' h
  cases w <;> cases w' <;> simp [vcode, Fin.val_inj] at h ⊢
  · exact ⟨h.1, Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)⟩
  · exact ⟨h.1, Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)⟩
  · exact ⟨h.1, Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)⟩
  · exact h
  · exact h
  · exact h

theorem vcode_lt (w : Vtx (Tr q) (Fin q) (q * q)) : (vcode w).1 < 6 := by
  cases w <;> simp [vcode]

theorem code_inj {nx ni : ℕ} : Injective (code (q := q) (nx := nx) (ni := ni)) := by
  rintro (w | ⟨⟩ | j | j) (w' | ⟨⟩ | j' | j') h
  · exact congrArg _ (vcode_inj h)
  · exact absurd (vcode_lt w) (by rw [show vcode w = _ from h]; simp [code])
  · exact absurd (vcode_lt w) (by rw [show vcode w = _ from h]; simp [code])
  · exact absurd (vcode_lt w) (by rw [show vcode w = _ from h]; simp [code])
  · exact absurd (vcode_lt w') (by rw [show vcode w' = _ from h.symm]; simp [code])
  · rfl
  · simp [code] at h
  · simp [code] at h
  · exact absurd (vcode_lt w') (by rw [show vcode w' = _ from h.symm]; simp [code])
  · simp [code] at h
  · simp only [code, Prod.mk.injEq, Fin.val_inj, true_and, and_true] at h; rw [h]
  · simp [code] at h
  · exact absurd (vcode_lt w') (by rw [show vcode w' = _ from h.symm]; simp [code])
  · simp [code] at h
  · simp [code] at h
  · simp only [code, Prod.mk.injEq, Fin.val_inj, true_and, and_true] at h; rw [h]

theorem mem_body_vcode (nx ni : ℕ) (c : Code) (hc : c.1 < 6) :
    c.2 ∈ body q nx ni c.1 ↔ ∃ w : Vtx (Tr q) (Fin q) (q * q), vcode w = c := by
  obtain ⟨t, i, x, y, z⟩ := c
  constructor
  · intro h
    simp only at hc h
    unfold body at h
    split_ifs at h with h1 h2 h3 h4 h5
    · simp only [List.mem_product, List.mem_range] at h
      obtain ⟨h4, h5, h6, h7⟩ := h
      have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨.a ⟨i, h4⟩ (⟨x, h5⟩, ⟨y, h6⟩, ⟨z, h7⟩), rfl⟩
      · exact ⟨.l ⟨i, h4⟩ (⟨x, h5⟩, ⟨y, h6⟩, ⟨z, h7⟩), rfl⟩
      · exact ⟨.c ⟨i, h4⟩ (⟨x, h5⟩, ⟨y, h6⟩, ⟨z, h7⟩), rfl⟩
    · simp only [List.mem_product, List.mem_range, List.mem_singleton] at h
      obtain ⟨h4, h5, h6, rfl⟩ := h
      have : t = 3 ∨ t = 4 := by omega
      rcases this with rfl | rfl
      · exact ⟨.k ⟨i, h4⟩ ⟨x, h5⟩ ⟨y, h6⟩, rfl⟩
      · exact ⟨.m ⟨i, h4⟩ ⟨x, h5⟩ ⟨y, h6⟩, rfl⟩
    · simp only [List.mem_product, List.mem_range, List.mem_singleton] at h
      obtain ⟨h4, h5, h6, rfl⟩ := h
      subst h3
      exact ⟨.u ⟨i, h4⟩ ⟨x, h5⟩ ⟨y, h6⟩, rfl⟩
    · omega
    · omega
    · omega
  · rintro ⟨w, hw⟩
    rw [← hw]
    cases w <;> simp [vcode, body]
    omega

theorem mem_names_six (c : Code) :
    c ∈ names 6 q 0 0 ↔ ∃ w : Vtx (Tr q) (Fin q) (q * q), vcode w = c := by
  rw [mem_names]
  constructor
  · rintro ⟨h1, h2⟩
    exact (mem_body_vcode 0 0 c h1).1 h2
  · rintro ⟨w, rfl⟩
    exact ⟨vcode_lt w, (mem_body_vcode 0 0 _ (vcode_lt w)).2 ⟨w, rfl⟩⟩

theorem mem_names_nine (nx ni : ℕ) (c : Code) : c ∈ names 9 q nx ni ↔
    ∃ l : Lab (Vtx (Tr q) (Fin q) (q * q)) (Fin nx) (Fin ni), code l = c := by
  rw [mem_names]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : c.1 < 6
    · obtain ⟨w, hw⟩ := (mem_body_vcode nx ni c h).1 h2
      exact ⟨.inl w, hw⟩
    · obtain ⟨t, i, x, y, z⟩ := c
      simp only at h h1 h2
      have : t = 6 ∨ t = 7 ∨ t = 8 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [body, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true, List.mem_singleton,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        exact ⟨hub, rfl⟩
      · simp only [body, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true,
          List.mem_product, List.mem_range, List.mem_singleton, Prod.mk.injEq] at h2
        obtain ⟨h3, rfl, rfl, rfl⟩ := h2
        exact ⟨.inr (.inr (.inl ⟨i, h3⟩)), rfl⟩
      · simp only [body, Nat.reduceLT, Nat.reduceEqDiff, ite_false,
          List.mem_product, List.mem_range, List.mem_singleton, Prod.mk.injEq] at h2
        obtain ⟨h3, rfl, rfl, rfl⟩ := h2
        exact ⟨.inr (.inr (.inr ⟨i, h3⟩)), rfl⟩
  · rintro ⟨l, rfl⟩
    rcases l with w | ⟨⟩ | j | j
    · exact ⟨(vcode_lt w).trans (by omega), (mem_body_vcode nx ni _ (vcode_lt w)).2 ⟨w, rfl⟩⟩
    · simp [code, body]
    · simp [code, body, List.mem_product]
    · simp [code, body, List.mem_product]

/-! ## The adjacency -/

/-- The adjacency of the gadget graph for the given triples `p`. -/
abbrev tgad (p : ℕ → ℕ → ℕ → Bool) : Vtx (Tr q) (Fin q) (q * q) → Vtx (Tr q) (Fin q) (q * q) → Prop :=
  gad tπ tι fun t => p t.1 t.2.1 t.2.2 = true

theorem arcB_iff (p : ℕ → ℕ → ℕ → Bool) (w w' : Vtx (Tr q) (Fin q) (q * q)) :
    arcB q p (vcode w) (vcode w') = true ↔ arc tπ tι (fun t => p t.1 t.2.1 t.2.2 = true) w w' := by
  simp only [arcB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff,
    decide_eq_false_iff_not]
  cases w <;> cases w' <;>
    simp [vcode, arc, Fin.ext_iff, Prod.ext_iff, tπ_val, tι, and_assoc]

theorem relB_iff {nx ni : ℕ} (p : ℕ → ℕ → ℕ → Bool)
    (l l' : Lab (Vtx (Tr q) (Fin q) (q * q)) (Fin nx) (Fin ni)) :
    relB q p (code l) (code l') = true ↔ rel (tgad p) l l' := by
  have big : ∀ c d : Code, 6 ≤ c.1 ∨ 6 ≤ d.1 → arcB q p c d = false := by
    intro c d h
    unfold arcB
    rcases h with h | h
    · have h0 : c.1 ≠ 0 := by omega
      have h2 : c.1 ≠ 2 := by omega
      have h3 : c.1 ≠ 3 := by omega
      simp [h0, h2, h3]
    · have h0 : d.1 ≠ 1 := by omega
      have h2 : d.1 ≠ 2 := by omega
      have h3 : d.1 ≠ 4 := by omega
      have h5 : d.1 ≠ 5 := by omega
      simp [h0, h2, h3, h5]
  have small : ∀ w : Vtx (Tr q) (Fin q) (q * q), (vcode w).1 ≠ 6 ∧ (vcode w).1 ≠ 7 ∧
      (vcode w).1 ≠ 8 := fun w => by have := vcode_lt w; omega
  have large : ∀ c d : Code, 6 ≤ c.1 ∨ 6 ≤ d.1 → (relB q p c d = true ↔
      c.1 = 6 ∧ d.1 = 7 ∨ c.1 = 7 ∧ d.1 = 6 ∨ c.1 = 8 ∧ d.1 = 8 ∧ c.2.1 = d.2.1) := by
    intro c d h
    unfold relB
    rw [big c d h, big d c h.symm]
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
  rcases l with w | ⟨⟩ | j | j <;> rcases l' with w' | ⟨⟩ | j' | j'
  · simp only [relB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, code, small, rel, tgad,
      gad, arcB_iff, false_and, or_false]
  all_goals
    rw [large _ _ (by simp [code])]
    simp [code, small, rel, Fin.ext_iff]

/-! ## Counts over the lists -/

section
variable {Z : Type} [Fintype Z] {cd : Z → Code} (hcd : Injective cd) {L : List Code}
  (hL : L.Nodup) (hmem : ∀ c, c ∈ L ↔ ∃ z, cd z = c)
include hcd hL hmem

theorem length_filter_names (g : Code → Bool) :
    (L.filter g).length = (Finset.univ.filter fun z => g (cd z) = true).card := by
  rw [← List.toFinset_card_of_nodup (hL.filter _), ← Finset.card_map ⟨cd, hcd⟩]
  congr 1
  ext c
  simp only [List.mem_toFinset, List.mem_filter, hmem, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩; exact ⟨z, h, rfl⟩
  · rintro ⟨z, h, rfl⟩; exact ⟨⟨z, rfl⟩, h⟩

theorem length_names : L.length = Fintype.card Z := by
  have := length_filter_names hcd hL hmem fun _ => true
  simpa using this

theorem sum_names (g : Code → ℕ) : (L.map g).sum = ∑ z, g (cd z) := by
  rw [← List.sum_toFinset g hL]
  have : L.toFinset = Finset.univ.map ⟨cd, hcd⟩ := by
    ext c
    simp [hmem]
  rw [this, Finset.sum_map]
  rfl

/-- The positions in the list and the labels. -/
theorem exists_positions : ∃ e : Fin L.length ≃ Z, ∀ i, cd (e i) = L[i] := by
  have h : ∀ i : Fin L.length, ∃ z, cd z = L[i] := fun i => (hmem _).1 (List.getElem_mem _)
  choose e he using h
  have hi : Injective e := fun i j hij => by
    have := (he i).symm.trans ((congrArg cd hij).trans (he j))
    exact Fin.ext ((hL.getElem_inj_iff).1 this)
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2
    ⟨hi, by rw [Fintype.card_fin, length_names hcd hL hmem]⟩), he⟩

end

theorem spareNum_eq (p : ℕ → ℕ → ℕ → Bool) :
    spareNum q p = ∑ w : Vtx (Tr q) (Fin q) (q * q), spare (tgad p) w := by
  classical
  unfold spareNum
  rw [List.length_flatMap, sum_names vcode_inj (nodup_names 6 q 0 0) mem_names_six]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [List.length_tail, length_filter_names vcode_inj (nodup_names 6 q 0 0) mem_names_six]
  unfold spare
  congr 2
  ext w'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact relB_iff (nx := 0) (ni := 0) p (.inl w) (.inl w')

theorem leafNum_eq (p : ℕ → ℕ → ℕ → Bool) : leafNum q p =
    2 * ∑ w : Vtx (Tr q) (Fin q) (q * q), spare (tgad p) w +
      Fintype.card (Cher (Tr q) (Fin q) (q * q)) + 1 := by
  unfold leafNum
  rw [spareNum_eq, length_names vcode_inj (nodup_names 6 q 0 0) mem_names_six, card_vtx]
  congr 2
  omega

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
