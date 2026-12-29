/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessGadget
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessSystem

/-! # Partitions of the gadget graph into cherries

A partition of the gadget graph into stars with three vertices exists if and only if some of the given
triples cover every element exactly once. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness
open Function

variable {T V C : Type} {Q : ℕ} [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]
  [DecidableEq C] {π : Fin 3 → T → V} {ι : Fin 3 → T → Fin Q} {mem : T → Prop}

/-- A class of three vertices with a vertex `l` that has only the neighbour `a`. -/
theorem class_of_leaf (f : Vtx T V Q → C)
    (h1 : ∀ w w', f w = f w' → sd w ≠ sd w' → gad π ι mem w w')
    (h2 : ∀ w, cnt f (f w) = 3 ∧ ∃ w', gad π ι mem w w' ∧ f w' = f w) {l a : Vtx T V Q}
    (hl : ∀ w, gad π ι mem l w → w = a) (hla : gad π ι mem l a) :
    ∃ w, w ≠ l ∧ gad π ι mem a w ∧ f w = f a ∧ f l = f a ∧
      ∀ x, f x = f a → x = l ∨ x = a ∨ x = w := by
  obtain ⟨h3, w', hw', he⟩ := h2 l
  obtain rfl := hl _ hw'
  have hne : l ≠ w' := fun h => sd_ne _ _ hla (congrArg sd h)
  have hsub : ({l, w'} : Finset (Vtx T V Q)) ⊆ Finset.univ.filter fun z => f z = f l := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simpa using he
  have hcard : ((Finset.univ.filter fun z => f z = f l) \ {l, w'}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
    unfold cnt at h3
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ x, f x = f l ∧ ¬ (x = l ∨ x = w') ↔ x = w := by
    intro x
    have := congrArg (x ∈ ·) hw
    simpa using this
  obtain ⟨k1, k2⟩ := (hmem w).2 rfl
  push Not at k2
  refine ⟨w, k2.1, h1 _ _ (he.trans k1.symm) fun hs => ?_, k1.trans he.symm, he.symm, fun x hx => ?_⟩
  · refine k2.2 (hl _ (h1 _ _ k1.symm fun hs' => ?_))
    exact sd_ne _ _ hla (hs'.trans hs.symm)
  · by_cases hx' : x = l ∨ x = w'
    · rcases hx' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hmem x).1 ⟨hx.trans he, hx'⟩))

/-- From a partition into cherries to a set of given triples that covers every element once. -/
theorem triples_of_factor (hb : ∀ i, Bijective fun t => (π i t, ι i t)) (f : Vtx T V Q → C)
    (h1 : ∀ w w', f w = f w' → sd w ≠ sd w' → gad π ι mem w w')
    (h2 : ∀ w, cnt f (f w) = 3 ∧ ∃ w', gad π ι mem w w' ∧ f w' = f w) :
    ∃ used : T → Prop, (∀ t, used t → mem t) ∧ ∀ i v, ∃! t, used t ∧ π i t = v := by
  -- the third vertex in the class of `a i t`
  have hA : ∀ i t, (f (.c i t) = f (.a i t) ∨
      f (.u i (π i t) (ι i t).castSucc) = f (.a i t) ∧ mem t) ∧
      ∀ x, f x = f (.a i t) → x = .l i t ∨ x = .a i t ∨
        (x = .c i t ∧ f (.u i (π i t) (ι i t).castSucc) ≠ f (.a i t)) ∨
        (x = .u i (π i t) (ι i t).castSucc ∧ f (.c i t) ≠ f (.a i t)) := by
    intro i t
    obtain ⟨w, hw, h3, h4, -, h5⟩ := class_of_leaf f h1 h2 (l := .l i t) (a := .a i t)
      (fun w h => gad_l h) (Or.inr ⟨rfl, rfl⟩)
    rcases gad_a h3 with rfl | rfl | ⟨rfl, hm⟩
    · exact absurd rfl hw
    · refine ⟨Or.inl h4, fun x hx => ?_⟩
      rcases h5 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨h, fun e => by simpa using h5 _ e⟩))
    · refine ⟨Or.inr ⟨h4, hm⟩, fun x hx => ?_⟩
      rcases h5 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨h, fun e => by simpa using h5 _ e⟩))
  -- the copy in the class of a connector
  have hK : ∀ i v j, ∃ j' : Fin (Q + 1), f (.u i v j') = f (.k i v j) ∧
      ∀ x, f x = f (.k i v j) → x = .m i v j ∨ x = .k i v j ∨ x = .u i v j' := by
    intro i v j
    obtain ⟨w, hw, h3, h4, -, h5⟩ := class_of_leaf f h1 h2 (l := .m i v j) (a := .k i v j)
      (fun w h => gad_m h) (Or.inr ⟨rfl, rfl, rfl⟩)
    rcases gad_k h3 with rfl | rfl | rfl
    · exact absurd rfl hw
    · exact ⟨_, h4, h5⟩
    · exact ⟨_, h4, h5⟩
  choose φ hφ1 hφ2 using hK
  have hφ : ∀ i v, Injective (φ i v) := by
    intro i v j j' h
    have h3 : f (.k i v j') = f (.k i v j) := by rw [← hφ1 i v j, ← hφ1 i v j', h]
    rcases hφ2 _ _ _ _ h3 with h | h | h <;> simp_all
  -- the three vertices `c i t` of a used triple form a class
  let used : T → Prop := fun t => ∃ i, f (.c i t) ≠ f (.a i t)
  have hc : ∀ t, used t → ∀ i, f (.c i t) ≠ f (.a i t) := by
    rintro t ⟨i0, h0⟩
    have hsep : ∀ i i', i' ≠ i → f (.c i t) = f (.c i' t) → f (.c i t) ≠ f (.a i t) := by
      intro i i' hne he h
      have := (hA i t).2 (.c i' t) (he.symm.trans h)
      simp [hne] at this
    have h3 : ∃ i', i' ≠ 1 ∧ f (.c 1 t) = f (.c i' t) := by
      obtain ⟨-, w, hw, he⟩ := h2 (.c i0 t)
      rcases gad_c hw with rfl | ⟨rfl, rfl | rfl⟩ | ⟨hi, rfl⟩
      · exact absurd he.symm h0
      · exact ⟨0, by decide, he.symm⟩
      · exact ⟨2, by decide, he.symm⟩
      · exact ⟨i0, hi, he⟩
    obtain ⟨i1, hi1, he1⟩ := h3
    have hc1 := hsep 1 i1 hi1 he1
    have hci := hsep i1 1 (Ne.symm hi1) he1.symm
    -- the third element of this class
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, w ≠ .c 1 t ∧ w ≠ .c i1 t ∧ f w = f (.c 1 t) := by
      by_contra hn
      push Not at hn
      have hs : (Finset.univ.filter fun z => f z = f (.c 1 t)) ⊆ {.c 1 t, .c i1 t} := by
        intro z hz
        have hz := (Finset.mem_filter.1 hz).2
        by_cases h : z = .c 1 t
        · simp [h]
        · by_cases h' : z = .c i1 t
          · simp [h']
          · exact absurd hz (hn z h h')
      have h4 := (Finset.card_le_card hs).trans Finset.card_le_two
      have h5 := (h2 (.c 1 t)).1
      unfold cnt at h5
      omega
    have h4 : ∃ i2, w = .c i2 t := by
      by_cases hs : sd w = sd (.c 1 t : Vtx T V Q)
      · have h6 : gad π ι mem (.c i1 t) w := h1 _ _ (he1.symm.trans hw3.symm) (by
          rw [hs]
          simp [sd, hi1])
        rcases gad_c h6 with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd (he1.symm.trans hw3.symm) hci
        · exact absurd h hi1
        · exact ⟨_, rfl⟩
      · have h6 : gad π ι mem (.c 1 t) w := h1 _ _ hw3.symm (Ne.symm hs)
        rcases gad_c h6 with rfl | ⟨-, rfl | rfl⟩ | ⟨h, -⟩
        · exact absurd hw3.symm hc1
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact absurd rfl h
    obtain ⟨i2, rfl⟩ := h4
    have k1 : i2 ≠ 1 := fun h => hw1 (by rw [h])
    have k2 : i2 ≠ i1 := fun h => hw2 (by rw [h])
    intro i
    have : i = 1 ∨ i = i1 ∨ i = i2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hc1
    · exact hci
    · exact hsep i 1 (Ne.symm k1) hw3
  have hu : ∀ t i, used t → f (.u i (π i t) (ι i t).castSucc) = f (.a i t) ∧ mem t := fun t i h =>
    (hA i t).1.resolve_left (hc t h i)
  refine ⟨used, fun t h => (hu t 0 h).2, fun i v => ?_⟩
  -- exactly one copy is not used by a connector
  have hone : ((Finset.univ.image (φ i v))ᶜ).card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ (hφ i v)]
    simp
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 hone
  have hj : ∀ j, (∀ j', φ i v j' ≠ j) ↔ j = j0 := by
    intro j
    have := congrArg (j ∈ ·) hj0
    simpa using this
  -- a used triple uses the free copy
  have huse : ∀ t, π i t = v → (used t ↔ (ι i t).castSucc = j0) := by
    rintro t rfl
    rw [← hj]
    constructor
    · intro h j' e
      have h3 := hφ1 i (π i t) j'
      rw [e, (hu t i h).1] at h3
      have := hφ2 i (π i t) j' (.a i t) h3
      simp at this
    · intro h
      obtain ⟨-, w, hw, he⟩ := h2 (.u i (π i t) (ι i t).castSucc)
      rcases gad_u hw with ⟨t', rfl, -, h3, h4⟩ | ⟨j', rfl, h3⟩
      · have : t = t' := (hb i).1 (Prod.ext h3 (Fin.castSucc_injective _ h4))
        subst this
        refine ⟨i, fun e => ?_⟩
        rcases (hA i t).2 _ he.symm with h | h | ⟨h, -⟩ | ⟨-, h⟩
        · simp at h
        · simp at h
        · simp at h
        · exact h e
      · rcases hφ2 i (π i t) j' _ he.symm with h' | h' | h'
        · simp at h'
        · simp at h'
        · exact absurd (by simpa using h'.symm) (h j')
  obtain ⟨j1, hj1⟩ : ∃ j1 : Fin Q, j1.castSucc = j0 := by
    obtain ⟨-, w, hw, he⟩ := h2 (.u i v j0)
    rcases gad_u hw with ⟨t', rfl, -, h3, h4⟩ | ⟨j', rfl, h3⟩
    · exact ⟨_, h4.symm⟩
    · rcases hφ2 i v j' _ he.symm with h' | h' | h'
      · simp at h'
      · simp at h'
      · exact absurd (by simpa using h'.symm) ((hj j0).2 rfl j')
  obtain ⟨t, ht⟩ := (hb i).2 (v, j1)
  simp only [Prod.mk.injEq] at ht
  refine ⟨t, ⟨(huse t ht.1).2 (by rw [ht.2, hj1]), ht.1⟩, ?_⟩
  rintro t' ⟨h3, h4⟩
  have h5 := (huse t' h4).1 h3
  rw [← hj1] at h5
  exact (hb i).1 (Prod.ext (h4.trans ht.1.symm) ((Fin.castSucc_injective _ h5).trans ht.2.symm))

/-- The cherries: one for each `a i t`, one for each connector, and one for each used triple, named
by its coordinate `0`. -/
abbrev Cher (T V : Type) (Q : ℕ) : Type := (Fin 3 × T) ⊕ (Fin 3 × V × Fin Q) ⊕ V

instance : DecidableEq (Cher T V Q) :=
  have : DecidableEq ((Fin 3 × V × Fin Q) ⊕ V) := inferInstance
  inferInstanceAs (DecidableEq ((Fin 3 × T) ⊕ (Fin 3 × V × Fin Q) ⊕ V))

omit [DecidableEq T] [DecidableEq V] in
theorem card_vtx : Fintype.card (Vtx T V Q) = 3 * Fintype.card (Cher T V Q) := by
  rw [Fintype.card_congr vtxEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem cnt_eq_two {Z C : Type} [Fintype Z] [DecidableEq Z] [DecidableEq C] {g : Z → C} {c : C}
    (x y : Z) (hne : x ≠ y) (h : ∀ z, g z = c ↔ z = x ∨ z = y) : cnt g c = 2 :=
  Finset.card_eq_two.2 ⟨x, y, hne, by ext z; simp [h]⟩

/-- From a set of given triples that covers every element once to a partition into cherries. The
function `z` marks the centres. -/
theorem factor_of_triples (used : T → Prop)
    (hm : ∀ t, used t → mem t) (hu : ∀ i v, ∃! t, used t ∧ π i t = v) :
    ∃ (f : Vtx T V Q → Cher T V Q) (z : Vtx T V Q → Bool),
      (∀ w w', z w = true → z w' = false → f w = f w' → gad π ι mem w w') ∧
      (∀ i, cnt (fun w => (z w, f w)) (true, i) = 1) ∧
      ∀ i, cnt (fun w => (z w, f w)) (false, i) = 2 := by
  classical
  choose s hs1 hs2 using fun i v => (hu i v).exists
  have hs3 : ∀ i t, used t → s i (π i t) = t := fun i t h =>
    (hu i (π i t)).unique ⟨hs1 _ _, hs2 _ _⟩ ⟨h, rfl⟩
  let f : Vtx T V Q → Cher T V Q := fun
    | .a i t => .inl (i, t)
    | .l i t => .inl (i, t)
    | .c i t => if used t then .inr (.inr (π 0 t)) else .inl (i, t)
    | .k i v j => .inr (.inl (i, v, j))
    | .m i v j => .inr (.inl (i, v, j))
    | .u i v j => if h : j.val < (ι i (s i v)).val then .inr (.inl (i, v, ⟨j, by omega⟩))
        else if h' : j.val = (ι i (s i v)).val then .inl (i, s i v)
        else .inr (.inl (i, v, ⟨j - 1, by omega⟩))
  let z : Vtx T V Q → Bool := fun
    | .a _ _ => true
    | .k _ _ _ => true
    | .c i t => decide (used t ∧ i = 1)
    | _ => false
  have fu : ∀ i v j i' t, f (.u i v j) = .inl (i', t) ↔
      i = i' ∧ s i v = t ∧ j.val = (ι i (s i v)).val := by
    intro i v j i' t
    simp only [f]
    split_ifs with h h'
    · simp only [false_iff, not_and]; intro _ _; omega
    · simp [h']
    · simp only [false_iff, not_and]; intro _ _; omega
  have fk : ∀ i v j i' v' j', f (.u i v j) = .inr (.inl (i', v', j')) ↔
      i = i' ∧ v = v' ∧ (j.val = j'.val ∧ j.val < (ι i (s i v)).val ∨
        j.val = j'.val + 1 ∧ (ι i (s i v)).val < j.val) := by
    intro i v j i' v' j'
    simp only [f]
    split_ifs with h h'
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega
    · simp only [false_iff, not_and]; intro _ _; omega
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega
  have fv : ∀ i v j v', f (.u i v j) ≠ .inr (.inr v') := by
    intro i v j v'
    simp only [f]
    split_ifs <;> simp
  refine ⟨f, z, ?_, ?_, ?_⟩
  · intro w w' hw hw' hf
    cases w with
    | a i t =>
      cases w' with
      | a i' t' => simp [z] at hw'
      | l i' t' => simp only [f, Sum.inl.injEq, Prod.mk.injEq] at hf; exact Or.inl hf
      | c i' t' =>
        by_cases h : used t'
        · simp [f, h] at hf
        · simp only [f, h, ite_false, Sum.inl.injEq, Prod.mk.injEq] at hf; exact Or.inl hf
      | k i' v j => simp [z] at hw'
      | m i' v j => simp [f] at hf
      | u i' v j =>
        obtain ⟨rfl, rfl, h⟩ := (fu _ _ _ _ _).1 hf.symm
        exact Or.inl ⟨rfl, hm _ (hs1 _ _), (hs2 _ _).symm, h⟩
    | k i v j =>
      cases w' with
      | a i' t' => simp [z] at hw'
      | l i' t' => simp [f] at hf
      | c i' t' => by_cases h : used t' <;> simp [f, h] at hf
      | k i' v j => simp [z] at hw'
      | m i' v j =>
        simp only [f, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hf; exact Or.inl hf
      | u i' v j' =>
        obtain ⟨rfl, rfl, h⟩ := (fk _ _ _ _ _ _).1 hf.symm
        exact Or.inl ⟨rfl, rfl, h.imp And.left And.left⟩
    | c i t =>
      simp only [z, decide_eq_true_eq] at hw
      obtain ⟨h, rfl⟩ := hw
      have e : f (.c 1 t) = .inr (.inr (π 0 t)) := by simp [f, h]
      rw [e] at hf
      cases w' with
      | a i' t' => simp [f] at hf
      | l i' t' => simp [f] at hf
      | c i' t' =>
        by_cases h' : used t'
        · simp only [f, h', ite_true, Sum.inr.injEq] at hf
          have : t = t' := by rw [← hs3 0 t h, ← hs3 0 t' h', hf]
          subst this
          simp only [z, h', true_and, decide_eq_false_iff_not] at hw'
          exact Or.inl ⟨rfl, rfl, hw'⟩
        · simp [f, h'] at hf
      | k i' v j => simp [f] at hf
      | m i' v j => simp [f] at hf
      | u i' v j => exact absurd hf.symm (fv _ _ _ _)
    | _ => simp [z] at hw
  · rintro (⟨i, t⟩ | ⟨i, v, j⟩ | v)
    · refine cnt_eq_one (.a i t) fun w => ?_
      cases w with
      | c i' t' => by_cases h : used t' <;> simp [f, z, h]
      | _ => simp [f, z]
    · refine cnt_eq_one (.k i v j) fun w => ?_
      cases w with
      | c i' t' => by_cases h : used t' <;> simp [f, z, h]
      | _ => simp [f, z]
    · refine cnt_eq_one (.c 1 (s 0 v)) fun w => ?_
      cases w with
      | c i' t' =>
        by_cases h : used t'
        · simp only [f, z, h, true_and, ite_true, Prod.mk.injEq, decide_eq_true_eq, Sum.inr.injEq,
            Vtx.c.injEq]
          refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
          · rw [← e, hs3 0 t' h]
          · rw [e, hs2]
        · simp only [f, z, h, false_and, decide_false, Prod.mk.injEq, Bool.false_eq_true, false_and,
            Vtx.c.injEq, false_iff, not_and]
          rintro - rfl
          exact h (hs1 _ _)
      | _ => simp [f, z]
  · have hz : ∀ i v j, z (.u i v j) = false := fun _ _ _ => rfl
    rintro (⟨i, t⟩ | ⟨i, v, j⟩ | v)
    · by_cases ht : used t
      · refine cnt_eq_two (.l i t) (.u i (π i t) (ι i t).castSucc) (by simp) fun w => ?_
        cases w with
        | c i' t' => by_cases h : used t' <;> simp [f, z, h]; rintro rfl rfl; exact h ht
        | u i' v j =>
          simp only [Prod.mk.injEq, hz, true_and, fu, reduceCtorEq, false_or, Vtx.u.injEq]
          constructor
          · rintro ⟨rfl, rfl, h⟩
            exact ⟨rfl, (hs2 _ _).symm, Fin.ext h⟩
          · rintro ⟨rfl, rfl, h⟩
            rw [hs3 i' t ht, h]
            exact ⟨rfl, rfl, rfl⟩
        | _ => simp [f, z]
      · refine cnt_eq_two (.l i t) (.c i t) (by simp) fun w => ?_
        cases w with
        | c i' t' =>
          by_cases h : used t'
          · simp only [f, h, ite_true, Prod.mk.injEq, reduceCtorEq, and_false, false_or,
              Vtx.c.injEq, false_iff, not_and]
            rintro - rfl
            exact ht h
          · simp [f, z, h]
        | u i' v j =>
          simp only [Prod.mk.injEq, hz, true_and, fu, reduceCtorEq, or_false, iff_false, not_and]
          rintro - rfl
          exact absurd (hs1 _ _) ht
        | _ => simp [f, z]
    · by_cases hj : j.val < (ι i (s i v)).val
      · refine cnt_eq_two (.m i v j) (.u i v j.castSucc) (by simp) fun w => ?_
        cases w with
        | c i' t' => by_cases h : used t' <;> simp [f, z, h]
        | u i' v' j' =>
          simp only [Prod.mk.injEq, hz, true_and, fk, reduceCtorEq, false_or, Vtx.u.injEq]
          constructor
          · rintro ⟨rfl, rfl, h | h⟩
            · exact ⟨rfl, rfl, Fin.ext h.1⟩
            · omega
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, Or.inl ⟨rfl, hj⟩⟩
        | _ => simp [f, z]
      · refine cnt_eq_two (.m i v j) (.u i v j.succ) (by simp) fun w => ?_
        cases w with
        | c i' t' => by_cases h : used t' <;> simp [f, z, h]
        | u i' v' j' =>
          simp only [Prod.mk.injEq, hz, true_and, fk, reduceCtorEq, false_or, Vtx.u.injEq]
          constructor
          · rintro ⟨rfl, rfl, h | h⟩
            · omega
            · exact ⟨rfl, rfl, Fin.ext h.1⟩
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, Or.inr ⟨rfl, by simp only [Fin.val_succ]; omega⟩⟩
        | _ => simp [f, z]
    · refine cnt_eq_two (.c 0 (s 0 v)) (.c 2 (s 0 v)) (by simp) fun w => ?_
      cases w with
      | c i' t' =>
        by_cases h : used t'
        · simp only [f, z, h, true_and, ite_true, Prod.mk.injEq, decide_eq_false_iff_not,
            Sum.inr.injEq, Vtx.c.injEq]
          have h3 : π 0 t' = v ↔ t' = s 0 v :=
            ⟨fun e => by rw [← e, hs3 0 t' h], fun e => by rw [e, hs2]⟩
          rw [h3]
          have h4 : ¬ i' = 1 ↔ i' = 0 ∨ i' = 2 := by omega
          rw [h4, or_and_right]
        · simp only [f, h, ite_false, Prod.mk.injEq, reduceCtorEq, and_false, Vtx.c.injEq,
            false_iff, not_or, not_and]
          exact ⟨fun _ e => h (e ▸ hs1 _ _), fun _ e => h (e ▸ hs1 _ _)⟩
      | u i' v' j' => simp [fv]
      | _ => simp [f, z]

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
