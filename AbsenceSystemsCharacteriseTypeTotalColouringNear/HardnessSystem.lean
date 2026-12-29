/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessStars
public import Mathlib.Data.Fintype.Sigma

/-! # A class system from a partition into cherries

The converse part of the count of classes: a partition of `W` into cherries gives own colours and
units for the graph of the reduction. Every cherry is used once with its centre on either side. The
leaves of a hub form one class with that hub, pure pairs, one for each unit in the copy of `W`, and
pure single classes. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

variable {W X I Ch : Type} [Fintype W] [Fintype X] [Fintype I] [Fintype Ch] [DecidableEq W]
  [DecidableEq I] [DecidableEq Ch] {E : W → W → Prop}

/-- The units on one copy of `W`. -/
abbrev Units (E : W → W → Prop) : Type := Σ w : W, Fin (spare E w)

/-- The classes: the cherries with their centre on a given side, the stars of the two hubs, the
isolated edges, and the pure classes of a side. -/
abbrev Cls (I Ch : Type) (E : W → W → Prop) : Type :=
  (Bool × Ch) ⊕ Bool ⊕ I ⊕ (Bool × (Units E ⊕ Ch))

noncomputable instance : DecidableEq (Cls I Ch E) :=
  have : DecidableEq (I ⊕ (Bool × (Units E ⊕ Ch))) := inferInstance
  have : DecidableEq (Bool ⊕ I ⊕ (Bool × (Units E ⊕ Ch))) := inferInstance
  inferInstanceAs (DecidableEq ((Bool × Ch) ⊕ Bool ⊕ I ⊕ (Bool × (Units E ⊕ Ch))))

/-- The class of a leaf: one leaf goes to the hub, and the others form pairs and single classes. -/
def leafCls (b : Bool) : Unit ⊕ (Bool × Units E) ⊕ Ch → Cls I Ch E
  | .inl _ => .inr (.inl (!b))
  | .inr (.inl p) => .inr (.inr (.inr (b, .inl p.2)))
  | .inr (.inr i) => .inr (.inr (.inr (b, .inr i)))

/-- The class of a label on the side `b`, where `true` stands for `A`. -/
def cls (f : W → Ch) (z : W → Bool) (e : X ≃ Unit ⊕ (Bool × Units E) ⊕ Ch) (b : Bool) :
    Lab W X I → Cls I Ch E
  | .inl w => .inl (z w == b, f w)
  | .inr (.inl _) => .inr (.inl b)
  | .inr (.inr (.inl x)) => leafCls b (e x)
  | .inr (.inr (.inr i)) => .inr (.inr (.inl i))

/-- The units of a label on the side `b`. -/
noncomputable def sup (E : W → W → Prop) (b : Bool) : Lab W X I → Finset (Cls I Ch E)
  | .inl w => Finset.univ.image fun k => .inr (.inr (.inr (!b, .inl ⟨w, k⟩)))
  | .inr (.inl _) => (Finset.univ.image fun i => .inl (b, i)) ∪
      Finset.univ.image fun j => .inr (.inr (.inr (!b, j)))
  | .inr (.inr _) => ∅

theorem cnt_equiv {Z Z' C : Type} [Fintype Z] [Fintype Z'] [DecidableEq C] (e : Z ≃ Z')
    (g : Z' → C) (c : C) : cnt (fun z => g (e z)) c = cnt g c := by
  simp only [cnt, Finset.card_filter]
  exact Equiv.sum_comp e fun z => if g z = c then 1 else 0

theorem cnt_eq_one {Z C : Type} [Fintype Z] [DecidableEq C] {g : Z → C} {c : C} (z : Z)
    (h : ∀ z', g z' = c ↔ z' = z) : cnt g c = 1 :=
  Finset.card_eq_one.2 ⟨z, by ext z'; simp [h]⟩

theorem cnt_congr {Z C C' : Type} [Fintype Z] [DecidableEq C] [DecidableEq C'] {g : Z → C}
    {g' : Z → C'} {c : C} {c' : C'} (h : ∀ z, g z = c ↔ g' z = c') : cnt g c = cnt g' c' := by
  simp only [cnt, h]

variable (f : W → Ch) (z : W → Bool) (e : X ≃ Unit ⊕ (Bool × Units E) ⊕ Ch)

omit [Fintype X] [Fintype I] [Fintype Ch] [DecidableEq W] [DecidableEq I] [DecidableEq Ch] in
theorem cls_rel (hz : ∀ w w', z w = true → z w' = false → f w = f w' → E w w')
    (hE : ∀ w w', E w w' → E w' w) (x y : Lab W X I)
    (h : cls f z e true x = cls f z e false y) : rel E x y := by
  rcases x with w | ⟨⟩ | j | i <;> rcases y with v | ⟨⟩ | j' | i'
  · simp only [cls, Sum.inl.injEq, Prod.mk.injEq] at h
    cases hw : z w <;> cases hv : z v <;> simp only [hw, hv] at h
    · exact absurd h.1 (by decide)
    · exact hE _ _ (hz _ _ hv hw h.2.symm)
    · exact hz _ _ hw hv h.2
    · exact absurd h.1 (by decide)
  · simp [cls] at h
  · simp only [cls] at h
    rcases he : e j' with ⟨⟩ | p | i <;> simp [he, leafCls] at h
  · simp [cls] at h
  · simp [cls] at h
  · simp [cls] at h
  · trivial
  · simp [cls] at h
  · simp only [cls] at h
    rcases he : e j with ⟨⟩ | p | i <;> simp [he, leafCls] at h
  · trivial
  · simp only [cls] at h
    rcases he : e j with ⟨⟩ | p | i <;> rcases he' : e j' with ⟨⟩ | p' | i' <;>
      simp [he, he', leafCls] at h
  · simp only [cls] at h
    rcases he : e j with ⟨⟩ | p | i <;> simp [he, leafCls] at h
  · simp [cls] at h
  · simp [cls] at h
  · simp only [cls] at h
    rcases he : e j' with ⟨⟩ | p | i <;> simp [he, leafCls] at h
  · have h' : i = i' := by simpa [cls] using h
    exact h'

omit [Fintype X] [Fintype I] in
theorem cls_notMem_sup (b : Bool) (x : Lab W X I) : cls f z e b x ∉ sup E b x := by
  rcases x with w | ⟨⟩ | j | i <;> simp [cls, sup]

omit [Fintype X] [Fintype I] in
theorem card_sup_core (b : Bool) (w : W) :
    (sup E b (.inl w : Lab W X I) : Finset (Cls I Ch E)).card ≤ spare E w :=
  Finset.card_image_le.trans (by simp)

omit [Fintype X] [Fintype I] in
theorem card_sup_hub (b : Bool) (hr : Fintype.card Ch ≤ ∑ w, spare E w) :
    (sup E b (hub : Lab W X I) : Finset (Cls I Ch E)).card ≤
      2 * ∑ w, spare E w + Fintype.card Ch := by
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans ?_)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  omega

omit [DecidableEq W] [DecidableEq I] [DecidableEq Ch] in
include e in
theorem card_cls (hW : Fintype.card W = 3 * Fintype.card Ch) :
    Fintype.card (Cls I Ch E) = Fintype.card (Lab W X I) := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_unit] at h ⊢
  rw [h, hW]
  ring

/-- Every class has at least its excess on the side `b` as units on the other side. -/
theorem supply (h1 : ∀ i, cnt (fun w => (z w, f w)) (true, i) = 1)
    (h2 : ∀ i, cnt (fun w => (z w, f w)) (false, i) = 2) (b : Bool) (c : Cls I Ch E) :
    cnt (cls f z e b : Lab W X I → _) c ≤ cnt (cls f z e (!b) : Lab W X I → _) c +
      (Finset.univ.filter fun y : Lab W X I => c ∈ sup E (!b) y).card := by
  have hub_leaf : ∀ b c, cnt (fun x => cls f z e b (.inr (.inr (.inl x)) : Lab W X I)) c =
      cnt (leafCls b : _ → Cls I Ch E) c := fun b c => cnt_equiv e (leafCls b) c
  rcases c with ⟨x, i⟩ | x | i | ⟨x, j⟩
  · -- cherries
    have key : ∀ b, cnt (cls f z e b : Lab W X I → _) (.inl (x, i)) =
        cnt (fun w => (z w, f w)) (x == b, i) := by
      intro b
      have k3 : cnt (leafCls b : _ → Cls I Ch E) (.inl (x, i)) = 0 :=
        cnt_eq_zero (by rintro (⟨⟩ | p | i) <;> simp [leafCls])
      have k4 : cnt (fun i => cls f z e b (.inr (.inr (.inr i)) : Lab W X I)) (.inl (x, i)) = 0 :=
        cnt_eq_zero (by intro i; simp [cls])
      rw [cnt_lab, hub_leaf, k3, k4]
      simp only [cls, reduceCtorEq, ite_false, add_zero]
      refine cnt_congr fun w => ?_
      cases z w <;> cases b <;> cases x <;> simp
    rw [key, key]
    by_cases hx : x = b
    · subst hx
      have : (x == !x) = false := by cases x <;> rfl
      rw [beq_self_eq_true, this, h1, h2]
      omega
    · have hx : x = !b := by cases x <;> cases b <;> simp_all
      subst hx
      have : ((!b) == b) = false := by cases b <;> rfl
      rw [beq_self_eq_true, this, h1, h2]
      have : 0 < (Finset.univ.filter fun y : Lab W X I =>
          (.inl (!b, i) : Cls I Ch E) ∈ sup E (!b) y).card :=
        Finset.card_pos.2 ⟨hub, by simp [sup]⟩
      omega
  · -- the stars of the hubs
    have key : ∀ b, cnt (cls f z e b : Lab W X I → _) (.inr (.inl x)) = 1 := by
      intro b
      have k1 : cnt (fun w => cls f z e b (.inl w : Lab W X I)) (.inr (.inl x)) = 0 :=
        cnt_eq_zero (by intro i; simp [cls])
      have k4 : cnt (fun i => cls f z e b (.inr (.inr (.inr i)) : Lab W X I)) (.inr (.inl x)) = 0 :=
        cnt_eq_zero (by intro i; simp [cls])
      have k3 : cnt (fun i => (leafCls b (.inr i) : Cls I Ch E)) (.inr (.inl x)) = 0 :=
        cnt_eq_zero (by rintro (p | i) <;> simp [leafCls])
      rw [cnt_lab, hub_leaf, k1, k4, cnt_sum, k3, cnt_unit]
      cases b <;> cases x <;> simp [cls, leafCls]
    rw [key, key]
    exact Nat.le_add_right _ _
  · -- the isolated edges
    have key : ∀ b, cnt (cls f z e b : Lab W X I → _) (.inr (.inr (.inl i))) = 1 := by
      intro b
      refine cnt_eq_one (.inr (.inr (.inr i))) ?_
      rintro (w | ⟨⟩ | j | i')
      · simp [cls]
      · simp [cls]
      · simp only [cls]
        rcases e j with ⟨⟩ | p | i <;> simp [leafCls]
      · simp [cls]
    rw [key, key]
    exact Nat.le_add_right _ _
  · -- the pure classes
    have key : cnt (cls f z e b : Lab W X I → _) (.inr (.inr (.inr (x, j)))) =
        cnt (leafCls b : _ → Cls I Ch E) (.inr (.inr (.inr (x, j)))) := by
      have k1 : cnt (fun w => cls f z e b (.inl w : Lab W X I)) (.inr (.inr (.inr (x, j)))) = 0 :=
        cnt_eq_zero (by intro i; simp [cls])
      have k4 : cnt (fun i => cls f z e b (.inr (.inr (.inr i)) : Lab W X I))
          (.inr (.inr (.inr (x, j)))) = 0 := cnt_eq_zero (by intro i; simp [cls])
      rw [cnt_lab, hub_leaf, k1, k4]
      simp [cls]
    rw [key]
    by_cases hx : x = b
    · subst hx
      have hm : ∀ y : Lab W X I, y = hub → (.inr (.inr (.inr (x, j))) : Cls I Ch E) ∈
          sup E (!x) y := by rintro _ rfl; simp [sup]
      rcases j with ⟨w, k⟩ | i
      · have l1 : cnt (leafCls x : _ → Cls I Ch E) (.inr (.inr (.inr (x, .inl ⟨w, k⟩)))) ≤ 2 := by
          have : (Finset.univ.filter fun l : Unit ⊕ (Bool × Units E) ⊕ Ch =>
              (leafCls x l : Cls I Ch E) = .inr (.inr (.inr (x, .inl ⟨w, k⟩)))) ⊆
              {.inr (.inl (true, ⟨w, k⟩)), .inr (.inl (false, ⟨w, k⟩))} := by
            intro l hl
            replace hl := (Finset.mem_filter.1 hl).2
            rcases l with ⟨⟩ | ⟨b, p⟩ | i
            · simp [leafCls] at hl
            · have hp : p = ⟨w, k⟩ := by simpa [leafCls] using hl
              subst hp
              cases b <;> simp
            · simp [leafCls] at hl
          exact (Finset.card_le_card this).trans Finset.card_le_two
        have l2 : 2 ≤ (Finset.univ.filter fun y : Lab W X I =>
            (.inr (.inr (.inr (x, .inl ⟨w, k⟩))) : Cls I Ch E) ∈ sup E (!x) y).card := by
          refine Finset.one_lt_card.2 ⟨hub, ?_, .inl w, ?_, by simp⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm _ rfl⟩
          · simp [sup]
        omega
      · have l1 : cnt (leafCls x : _ → Cls I Ch E) (.inr (.inr (.inr (x, .inr i)))) ≤ 1 := by
          refine (cnt_eq_one (.inr (.inr i)) ?_).le
          rintro (⟨⟩ | p | i') <;> simp [leafCls]
        have l2 : 1 ≤ (Finset.univ.filter fun y : Lab W X I =>
            (.inr (.inr (.inr (x, .inr i))) : Cls I Ch E) ∈ sup E (!x) y).card :=
          Finset.card_pos.2 ⟨hub, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm _ rfl⟩⟩
        omega
    · rw [cnt_eq_zero]
      · exact Nat.zero_le _
      · rintro (⟨⟩ | p | i') <;> simp [leafCls, Ne.symm hx]

omit [DecidableEq W] in
/-- In a partition into cherries there are at least as many units as cherries. -/
theorem card_le_spare (hz : ∀ w w', z w = true → z w' = false → f w = f w' → E w w')
    (h1 : ∀ i, cnt (fun w => (z w, f w)) (true, i) = 1)
    (h2 : ∀ i, cnt (fun w => (z w, f w)) (false, i) = 2) :
    Fintype.card Ch ≤ ∑ w, spare E w := by
  classical
  choose ctr hctr using fun i => cnt_pos.1 (by rw [h1 i]; exact Nat.one_pos)
  have hinj : Function.Injective ctr := fun i i' h => by
    have a := hctr i
    have b := hctr i'
    simp only [Prod.mk.injEq] at a b
    rw [← a.2, ← b.2, h]
  have hs : ∀ i, 1 ≤ spare E (ctr i) := by
    intro i
    have a := hctr i
    simp only [Prod.mk.injEq] at a
    have : 2 ≤ (Finset.univ.filter fun w' => E (ctr i) w').card := by
      rw [← h2 i]
      refine Finset.card_le_card fun w hw => ?_
      have hw := (Finset.mem_filter.1 hw).2
      simp only [Prod.mk.injEq] at hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz _ _ a.1 hw.1 (a.2.trans hw.2.symm)⟩
    unfold spare
    omega
  calc Fintype.card Ch = ∑ _i : Ch, 1 := by simp
    _ ≤ ∑ i, spare E (ctr i) := Finset.sum_le_sum fun i _ => hs i
    _ = ∑ w ∈ Finset.univ.map ⟨ctr, hinj⟩, spare E w := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ w, spare E w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
