/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCopies

/-! # Balanced colourings of the regular graph around a core

The graph `G` whose bipartite complement is the relation `Rel E dg` between two copies of its
vertices. Its balanced colourings are described on these vertices, and one is built from a perfect
matching of the core and a choice of classes in it. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Regular
variable {C : Type} [Fintype C] [DecidableEq C] {R k : ℕ} {E : C → C → Prop} {dg : C → ℕ}
  {G : BipGraph}

/-- `J` is the relation `Rel E dg`, with the vertices of the two sides numbered by `eA` and `eB`. -/
def IsModel (G : BipGraph) (E : C → C → Prop) (dg : C → ℕ) (eA : Vert C R k ≃ Fin G.a)
    (eB : Vert C R k ≃ Fin G.b) : Prop := ∀ u w, G.adj (eA u) (eB w) ↔ ¬ Rel E dg u w

/-- A balanced colouring, described on the vertices of the relation. The value `false` stands for
the side `A` and `true` for `B`. -/
def Balanced (E : C → C → Prop) (dg : C → ℕ) {m : ℕ} (f : Bool → Vert C R k → Fin m) : Prop :=
  (∀ u w, f false u = f true w → Rel E dg u w) ∧
    ∀ c, (Finset.univ.filter fun u => f false u = c).card =
      (Finset.univ.filter fun u => f true u = c).card

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext b
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.apply_symm_apply]

omit [DecidableEq C] in
theorem hasBalancedColouring_iff {eA : Vert C R k ≃ Fin G.a} {eB : Vert C R k ≃ Fin G.b}
    (h : IsModel G E dg eA eB) (m : ℕ) : G.HasBalancedColouring m ↔
      ∃ f : Bool → Vert C R k → Fin m, Balanced E dg f := by
  constructor
  · rintro ⟨f, hf, hb⟩
    refine ⟨fun b u => bif b then f (Sum.inr (eB u)) else f (Sum.inl (eA u)), fun u w huw => ?_,
      fun c => ?_⟩
    · by_contra hn
      exact hf _ _ ((h u w).2 hn) huw
    · have h1 := card_filter_equiv eA fun x => f (Sum.inl x) = c
      have h2 := card_filter_equiv eB fun x => f (Sum.inr x) = c
      exact h1.trans ((hb c).trans h2.symm)
  · rintro ⟨f, hf, hb⟩
    refine ⟨Sum.elim (fun x => f false (eA.symm x)) fun y => f true (eB.symm y),
      fun x y hxy huw => ?_, fun c => ?_⟩
    · have := h (eA.symm x) (eB.symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this.1 hxy (hf _ _ huw)
    · have h1 := card_filter_equiv eA.symm fun u => f false u = c
      have h2 := card_filter_equiv eB.symm fun u => f true u = c
      exact h1.trans ((hb c).trans h2.symm)

omit [DecidableEq C] in
theorem compl_deg {eA : Vert C R k ≃ Fin G.a} {eB : Vert C R k ≃ Fin G.b}
    (h : IsModel G E dg eA eB) (hE : ∀ c c', E c c' → E c' c)
    (hdg : ∀ c, {c' | E c c'}.ncard = dg c) (hk : ∀ c, dg c ≤ k) (hR : k ≤ R) (v : G.V) :
    G.compl.deg v = k := by
  classical
  have hdg' : ∀ c, (Finset.univ.filter fun c' => E c c').card = dg c := fun c => by
    rw [← hdg, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rcases v with x | y
  · refine (G.compl_deg_inl' x).trans ?_
    rw [← card_filter_equiv eB]
    refine Eq.trans ?_ (card_rel hdg' hk hR (eA.symm x))
    congr 1
    ext w
    have := h (eA.symm x) w
    rw [Equiv.apply_symm_apply] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, this, not_not]
  · refine (G.compl_deg_inr' y).trans ?_
    rw [← card_filter_equiv eA]
    refine Eq.trans ?_ (card_rel hdg' hk hR (eB.symm y))
    congr 1
    ext u
    have := h u (eB.symm y)
    rw [Equiv.apply_symm_apply] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, this, not_not]
    exact ⟨rel_symm hE _ _, rel_symm hE _ _⟩

/-- The perfect matching `β` of the core together with the matchings `flipCopy` of the copies. -/
def matchAll [NeZero k] (β : C → C) (v : Vert C R k) : Vert C R k :=
  match v with
  | (c, none) => (β c, none)
  | (c, some (j, p)) => (c, some (j, flipCopy p))

omit [Fintype C] [DecidableEq C] in
theorem matchAll_involutive [NeZero k] {β : C → C} (hβ : Involutive β) :
    Involutive (matchAll (R := R) (k := k) β) := by
  rintro ⟨c, _ | ⟨j, p⟩⟩
  · simp only [matchAll, hβ c]
  · simp only [matchAll, flipCopy_flipCopy]

/-- A balanced colouring from a perfect matching `β` of the core and a map `rep` that sends every
element to a representative of its class. No element of `Z` is a representative. -/
theorem exists_balanced [NeZero k] {β rep : C → C} (hβ : Involutive β)
    (hrep : ∀ c c', rep c = rep c' → E c (β c')) (Z : Finset C) (hZ : ∀ c, rep c ∉ Z) {m : ℕ}
    (hm : Fintype.card (Vert C R k) ≤ m + Z.card) (hk : ∀ c, dg c < k → 2 ≤ k) :
    ∃ f : Bool → Vert C R k → Fin m, Balanced E dg f := by
  classical
  let Z' : Finset (Vert C R k) := Z.image fun c => (c, none)
  have hZ' : Z'.card = Z.card := Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h
  have hcard : Fintype.card {v : Vert C R k // v ∉ Z'} ≤ m := by
    have : Fintype.card {v : Vert C R k // v ∉ Z'} = Fintype.card (Vert C R k) - Z'.card := by
      rw [Fintype.card_subtype, ← Finset.card_compl]
      congr 1
      ext v
      simp
    omega
  obtain ⟨i⟩ : Nonempty ({v : Vert C R k // v ∉ Z'} ↪ Fin m) :=
    Embedding.nonempty_of_card_le (by simpa using hcard)
  let rep' : Vert C R k → Vert C R k := fun v => match v with
    | (c, none) => (rep c, none)
    | (c, some q) => (c, some q)
  have hr : ∀ v, rep' v ∉ Z' := by
    rintro ⟨c, _ | q⟩ h
    · obtain ⟨c', h1, h2⟩ := Finset.mem_image.1 h
      have h3 : c' = rep c := congrArg Prod.fst h2
      exact hZ c (h3 ▸ h1)
    · obtain ⟨c', h1, h2⟩ := Finset.mem_image.1 h
      exact absurd (congrArg Prod.snd h2) (by simp [rep'])
  let g : Vert C R k → Fin m := fun v => i ⟨rep' v, hr v⟩
  refine ⟨fun b v => bif b then g (matchAll β v) else g v, fun u w h => ?_, fun c => ?_⟩
  · have h : rep' u = rep' (matchAll β w) := congrArg Subtype.val (i.injective h)
    obtain ⟨c, _ | ⟨j, p⟩⟩ := u <;> obtain ⟨c', _ | ⟨j', p'⟩⟩ := w
    · have := hrep c (β c') (congrArg Prod.fst h)
      rwa [hβ c'] at this
    · exact absurd (congrArg Prod.snd h) (by simp [rep', matchAll])
    · exact absurd (congrArg Prod.snd h) (by simp [rep', matchAll])
    · simp only [rep', matchAll, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, rfl, inc_comm.1 (flipCopy_inc p'), fun h => ?_⟩
      exact flipCopy_ne (hk c (by have := h.2.2; omega)) p' h.2.1.1 h.1.1
  · exact (card_filter_equiv (matchAll_involutive hβ).toPerm fun v => g v = c).symm

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
