/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System

/-! # The criterion by directed graphs

Let `|B| = |A| + 1` and let every vertex of `A` have degree `D = |A|`, so that it has exactly one
missing neighbour. Then absence systems correspond to directed graphs on `B` with prescribed degrees.
-/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {G : BipGraph}

/-- The missing neighbour of a vertex of `A`. -/
theorem exists_missing (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hA : ∀ x, G.deg (Sum.inl x) = G.maxDeg) :
    ∃ β : Fin G.a → Fin G.b, ∀ x y, ¬ G.adj x y ↔ y = β x := by
  classical
  have h : ∀ x, ∃ z, ∀ y, ¬ G.adj x y ↔ y = z := by
    intro x
    have h1 : (Finset.univ.filter fun y => ¬ G.adj x y).card = 1 := by
      have := G.compl_deg_inl x
      have := hA x
      rw [← compl_deg_inl']
      omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
    refine ⟨z, fun y => ?_⟩
    have := Finset.ext_iff.1 hz y
    simpa using this
  choose β hβ using h
  exact ⟨β, hβ⟩

/-- An absence system gives the directed graph: draw an arc from `y` to `z` if `y` holds the own
colour of `z` as a unit. -/
theorem hasMissingDigraph_of_absence (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hA : ∀ x, G.deg (Sum.inl x) = G.maxDeg) (h : G.HasAbsenceSystem) : G.HasMissingDigraph := by
  classical
  obtain ⟨β, hβ⟩ := exists_missing hab hD hA
  obtain ⟨P, f, hcard, hf, hfP, hbal⟩ := h
  replace hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y) := fun x y hxy =>
    hf _ _ (G.graph_adj_lr.2 hxy)
  have hown : ∀ x y, f (Sum.inl x) = f (Sum.inr y) → y = β x := fun x y e =>
    (hβ x y).1 fun hxy => hf x y hxy e
  have hPA : ∀ x k, k ∈ P (Sum.inl x) ↔ f (Sum.inl x) = k := by
    intro x k
    have h1 : (P (Sum.inl x)).card = 1 := by rw [hcard, hA]; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
    have h2 := hfP (Sum.inl x)
    rw [hz, Finset.mem_singleton] at h2 ⊢
    rw [h2, eq_comm]
  have hcol : ∀ k, G.absentB P k = G.absentA P k + 1 := fun k => by
    have h1 := hbal k
    have h2 : G.absentA P k ≤ G.a := (Finset.card_filter_le _ _).trans (by simp)
    have h3 : G.absentB P k ≤ G.b := (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hinj : Injective fun y => f (Sum.inr y) := by
    intro y z e
    change f (Sum.inr y) = f (Sum.inr z) at e
    by_contra hne
    have h1 : G.absentA P (f (Sum.inr y)) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => hne ?_)
      have h2 := (hPA x _).1 hx
      exact (hown x y h2).trans (hown x z (h2.trans e)).symm
    have h2 := hcol (f (Sum.inr y))
    have h3 : 1 < G.absentB P (f (Sum.inr y)) := Finset.one_lt_card.2
      ⟨y, by simpa using hfP (Sum.inr y), z, by simpa [e] using hfP (Sum.inr z), hne⟩
    omega
  have hsurj : Surjective fun y => f (Sum.inr y) :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp; omega⟩).2
  have hm : ∀ y, {x | ¬ G.adj x y}.ncard = G.absentA P (f (Sum.inr y)) := by
    intro y
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [hPA, hβ]
    constructor
    · rintro rfl
      obtain ⟨z, hz⟩ := hsurj (f (Sum.inl x))
      change f (Sum.inr z) = _ at hz
      rw [← hown x z hz.symm]
      exact hz.symm
    · exact hown x y
  refine ⟨⟨fun y z => z ≠ y ∧ f (Sum.inr z) ∈ P (Sum.inr y)⟩, fun y h => h.1 rfl, fun y => ⟨?_, ?_⟩⟩
  · have h1 := G.compl_deg_inr y
    have h2 : {x | ¬ G.adj x y}.ncard = G.compl.deg (Sum.inr y) := (G.compl.deg_inr y).symm
    have h3 : {z | z ≠ y ∧ f (Sum.inr z) ∈ P (Sum.inr y)}.ncard =
        ((P (Sum.inr y)).erase (f (Sum.inr y))).card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      refine Finset.card_bij (fun z _ => f (Sum.inr z)) (fun z hz => ?_) (fun _ _ _ _ e => hinj e)
        fun k hk => ?_
      · have hz := (Finset.mem_filter.1 hz).2
        exact Finset.mem_erase.2 ⟨fun e => hz.1 (hinj e), hz.2⟩
      · obtain ⟨z, rfl⟩ := hsurj k
        have hk := Finset.mem_erase.1 hk
        exact ⟨z, by simpa using ⟨fun e => hk.1 (by rw [e]), hk.2⟩, rfl⟩
    change {z | z ≠ y ∧ f (Sum.inr z) ∈ P (Sum.inr y)}.ncard = _
    rw [h3, h2, Finset.card_erase_of_mem (hfP _), hcard]
    have := G.deg_le_maxDeg (Sum.inr y)
    omega
  · change {z | y ≠ z ∧ f (Sum.inr y) ∈ P (Sum.inr z)}.ncard = _
    have h1 := hcol (f (Sum.inr y))
    rw [hm, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have h2 : (Finset.univ.filter fun z => y ≠ z ∧ f (Sum.inr y) ∈ P (Sum.inr z)) =
        (Finset.univ.filter fun z => f (Sum.inr y) ∈ P (Sum.inr z)).erase y := by
      ext z
      simp [eq_comm]
    rw [h2, Finset.card_erase_of_mem (by simpa using hfP (Sum.inr y))]
    unfold absentB at h1
    omega

/-- The directed graph gives an absence system: the vertices of `B` own distinct colours, a vertex of
`A` has the colour of its missing neighbour, and the units of `y` are the own colours of its
out-neighbours. -/
theorem absence_of_hasMissingDigraph (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hA : ∀ x, G.deg (Sum.inl x) = G.maxDeg) (h : G.HasMissingDigraph) : G.HasAbsenceSystem := by
  classical
  obtain ⟨β, hβ⟩ := exists_missing hab hD hA
  obtain ⟨R, hR, hdeg⟩ := h
  let e : Fin G.b ≃ Fin (G.maxDeg + 1) := finCongr (by omega)
  let f : G.V → Fin (G.maxDeg + 1) := Sum.elim (fun x => e (β x)) e
  let O : Fin G.b → Finset (Fin G.b) := fun y => insert y (Finset.univ.filter fun z => R.Adj y z)
  let P : G.V → Finset (Fin (G.maxDeg + 1)) := Sum.elim (fun x => {e (β x)})
    fun y => (O y).map e.toEmbedding
  have hm : ∀ y, {x | ¬ G.adj x y}.ncard = (Finset.univ.filter fun x => β x = y).card := by
    intro y
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    exact congrArg Finset.card (Finset.filter_congr fun x _ => (hβ x y).trans eq_comm)
  have hout : ∀ y, (Finset.univ.filter fun z => R.Adj y z).card = {x | ¬ G.adj x y}.ncard :=
    fun y => by rw [← (hdeg y).1, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hin : ∀ y, (Finset.univ.filter fun z => R.Adj z y).card = {x | ¬ G.adj x y}.ncard :=
    fun y => by rw [← (hdeg y).2, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  refine ⟨P, f, ?_, ?_, ?_, fun k => ?_⟩
  · rintro (x | y)
    · change Finset.card {e (β x)} = _
      rw [hA, Finset.card_singleton]
      omega
    · change ((O y).map e.toEmbedding).card = _
      have h1 := G.compl_deg_inr y
      have h2 : {x | ¬ G.adj x y}.ncard = G.compl.deg (Sum.inr y) := (G.compl.deg_inr y).symm
      rw [Finset.card_map, Finset.card_insert_of_notMem (by simpa using hR y), hout, h2]
      omega
  · have key : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y) := fun x y hxy he =>
      (hβ x y).2 (e.injective he).symm hxy
    rintro (x | y) (x' | y') h
    · exact absurd h G.graph_adj_ll
    · exact key _ _ (G.graph_adj_lr.1 h)
    · exact (key _ _ (G.graph_adj_rl.1 h)).symm
    · exact absurd h G.graph_adj_rr
  · rintro (x | y)
    · exact Finset.mem_singleton_self _
    · exact (Finset.mem_map' _).2 (Finset.mem_insert_self _ _)
  · obtain ⟨y, rfl⟩ := e.surjective k
    have h1 : G.absentA P (e y) = {x | ¬ G.adj x y}.ncard := by
      rw [hm]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      change e y ∈ ({e (β x)} : Finset _) ↔ _
      rw [Finset.mem_singleton, e.injective.eq_iff, eq_comm]
    have h2 : G.absentB P (e y) = {x | ¬ G.adj x y}.ncard + 1 := by
      rw [← hin, ← Finset.card_insert_of_notMem (a := y) (by simpa using hR y)]
      refine congrArg Finset.card (Finset.ext fun z => ?_)
      have : e y ∈ P (Sum.inr z) ↔ y ∈ O z := Finset.mem_map' e.toEmbedding
      simp [this, O, eq_comm]
    have h3 : G.absentA P (e y) ≤ G.a := (Finset.card_filter_le _ _).trans (by simp)
    omega

/-- The directed criterion of (3) for absence systems. There is no hypothesis on the size of `G`. -/
theorem hasAbsenceSystem_iff_hasMissingDigraph (G : BipGraph) (hab : G.b = G.a + 1)
    (hD : G.maxDeg = G.a) (hA : ∀ x, G.deg (Sum.inl x) = G.maxDeg) :
    G.HasAbsenceSystem ↔ G.HasMissingDigraph :=
  ⟨hasMissingDigraph_of_absence hab hD hA, absence_of_hasMissingDigraph hab hD hA⟩

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
