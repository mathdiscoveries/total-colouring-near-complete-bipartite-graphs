/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessSystem

/-! # The bipartite graph of the reduction

A bipartite graph `G` whose complement has the adjacency `rel E` on the labels of its two sides. In
the reduction `E` is a bipartite graph on `W` without isolated vertices and without 4-cycles, with
`|W| = 3 μ`, and there are `|X| = 2 ∑ w, spare E w + μ + 1` leaves on each side. Under these conditions
`G` has a class system if and only if `W` has a partition into cherries of `E`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness
open Function

section
variable {W C : Type} [Fintype W] [DecidableEq C] {E : W → W → Prop}

/-- From the two copies of `W` to `W` itself, by the side function `σ` of the bipartite graph `E`. -/
theorem factor_of_copies (σ : W → Bool) (hσ : ∀ w w', E w w' → σ w ≠ σ w')
    (hE : ∀ w w', E w w' → E w' w) (fA fB : W → C) (h : ∀ w w', fA w = fB w' → E w w')
    (hc : ∀ c, 0 < cnt fA c + cnt fB c → cnt fA c + cnt fB c = 3 ∧ 0 < cnt fA c ∧ 0 < cnt fB c) :
    ∃ f : W → C, (∀ w w', f w = f w' → σ w ≠ σ w' → E w w') ∧
      ∀ w, cnt f (f w) = 3 ∧ ∃ w', E w w' ∧ f w' = f w := by
  classical
  let f : W → C := fun w => bif σ w then fA w else fB w
  have ft : ∀ w, σ w = true → f w = fA w := fun w h => by simp [f, h]
  have ff : ∀ w, σ w = false → f w = fB w := fun w h => by simp [f, h]
  refine ⟨f, fun w w' hw hne => ?_, fun w => ?_⟩
  · cases h1 : σ w <;> cases h2 : σ w'
    · exact absurd (h1.trans h2.symm) hne
    · rw [ff _ h1, ft _ h2] at hw
      exact hE _ _ (h _ _ hw.symm)
    · rw [ft _ h1, ff _ h2] at hw
      exact h _ _ hw
    · exact absurd (h1.trans h2.symm) hne
  · -- all members of the class lie in the same of the two parts of the double cover
    have key : ∀ c, (∃ a, fA a = c ∧ σ a = true) ∨ (∃ b, fB b = c ∧ σ b = false) →
        (∀ a, fA a = c → σ a = true) ∧ (∀ b, fB b = c → σ b = false) ∧
          ∃ a b, fA a = c ∧ fB b = c := by
      intro c hw
      have hpos : 0 < cnt fA c + cnt fB c := by
        rcases hw with ⟨a, ha, -⟩ | ⟨b, hb, -⟩
        · exact Nat.add_pos_left (cnt_pos.2 ⟨a, ha⟩) _
        · exact Nat.add_pos_right _ (cnt_pos.2 ⟨b, hb⟩)
      obtain ⟨a0, ha0⟩ := cnt_pos.1 (hc c hpos).2.1
      obtain ⟨b0, hb0⟩ := cnt_pos.1 (hc c hpos).2.2
      have opp : ∀ a b, fA a = c → fB b = c → σ a = !σ b := fun a b ha hb => by
        have := hσ _ _ (h a b (ha.trans hb.symm))
        cases h1 : σ a <;> cases h2 : σ b <;> simp_all
      have hb' : σ b0 = false := by
        rcases hw with ⟨a, ha, h1⟩ | ⟨b, hb, h1⟩
        · have := opp a b0 ha hb0
          rw [h1] at this
          simpa using this.symm
        · rw [← h1]
          have h2 := opp a0 b0 ha0 hb0
          have h3 := opp a0 b ha0 hb
          rw [h2] at h3
          simpa using h3
      have ha' : ∀ a, fA a = c → σ a = true := fun a ha => by
        rw [opp a b0 ha hb0, hb']; rfl
      refine ⟨ha', fun b hb => ?_, a0, b0, ha0, hb0⟩
      have := opp a0 b ha0 hb
      rw [ha' a0 ha0] at this
      simpa using this.symm
    obtain ⟨k1, k2, a, b, ha, hb⟩ := key (f w) (by
      cases hw : σ w
      · exact Or.inr ⟨w, (ff _ hw).symm, hw⟩
      · exact Or.inl ⟨w, (ft _ hw).symm, hw⟩)
    constructor
    · rw [← (hc (f w) (Nat.add_pos_left (cnt_pos.2 ⟨a, ha⟩) _)).1]
      unfold cnt
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext w'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases hw : σ w'
        · rw [ff _ hw]
          exact ⟨Or.inr, fun h => h.resolve_left fun e => by simp [k1 _ e] at hw⟩
        · rw [ft _ hw]
          exact ⟨Or.inl, fun h => h.resolve_right fun e => by simp [k2 _ e] at hw⟩
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        have := k1 x h1
        rw [k2 x h2] at this
        exact absurd this (by decide)
    · cases hw : σ w
      · refine ⟨a, hE _ _ (h a w (ha.trans (ff _ hw))), ?_⟩
        rw [ft _ (k1 a ha), ha]
      · refine ⟨b, h w b ((ft _ hw).symm.trans hb.symm), ?_⟩
        rw [ff _ (k2 b hb), hb]

end

variable {W X I : Type} [Fintype W] [Fintype X] [Fintype I] {E : W → W → Prop}

/-- The number of the labels that a label is joined to. -/
noncomputable def rdeg (E : W → W → Prop) (l : Lab W X I) : ℕ :=
  open Classical in (Finset.univ.filter fun l' : Lab W X I => rel E l l').card

/-- The number of the neighbours in `E`. -/
noncomputable def edeg (E : W → W → Prop) (w : W) : ℕ :=
  open Classical in (Finset.univ.filter fun w' => E w w').card

theorem spare_eq (w : W) : spare E w = edeg E w - 1 := rfl

theorem rdeg_eq (l : Lab W X I) : rdeg E l = match l with
    | .inl w => edeg E w
    | .inr (.inl _) => Fintype.card X
    | .inr (.inr _) => 1 := by
  classical
  unfold rdeg edeg
  rcases l with w | ⟨⟩ | j | i
  · change _ = (Finset.univ.filter fun w' => E w w').card
    rw [← Finset.card_map ⟨(Sum.inl : W → Lab W X I), Sum.inl_injective⟩]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Embedding.coeFn_mk]
    rcases l with v | ⟨⟩ | j | i <;> simp [rel]
  · change _ = Fintype.card X
    rw [← Finset.card_univ, ← Finset.card_image_of_injective
      (f := fun x : X => (.inr (.inr (.inl x)) : Lab W X I)) _ fun x y h => by simpa using h]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases l with v | ⟨⟩ | j | i <;> simp [rel]
  · refine Finset.card_eq_one.2 ⟨hub, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases l with v | ⟨⟩ | j | i <;> simp [rel]
  · refine Finset.card_eq_one.2 ⟨.inr (.inr (.inr i)), ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases l with v | ⟨⟩ | j | i' <;> simp [rel, eq_comm]

/-- The two sides of `G` have the labels `Lab W X I`, and the complement of `G` has the adjacency
`rel E` on them. -/
structure Layout (G : BipGraph) (E : W → W → Prop) (X I : Type) where
  /-- The labels of the side `A`. -/
  eA : Fin G.a ≃ Lab W X I
  /-- The labels of the side `B`. -/
  eB : Fin G.b ≃ Lab W X I
  /-- The adjacency on the labels. -/
  adj : ∀ x y, G.adj x y ↔ ¬ rel E (eA x) (eB y)

variable {G : BipGraph}

omit [Fintype W] [Fintype X] [Fintype I] in
theorem rel_symm (hE : ∀ w w', E w w' → E w' w) (l l' : Lab W X I) (h : rel E l l') :
    rel E l' l := by
  rcases l with w | ⟨⟩ | j | i <;> rcases l' with v | ⟨⟩ | j' | i' <;>
    first | exact h | exact hE _ _ h | exact (h : i = i').symm

namespace Layout
variable (Λ : Layout G E X I) (hE : ∀ w w', E w w' → E w' w)

/-- The label of a vertex. -/
def lab : G.V → Lab W X I := Sum.elim Λ.eA Λ.eB

include Λ in
theorem card_a : G.a = Fintype.card (Lab W X I) := by
  simpa using Fintype.card_congr Λ.eA

include Λ in
theorem card_b : G.b = Fintype.card (Lab W X I) := by
  simpa using Fintype.card_congr Λ.eB

include Λ in
theorem ab : G.a = G.b := Λ.card_a.trans Λ.card_b.symm

include hE in
theorem compl_deg (v : G.V) : G.compl.deg v = rdeg E (Λ.lab v) := by
  classical
  rcases v with x | y
  · refine (G.compl_deg_inl' x).trans ?_
    unfold rdeg lab
    rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp Λ.eB]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine if_congr ?_ rfl rfl
    simp [Λ.adj]
  · refine (G.compl_deg_inr' y).trans ?_
    unfold rdeg lab
    rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp Λ.eA]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : rel E (Λ.eA x) (Λ.eB y) ↔ rel E (Λ.eB y) (Λ.eA x) :=
      ⟨rel_symm hE _ _, rel_symm hE _ _⟩
    refine if_congr ?_ rfl rfl
    simp [Λ.adj, this]

variable (h1 : ∀ w, 1 ≤ edeg E w) [Nonempty X]

include Λ hE h1 in
theorem maxDeg : G.maxDeg + 1 = G.a := by
  have hr : ∀ l : Lab W X I, 1 ≤ rdeg E l := by
    intro l
    rw [rdeg_eq]
    rcases l with w | ⟨⟩ | j
    · exact h1 w
    · exact Fintype.card_pos
    · exact le_rfl
  have hd : ∀ v, G.deg v + rdeg E (Λ.lab v) = G.a := by
    rintro (x | y)
    · rw [Nat.add_comm, ← Λ.compl_deg hE]; exact (G.compl_deg_inl x).trans Λ.ab.symm
    · rw [Nat.add_comm, ← Λ.compl_deg hE]; exact G.compl_deg_inr y
  obtain ⟨j⟩ := ‹Nonempty X›
  have hv := hd (Sum.inl (Λ.eA.symm (.inr (.inr (.inl j)))))
  have e : Λ.lab (Sum.inl (Λ.eA.symm (.inr (.inr (.inl j))))) = .inr (.inr (.inl j)) := by
    simp [lab]
  rw [e, rdeg_eq] at hv
  have := G.maxDeg_eq (m := G.a - 1) (fun v => by have := hd v; have := hr (Λ.lab v); omega) _
    (Nat.eq_sub_of_add_eq hv)
  have := G.a_pos
  omega

include Λ hE h1 in
theorem deficiency (v : G.V) : G.deficiency v = rdeg E (Λ.lab v) - 1 := by
  have h2 := Λ.maxDeg hE h1
  have h3 := Λ.ab
  rw [← Λ.compl_deg hE]
  have key : G.compl.deg v + G.maxDeg = G.a + G.deficiency v := by
    rcases v with x | y
    · exact (G.compl_deg_add_maxDeg_inl x).trans (congrArg (· + _) h3.symm)
    · exact G.compl_deg_add_maxDeg_inr y
  omega

omit [Nonempty X] in
theorem ownA_eq {K : Type} [DecidableEq K] (f : G.V → K) (c : K) :
    G.ownA f c = cnt (fun l => f (Sum.inl (Λ.eA.symm l))) c :=
  (cnt_equiv Λ.eA.symm (fun x => f (Sum.inl x)) c).symm

omit [Nonempty X] in
theorem ownB_eq {K : Type} [DecidableEq K] (f : G.V → K) (c : K) :
    G.ownB f c = cnt (fun l => f (Sum.inr (Λ.eB.symm l))) c :=
  (cnt_equiv Λ.eB.symm (fun x => f (Sum.inr x)) c).symm

omit [Nonempty X] in
theorem holdA_eq {K : Type} [DecidableEq K] (S : G.V → Finset K) (c : K) :
    G.holdA S c = (Finset.univ.filter fun l => c ∈ S (Sum.inl (Λ.eA.symm l))).card := by
  unfold BipGraph.holdA
  rw [Finset.card_filter, Finset.card_filter]
  exact (Equiv.sum_comp Λ.eA.symm fun x => if c ∈ S (Sum.inl x) then 1 else 0).symm

omit [Nonempty X] in
theorem holdB_eq {K : Type} [DecidableEq K] (S : G.V → Finset K) (c : K) :
    G.holdB S c = (Finset.univ.filter fun l => c ∈ S (Sum.inr (Λ.eB.symm l))).card := by
  unfold BipGraph.holdB
  rw [Finset.card_filter, Finset.card_filter]
  exact (Equiv.sum_comp Λ.eB.symm fun x => if c ∈ S (Sum.inr x) then 1 else 0).symm

include Λ hE h1 in
/-- A class system of the graph of the reduction gives a partition of `W` into cherries. -/
theorem factor_of_classSystem {μ : ℕ} (σ : W → Bool) (hσ : ∀ w w', E w w' → σ w ≠ σ w')
    (hsq : ∀ x x' y y', x ≠ x' → y ≠ y' → E x y → E x y' → E x' y → ¬ E x' y')
    (hW : Fintype.card W = 3 * μ) (hX : Fintype.card X = 2 * ∑ w, spare E w + μ + 1)
    (h : G.HasClassSystem) :
    ∃ f : W → Fin (G.maxDeg + 1), (∀ w w', f w = f w' → σ w ≠ σ w' → E w w') ∧
      ∀ w, cnt f (f w) = 3 ∧ ∃ w', E w w' ∧ f w' = f w := by
  classical
  obtain ⟨f, S, hf, hfS, hS, hSA, hSB⟩ := h.normal
  let fA : Lab W X I → Fin (G.maxDeg + 1) := fun l => f (Sum.inl (Λ.eA.symm l))
  let fB : Lab W X I → Fin (G.maxDeg + 1) := fun l => f (Sum.inr (Λ.eB.symm l))
  have hrel : ∀ x y, fA x = fB y → rel E x y := by
    intro x y hxy
    by_contra hn
    refine hf _ _ ((Λ.adj _ _).2 ?_) hxy
    simpa using hn
  have hdA : ∀ l, (S (Sum.inl (Λ.eA.symm l))).card ≤ rdeg E l - 1 := fun l => by
    have := hS (Sum.inl (Λ.eA.symm l))
    rw [Λ.deficiency hE h1] at this
    simpa [lab] using this
  have hdB : ∀ l, (S (Sum.inr (Λ.eB.symm l))).card ≤ rdeg E l - 1 := fun l => by
    have := hS (Sum.inr (Λ.eB.symm l))
    rw [Λ.deficiency hE h1] at this
    simpa [lab] using this
  refine factor_of_copies σ hσ hE (fun w => fA (.inl w)) (fun w => fB (.inl w))
    (fun w w' h => hrel _ _ h) fun c hc => ?_
  refine cherries_of_system hsq fA fB hrel (fun l => S (Sum.inl (Λ.eA.symm l)))
    (fun l => S (Sum.inr (Λ.eB.symm l))) (fun _ => hfS _) (fun _ => hfS _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hW hX c hc
  · intro w; have := hdA (.inl w); rwa [rdeg_eq] at this
  · intro w; have := hdB (.inl w); rwa [rdeg_eq] at this
  · intro z; have := hdA (.inr (.inr z)); rw [rdeg_eq] at this; exact Nat.le_zero.1 this
  · intro z; have := hdB (.inr (.inr z)); rw [rdeg_eq] at this; exact Nat.le_zero.1 this
  · intro c
    have := hSA c
    rwa [Λ.holdA_eq, Λ.ownA_eq, Λ.ownB_eq] at this
  · intro c
    have := hSB c
    rwa [Λ.holdB_eq, Λ.ownA_eq, Λ.ownB_eq] at this
  · rw [Fintype.card_fin, Λ.maxDeg hE h1, Λ.card_a]

include Λ hE h1 in
/-- A partition of `W` into cherries gives a class system of the graph of the reduction. -/
theorem classSystem_of_factor {Ch : Type} [Fintype Ch] [DecidableEq Ch] (f : W → Ch) (z : W → Bool)
    (hz : ∀ w w', z w = true → z w' = false → f w = f w' → E w w')
    (k1 : ∀ i, cnt (fun w => (z w, f w)) (true, i) = 1)
    (k2 : ∀ i, cnt (fun w => (z w, f w)) (false, i) = 2)
    (hW : Fintype.card W = 3 * Fintype.card Ch)
    (hX : Fintype.card X = 2 * ∑ w, spare E w + Fintype.card Ch + 1) : G.HasClassSystem := by
  classical
  obtain ⟨e⟩ : Nonempty (X ≃ Unit ⊕ (Bool × Units E) ⊕ Ch) := by
    refine Fintype.card_eq.1 ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
      Fintype.card_fin, Fintype.card_unit]
    omega
  have hr := card_le_spare f z hz k1 k2
  have hs : ∀ (b : Bool) (l : Lab W X I), (sup E b l : Finset (Cls I Ch E)).card ≤ rdeg E l - 1 := by
    intro b l
    rw [rdeg_eq]
    rcases l with w | ⟨⟩ | j
    · exact card_sup_core b w
    · refine (card_sup_hub b hr).trans ?_
      simp only [hX]
      omega
    · simp [sup]
  refine BipGraph.hasClassSystem_of_supplies (K := Cls I Ch E) ?_
    (Sum.elim (fun x => cls f z e true (Λ.eA x)) fun y => cls f z e false (Λ.eB y))
    (Sum.elim (fun x => sup E true (Λ.eA x)) fun y => sup E false (Λ.eB y)) ?_ ?_ ?_ ?_ ?_
  · rw [card_cls e hW, Λ.maxDeg hE h1, Λ.card_a]
  · intro x y hxy heq
    exact (Λ.adj x y).1 hxy (cls_rel f z e hz hE _ _ heq)
  · rintro (x | y)
    · exact cls_notMem_sup f z e true _
    · exact cls_notMem_sup f z e false _
  · rintro (x | y) <;> rw [Λ.deficiency hE h1]
    · exact hs true _
    · exact hs false _
  · intro c
    rw [Λ.ownA_eq, Λ.ownB_eq, Λ.holdB_eq]
    simpa using supply f z e k1 k2 true c
  · intro c
    rw [Λ.ownA_eq, Λ.ownB_eq, Λ.holdA_eq]
    simpa using supply f z e k1 k2 false c

end Layout
end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
