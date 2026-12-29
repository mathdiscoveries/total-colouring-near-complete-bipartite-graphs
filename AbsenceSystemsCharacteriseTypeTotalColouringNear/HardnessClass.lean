/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # The graph of the reduction belongs to the class of inputs

The bipartite graph of the reduction is near-complete with `D = n - 1`, its complement has no cycle of
length less than ten, and only the two hubs can have degree more than three in the complement. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness
open Function

/-- The vertices of a cycle, each with two neighbours among them. -/
theorem exists_set_of_cycle {V : Type} {H : SimpleGraph V} [DecidableEq V] {v : V}
    (c : H.Walk v v) (hc : c.IsCycle) : ∃ Z : Finset V, Z.Nonempty ∧ Z.card ≤ c.length ∧
      ∀ w ∈ Z, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ H.Adj w x ∧ H.Adj w y := by
  refine ⟨c.support.tail.toFinset, ?_, ?_, fun w hw => ?_⟩
  · refine ⟨v, List.mem_toFinset.2 (SimpleGraph.Walk.end_mem_tail_support hc.not_nil)⟩
  · refine (List.toFinset_card_le _).trans ?_
    simp
  · have hmem : ∀ x, x ∈ c.support → x ∈ c.support.tail.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      rcases (SimpleGraph.Walk.mem_support_iff c).1 hx with rfl | h
      · exact SimpleGraph.Walk.end_mem_tail_support hc.not_nil
      · exact h
    have hw' : w ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.1 hw)
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hw'
    obtain ⟨x, y, hne, he⟩ := Set.ncard_eq_two.1 h2
    have hx : c.toSubgraph.Adj w x := by
      have : x ∈ c.toSubgraph.neighborSet w := he ▸ Set.mem_insert _ _
      exact this
    have hy : c.toSubgraph.Adj w y := by
      have : y ∈ c.toSubgraph.neighborSet w := he ▸ Set.mem_insert_of_mem _ rfl
      exact this
    exact ⟨x, hmem x ((SimpleGraph.Walk.mem_verts_toSubgraph c).1 hx.snd_mem), y,
      hmem y ((SimpleGraph.Walk.mem_verts_toSubgraph c).1 hy.snd_mem), hne, hx.adj_sub, hy.adj_sub⟩

variable {W X I : Type} [Fintype W] [Fintype X] [Fintype I] {E : W → W → Prop} {G : BipGraph}

omit [Fintype W] in
/-- A square would give a nonempty set of fewer than ten vertices in which each vertex
has two distinct neighbours in the set. -/
theorem square_free_of_sets [DecidableEq W] (hE : ∀ w w', E w w' → E w' w)
    (hten : ∀ Z : Finset W, Z.Nonempty → (∀ w ∈ Z, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ E w x ∧ E w y) →
      10 ≤ Z.card) (x x' y y' : W) (hx : x ≠ x') (hy : y ≠ y') (h1 : E x y) (h2 : E x y')
    (h3 : E x' y) : ¬ E x' y' := by
  intro h4
  have h5 := hten {x, x', y, y'} ⟨x, by simp⟩ (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨y, by simp, y', by simp, hy, h1, h2⟩
    · exact ⟨y, by simp, y', by simp, hy, h3, h4⟩
    · exact ⟨x, by simp, x', by simp, hx, hE _ _ h1, hE _ _ h3⟩
    · exact ⟨x, by simp, x', by simp, hx, hE _ _ h2, hE _ _ h4⟩)
  have := Finset.card_le_four (a := x) (b := x') (c := y) (d := y')
  omega

theorem bool_same : ∀ u x y : Bool, u ≠ x → u ≠ y → x = y := by decide

theorem bool_beq : ∀ i j : Bool, (j == (i == j)) = i := by decide

theorem bool_part : ∀ a b s p : Bool, a ≠ b → (a == s) ≠ p → (b == s) = p := by decide

namespace Layout
variable (Λ : Layout G E X I) (hE : ∀ w w', E w w' → E w' w)

/-- The side of a vertex. -/
def isA : G.V → Bool := Sum.elim (fun _ => true) fun _ => false

omit [Fintype W] [Fintype X] [Fintype I] in
include hE in
theorem adj_compl {u v : G.V} (h : G.compl.graph.Adj u v) :
    isA u ≠ isA v ∧ rel E (Λ.lab u) (Λ.lab v) := by
  rcases u with x | y <;> rcases v with x' | y'
  · exact absurd h (G.compl.graph_adj_ll (x := x) (x' := x'))
  · have h' : ¬ G.adj x y' := (G.compl.graph_adj_lr (x := x) (y := y')).1 h
    rw [Λ.adj, not_not] at h'
    exact ⟨by simp [isA], h'⟩
  · have h' : ¬ G.adj x' y := (G.compl.graph_adj_rl (x := x') (y := y)).1 h
    rw [Λ.adj, not_not] at h'
    exact ⟨by simp [isA], rel_symm hE _ _ h'⟩
  · exact absurd h (G.compl.graph_adj_rr (y := y) (y' := y'))

/-- The vertex with the label `l` on the side `A` if `b` is true, and on the side `B` otherwise. -/
def vert (b : Bool) (l : Lab W X I) : G.V := bif b then .inl (Λ.eA.symm l) else .inr (Λ.eB.symm l)

omit [Fintype W] [Fintype X] [Fintype I] in
theorem vert_lab (v : G.V) : Λ.vert (isA v) (Λ.lab v) = v := by
  rcases v with x | y <;> simp [vert, isA, lab]

omit [Fintype W] [Fintype X] [Fintype I] in
theorem lab_vert (b : Bool) (l : Lab W X I) : Λ.lab (Λ.vert b l) = l := by
  cases b <;> simp [vert, lab]

omit [Fintype W] [Fintype X] [Fintype I] in
theorem vert_inj {b b' : Bool} {l l' : Lab W X I} (h : Λ.vert b l = Λ.vert b' l') :
    b = b' ∧ l = l' := by
  cases b <;> cases b' <;> simp_all [vert]

omit [Fintype X] [Fintype I] in
include Λ hE in
theorem ten_le_length [DecidableEq W] (σ : W → Bool) (hσ : ∀ w w', E w w' → σ w ≠ σ w')
    (hten : ∀ Z : Finset W, Z.Nonempty → (∀ w ∈ Z, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ E w x ∧ E w y) →
      10 ≤ Z.card) (v : G.compl.V) (c : G.compl.graph.Walk v v) (hc : c.IsCycle) :
    10 ≤ c.length := by
  classical
  obtain ⟨Z, hZ, hcard, h2⟩ := exists_set_of_cycle c hc
  -- every vertex of the cycle lies in a copy of `W`
  have h3 : ∀ w : G.V, w ∈ Z → ∃ a, Λ.lab w = .inl a := by
    intro w hw
    obtain ⟨x, hx, y, hy, hne, h4, h5⟩ := h2 w hw
    have leaf : ∀ u : G.V, u ∈ Z → ∀ j, Λ.lab u ≠ .inr (.inr (.inl j)) := by
      intro u hu j hj
      obtain ⟨x, hx, y, hy, hne, h4, h5⟩ := h2 u hu
      obtain ⟨a1, a2⟩ := Λ.adj_compl hE h4
      obtain ⟨b1, b2⟩ := Λ.adj_compl hE h5
      rw [hj] at a2 b2
      have k : ∀ l : Lab W X I, rel E (.inr (.inr (.inl j))) l → l = hub := by
        rintro (l | ⟨⟩ | l | l) h
        · exact h.elim
        · rfl
        · exact h.elim
        · exact h.elim
      refine hne ?_
      rw [← Λ.vert_lab x, ← Λ.vert_lab y, k _ a2, k _ b2]
      exact congrArg (fun b => Λ.vert b hub) (bool_same _ _ _ a1 b1)
    obtain ⟨a1, a2⟩ := Λ.adj_compl hE h4
    obtain ⟨b1, b2⟩ := Λ.adj_compl hE h5
    rcases hl : Λ.lab w with a | ⟨⟩ | j | i
    · exact ⟨a, rfl⟩
    · rw [hl] at a2
      rcases hx' : Λ.lab x with b | ⟨⟩ | j | i <;> rw [hx'] at a2
      · exact a2.elim
      · exact a2.elim
      · exact absurd hx' (leaf x hx j)
      · exact a2.elim
    · exact absurd hl (leaf w hw j)
    · rw [hl] at a2 b2
      have k : ∀ l : Lab W X I, rel E (.inr (.inr (.inr i))) l → l = .inr (.inr (.inr i)) := by
        rintro (l | ⟨⟩ | l | l) h
        · exact h.elim
        · exact h.elim
        · exact h.elim
        · have h : i = l := h
          rw [h]
      refine absurd ?_ hne
      rw [← Λ.vert_lab x, ← Λ.vert_lab y, k _ a2, k _ b2]
      exact congrArg (fun b => Λ.vert b _) (bool_same _ _ _ a1 b1)
  -- one of the two parts of the double cover
  obtain ⟨v0, hv0⟩ := hZ
  obtain ⟨a0, ha0⟩ := h3 v0 hv0
  let s : Bool := isA v0 == σ a0
  let pos : W → G.V := fun a => Λ.vert (σ a == s) (.inl a)
  have hpos : Injective pos := fun a b h => Sum.inl_injective (Λ.vert_inj h).2
  let Z' : Finset W := Finset.univ.filter fun a => pos a ∈ Z
  have hmem : ∀ a, a ∈ Z' ↔ pos a ∈ Z := fun a => by simp [Z']
  have h4 : 10 ≤ Z'.card := by
    refine hten Z' ⟨a0, (hmem _).2 ?_⟩ fun a ha => ?_
    · have : pos a0 = v0 := by
        rw [← Λ.vert_lab v0, ha0]
        exact congrArg (fun b => Λ.vert b _) (bool_beq _ _)
      rw [this]
      exact hv0
    · rw [hmem] at ha
      obtain ⟨x, hx, y, hy, hne, h4, h5⟩ := h2 _ ha
      have key : ∀ x : G.V, x ∈ Z → G.compl.graph.Adj (pos a) x → ∃ b, b ∈ Z' ∧ E a b ∧ pos b = x := by
        intro x hx h
        obtain ⟨b, hb⟩ := h3 x hx
        obtain ⟨a1, a2⟩ := Λ.adj_compl hE h
        have e1 : Λ.lab (pos a) = .inl a := by
          simp only [pos, vert, lab]
          cases (σ a == s) <;> simp
        have e2 : isA (pos a) = (σ a == s) := by
          simp only [pos, vert, isA]
          cases (σ a == s) <;> simp
        rw [e1, hb] at a2
        have hab : E a b := a2
        have e3 : pos b = x := by
          rw [← Λ.vert_lab x, hb]
          rw [e2] at a1
          exact congrArg (fun b => Λ.vert b _) (bool_part _ _ _ _ (hσ _ _ hab) a1)
        exact ⟨b, (hmem b).2 (e3 ▸ hx), hab, e3⟩
      obtain ⟨b, hb, hab, rfl⟩ := key x hx h4
      obtain ⟨b', hb', hab', rfl⟩ := key y hy h5
      exact ⟨b, hb, b', hb', fun h => hne (h ▸ rfl), hab, hab'⟩
  refine h4.trans (le_trans ?_ hcard)
  exact Finset.card_le_card_of_injOn pos (fun a ha => (hmem a).1 ha) hpos.injOn

include Λ hE in
/-- The two hubs, one on each side, have degree more than three when there are enough leaves. -/
theorem ncard_hubs (h3 : ∀ w, edeg E w ≤ 3) (hX : 3 < Fintype.card X) :
    {v : G.V | 3 < G.compl.deg v}.ncard = 2 := by
  have hs : {v : G.V | 3 < G.compl.deg v} = {Λ.vert true hub, Λ.vert false hub} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Λ.compl_deg hE, rdeg_eq]
    constructor
    · intro hv
      rcases hl : Λ.lab v with w | ⟨⟩ | j <;> rw [hl] at hv
      · exact absurd (h3 w) (by simpa using hv)
      · have := Λ.vert_lab v
        rw [hl] at this
        rw [← this]
        cases isA v <;> simp
      · simp at hv
    · rintro (rfl | rfl) <;> rw [Λ.lab_vert] <;> exact hX
  rw [hs]
  exact Set.ncard_pair fun h => Bool.noConfusion (Λ.vert_inj h).1

variable (h1 : ∀ w, 1 ≤ edeg E w) [Nonempty X]

include Λ hE h1 in
theorem sparseGapOne [DecidableEq W] (σ : W → Bool) (hσ : ∀ w w', E w w' → σ w ≠ σ w')
    (hten : ∀ Z : Finset W, Z.Nonempty → (∀ w ∈ Z, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ E w x ∧ E w y) →
      10 ≤ Z.card) (h3 : ∀ w, edeg E w ≤ 3) {n₀ : ℕ} (hn : 10 ^ 12 ≤ n₀) (hG : n₀ ≤ G.a)
    (hX : 100000 * Fintype.card X ≤ G.a) : G.SparseGapOne n₀ := by
  have hd : ∀ v : G.V, 100000 * G.compl.deg v ≤ G.a := by
    intro v
    rw [Λ.compl_deg hE, rdeg_eq]
    rcases Λ.lab v with w | ⟨⟩ | j
    · have := h3 w
      simp only
      omega
    · exact hX
    · simp only
      omega
  refine ⟨⟨G.nearComplete_of_compl_deg (fun x => ?_) fun y => hd (Sum.inr y), Λ.ab, hG,
    Λ.maxDeg hE h1⟩, Λ.ten_le_length hE σ hσ hten, ?_⟩
  · rw [← Λ.ab]
    exact hd (Sum.inl x)
  · have hs : {v : G.V | 3 < G.compl.deg v} ⊆ {Λ.vert true hub, Λ.vert false hub} := by
      intro v hv
      have hv : 3 < G.compl.deg v := hv
      rw [Λ.compl_deg hE, rdeg_eq] at hv
      rcases hl : Λ.lab v with w | ⟨⟩ | j <;> rw [hl] at hv
      · exact absurd (h3 w) (by simpa using hv)
      · have := Λ.vert_lab v
        rw [hl] at this
        rw [← this]
        cases isA v <;> simp
      · simp at hv
    refine (Set.ncard_le_ncard hs (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
    simp

end Layout
end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
