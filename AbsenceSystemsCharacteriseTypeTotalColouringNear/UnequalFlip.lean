/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System

/-! # Exchange of the two sides, and sides without a vertex of maximum degree

The graph with its two sides exchanged has the same invariants. A graph in which one side has no
vertex of maximum degree is Type 1, by an edge colouring with `D` colours. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

/-- An isomorphism carries total colourings over, so it keeps the total chromatic number. -/
theorem totalChromaticNumber_congr {V W : Type} {H : SimpleGraph V} {K : SimpleGraph W}
    (e : H ≃g K) : totalChromaticNumber H = totalChromaticNumber K := by
  have key : ∀ {V W : Type} {H : SimpleGraph V} {K : SimpleGraph W} (_ : H ≃g K) (k : ℕ),
      (∃ (f : W → Fin k) (g : K.edgeSet → Fin k), IsTotalColouring K f g) →
        ∃ (f : V → Fin k) (g : H.edgeSet → Fin k), IsTotalColouring H f g := by
    intro V W H K e k ⟨f, g, h1, h2, h3⟩
    have hm : ∀ (x : H.edgeSet) (v : V), v ∈ (x : Sym2 V) →
        e v ∈ (e.mapEdgeSet x : Sym2 W) := fun x v hv => Sym2.mem_map.2 ⟨v, hv, rfl⟩
    refine ⟨f ∘ e, g ∘ e.mapEdgeSet, fun u v h => h1 _ _ (e.map_adj_iff.2 h), ?_, ?_⟩
    · rintro x y hne ⟨v, hx, hy⟩
      exact h2 _ _ (e.mapEdgeSet.injective.ne hne) ⟨e v, hm x v hx, hm y v hy⟩
    · rintro v ⟨x, hx, hc⟩
      exact h3 (e v) ⟨e.mapEdgeSet x, hm x v hx, hc⟩
  unfold totalChromaticNumber
  congr 1
  ext k
  exact ⟨key e.symm k, key e k⟩

namespace BipGraph
variable (G : BipGraph)

/-- The graph with its sides exchanged. -/
def flip : BipGraph := ⟨G.b, G.a, G.b_pos, G.a_pos, fun y x => G.adj x y⟩

theorem flip_deg (v : G.V) : G.flip.deg v.swap = G.deg v := by
  rcases v with x | y
  · exact (G.flip.deg_inr x).trans (G.deg_inl x).symm
  · exact (G.flip.deg_inl y).trans (G.deg_inr y).symm

theorem flip_deg' (v : G.flip.V) : G.flip.deg v = G.deg (Sum.swap v) := by
  rcases v with x | y
  · exact G.flip_deg (Sum.inr x)
  · exact G.flip_deg (Sum.inl y)

theorem flip_maxDeg : G.flip.maxDeg = G.maxDeg := by
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    exact (G.flip_deg' v).trans_le (G.deg_le_maxDeg _)
  · exact Finset.sup_le fun v _ => (G.flip_deg v).symm.trans_le (G.flip.deg_le_maxDeg _)

theorem flip_N : G.flip.N = G.N := max_comm _ _

theorem flip_chi : G.flip.chi = G.chi := by
  refine (totalChromaticNumber_congr (H := G.graph) (K := G.flip.graph)
    ⟨Equiv.sumComm _ _, fun {u v} => ?_⟩).symm
  rcases u with x | y <;> rcases v with x' | y'
  · exact iff_of_false G.flip.graph_adj_rr G.graph_adj_ll
  · exact G.flip.graph_adj_rl.trans G.graph_adj_lr.symm
  · exact G.flip.graph_adj_lr.trans G.graph_adj_rl.symm
  · exact iff_of_false G.flip.graph_adj_ll G.graph_adj_rr

variable {G}

theorem NearComplete.flip (h : G.NearComplete) : G.flip.NearComplete := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [show G.flip.deg (Sum.inl x) = _ from G.flip_deg (Sum.inr x)]
    exact h.2 x
  · rw [show G.flip.deg (Sum.inr y) = _ from G.flip_deg (Sum.inl y)]
    exact h.1 y

theorem HasAbsenceSystem.flip (h : G.HasAbsenceSystem) : G.flip.HasAbsenceSystem := by
  obtain ⟨P, f, h1, h2, h3, h4⟩ := h
  unfold HasAbsenceSystem
  rw [flip_maxDeg]
  refine ⟨fun v => P v.swap, fun v => f v.swap, fun v => ?_, fun u v h => h2 _ _ ?_,
    fun v => h3 _, fun c => (h4 c).symm⟩
  · exact (h1 _).trans (congrArg (G.maxDeg + 1 - ·) (G.flip_deg' v).symm)
  · rcases u with x | y <;> rcases v with x' | y'
    · exact absurd h G.flip.graph_adj_ll
    · exact G.graph_adj_rl.2 (G.flip.graph_adj_lr.1 h)
    · exact G.graph_adj_lr.2 (G.flip.graph_adj_rl.1 h)
    · exact absurd h G.flip.graph_adj_rr

/-- If no vertex of `A` has maximum degree, colour the edges with `D` colours, give every vertex of
`A` a colour that it misses, and give `B` the last colour. -/
theorem type_one_of_no_max_left (h : ∀ x, G.deg (Sum.inl x) ≠ G.maxDeg) :
    G.chi = G.maxDeg + 1 := by
  classical
  obtain ⟨c, h0, h1, h2⟩ := exists_edge_colouring G.adj G.maxDeg
    (fun x => by rw [← deg_inl']; exact G.deg_le_maxDeg _)
    (fun y => by rw [← deg_inr']; exact G.deg_le_maxDeg _)
  have hm : ∀ x, ∃ k < G.maxDeg, ∀ y, G.adj x y → c x y ≠ k := by
    intro x
    by_contra hn
    push Not at hn
    have hs : Finset.range G.maxDeg ⊆ (Finset.univ.filter fun y => G.adj x y).image (c x) := by
      intro k hk
      obtain ⟨y, hy, e⟩ := hn k (Finset.mem_range.1 hk)
      exact Finset.mem_image.2 ⟨y, by simpa using hy, e⟩
    have := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [Finset.card_range, ← deg_inl'] at this
    exact h x (le_antisymm (G.deg_le_maxDeg _) this)
  choose m hm1 hm2 using hm
  let c' : Fin G.a → Fin G.b → Fin (G.maxDeg + 1) := fun x y => Fin.ofNat _ (c x y)
  have hc : ∀ x y, G.adj x y → (c' x y).val = c x y := fun x y h =>
    Nat.mod_eq_of_lt (by have := h0 x y h; omega)
  refine chi_eq_of_colouring (f := Sum.elim (fun x => ⟨m x, by have := hm1 x; omega⟩)
    fun _ => ⟨G.maxDeg, by omega⟩) (g := G.edgeColouring c') (isTotal_edgeColouring ?_ ?_ ?_)
  · intro x y y' h h' hne e
    exact h1 x y y' h h' hne (by rw [← hc _ _ h, ← hc _ _ h', e])
  · intro x x' y h h' hne e
    exact h2 x x' y h h' hne (by rw [← hc _ _ h, ← hc _ _ h', e])
  · intro x y h
    have h3 := h0 x y h
    have h4 := hc x y h
    have h5 := hm1 x
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have : m x = G.maxDeg := congrArg Fin.val e
      omega
    · exact hm2 x y h (h4.symm.trans (congrArg Fin.val e))
    · have : c x y = G.maxDeg := h4.symm.trans (congrArg Fin.val e)
      omega

theorem type_one_of_no_max_right (h : ∀ y, G.deg (Sum.inr y) ≠ G.maxDeg) :
    G.chi = G.maxDeg + 1 := by
  rw [← flip_chi, ← flip_maxDeg]
  refine type_one_of_no_max_left fun x => ?_
  rw [flip_maxDeg, show G.flip.deg (Sum.inl x) = _ from G.flip_deg (Sum.inr x)]
  exact h x

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
