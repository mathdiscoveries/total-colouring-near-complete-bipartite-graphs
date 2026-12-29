/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes

/-! # Counting the classes of a class system

The identity (C) of the written proof for equal sides, and the disjoint complete bipartite graphs in
the bipartite complement of a graph with a total colouring with `D + 1` colours. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {G : BipGraph}

section
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The total excess on `A` equals the total excess on `B`. -/
theorem sum_excess (hab : G.a = G.b) (f : G.V → K) :
    ∑ c, (G.ownA f c - G.ownB f c) = ∑ c, (G.ownB f c - G.ownA f c) := by
  have h1 := G.sum_ownA f
  have h2 := G.sum_ownB f
  have h3 : ∑ c, (G.ownA f c - G.ownB f c) + ∑ c, G.ownB f c =
      ∑ c, (G.ownB f c - G.ownA f c) + ∑ c, G.ownA f c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by omega
  omega

/-- The smaller sides of the classes and the total excess add up to `n`. -/
theorem sum_min_add_excess (f : G.V → K) :
    ∑ c, min (G.ownA f c) (G.ownB f c) + ∑ c, (G.ownA f c - G.ownB f c) = G.a := by
  rw [← G.sum_ownA f, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by omega

/-- The identity (C): the number of nonempty classes plus the sum of `min (s, t) - 1` equals the sum
of `min (s, t)` plus the number of classes that meet only one side. -/
theorem card_classes (f : G.V → K) :
    (Finset.univ.filter fun c => 0 < G.ownA f c ∨ 0 < G.ownB f c).card +
        ∑ c, (min (G.ownA f c) (G.ownB f c) - 1) =
      ∑ c, min (G.ownA f c) (G.ownB f c) +
        (Finset.univ.filter fun c => 0 < G.ownA f c ∧ G.ownB f c = 0).card +
        (Finset.univ.filter fun c => G.ownA f c = 0 ∧ 0 < G.ownB f c).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> omega

theorem card_classes_le (f : G.V → K) :
    (Finset.univ.filter fun c => 0 < G.ownA f c ∨ 0 < G.ownB f c).card ≤ Fintype.card K :=
  Finset.card_le_univ _

end

/-- The units on `B` are at most the shortfall. -/
theorem sum_holdB_le (hab : G.a = G.b) {K : Type*} [Fintype K] [DecidableEq K]
    {S : G.V → Finset K} (hS : ∀ v, (S v).card ≤ G.deficiency v) :
    ∑ c, G.holdB S c ≤ G.shortfall := by
  rw [sum_holdB, (G.shortfall_eq hab).2]
  exact Finset.sum_le_sum fun _ _ => hS _

theorem sum_holdA_le (hab : G.a = G.b) {K : Type*} [Fintype K] [DecidableEq K]
    {S : G.V → Finset K} (hS : ∀ v, (S v).card ≤ G.deficiency v) :
    ∑ c, G.holdA S c ≤ G.shortfall := by
  rw [sum_holdA, (G.shortfall_eq hab).1]
  exact Finset.sum_le_sum fun _ _ => hS _

end BipGraph
open BipGraph

/-- The first sentence of (4b) without a density or size hypothesis. For equal sides of size `n`, if
`χ''(G) = D + 1` then `J` contains pairwise vertex-disjoint `K_{s i, s i}` with `s i ≥ 2` and with
the sum of the `s i - 1` at least `n - D - 1 - d`. This number is read as `0` when it is negative. -/
theorem packing_of_type_one (G : BipGraph) (h : G.a = G.b) (h1 : G.chi = G.maxDeg + 1) :
    HasBicliquePacking G.compl.graph (G.a - G.maxDeg - 1 - G.shortfall) := by
  classical
  obtain ⟨f, S, hf, hfS, hS, hA, hB⟩ := ((G.hasAbsenceSystem_of_chi h1).hasClassSystem h).normal
  have e1 : ∑ c, (G.ownA f c - G.ownB f c) ≤ G.shortfall := by
    rw [← Finset.sum_congr rfl fun c _ => hB c]
    exact sum_holdB_le h hS
  have e2 := sum_min_add_excess f
  have e3 := card_classes f
  have e4 := card_classes_le f
  rw [Fintype.card_fin] at e4
  let W : Finset (Fin (G.maxDeg + 1)) :=
    Finset.univ.filter fun c => 2 ≤ min (G.ownA f c) (G.ownB f c)
  let e : Fin W.card ≃ W := W.equivFin.symm
  let m : Fin W.card → ℕ := fun i => min (G.ownA f (e i)) (G.ownB f (e i))
  have hφ : ∀ i : Fin W.card, ∃ (α : Fin (m i) ↪ Fin G.a) (β : Fin (m i) ↪ Fin G.b),
      (∀ j, f (Sum.inl (α j)) = e i) ∧ ∀ j, f (Sum.inr (β j)) = e i := by
    intro i
    obtain ⟨α⟩ : Nonempty (Fin (m i) ↪ {x : Fin G.a // f (Sum.inl x) = e i}) := by
      refine Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact min_le_left _ _
    obtain ⟨β⟩ : Nonempty (Fin (m i) ↪ {x : Fin G.b // f (Sum.inr x) = e i}) := by
      refine Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact min_le_right _ _
    exact ⟨α.trans (Embedding.subtype _), β.trans (Embedding.subtype _), fun j => (α j).2,
      fun j => (β j).2⟩
  choose α β hα hβ using hφ
  have hadj : ∀ i j k, G.compl.graph.Adj (Sum.inl (α i j)) (Sum.inr (β i k)) := fun i j k =>
    G.compl.graph_adj_lr.2 fun h => hf _ _ h ((hα i j).trans (hβ i k).symm)
  refine ⟨W.card, m, fun i => ⟨⟨Sum.map (α i) (β i), ?_⟩, ?_⟩, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rintro (u | u) (v | v) huv
    · simp at huv
    · exact hadj i u v
    · exact (hadj i v u).symm
    · simp at huv
  · exact (α i).injective.sumMap (β i).injective
  · exact (Finset.mem_filter.1 (e i).2).2
  · rw [Set.disjoint_left]
    have key : ∀ i v, f (Sum.map (α i) (β i) v) = e i := by
      rintro i (v | v)
      exacts [hα i v, hβ i v]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine hij (e.injective (Subtype.ext ?_))
    rw [← key i u, ← key j v]
    exact congrArg f hv.symm
  · have e5 : ∑ i, (m i - 1) = ∑ c, (min (G.ownA f c) (G.ownB f c) - 1) := by
      rw [Equiv.sum_comp e fun c : W => min (G.ownA f c) (G.ownB f c) - 1,
        Finset.sum_coe_sort W fun c => min (G.ownA f c) (G.ownB f c) - 1]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have : ¬ 2 ≤ min (G.ownA f c) (G.ownB f c) := fun h =>
        hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega
    rw [e5]
    omega

/-- Two different vertices with two different common neighbours lie on a cycle with four edges. -/
theorem SquareFree.false_of_adj {V : Type} {H : SimpleGraph V} (h : SquareFree H) {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y) (h1 : H.Adj u x) (h2 : H.Adj v x) (h3 : H.Adj v y)
    (h4 : H.Adj u y) : False := by
  refine h u (.cons h1 (.cons h2.symm (.cons h3 (.cons h4.symm .nil)))) ?_ rfl
  have a1 := h1.ne
  have a2 := h2.ne
  have a3 := h3.ne
  have a4 := h4.ne
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp [SimpleGraph.Walk.isPath_def, huv, huv.symm, hxy, a1, a1.symm, a2.symm, a3, a4.symm]

/-- A graph without a cycle with four edges only has packings with the sum `0`. -/
theorem SquareFree.packing_eq_zero {V : Type} {H : SimpleGraph V} (h : SquareFree H) {t : ℕ}
    (hp : HasBicliquePacking H t) : t = 0 := by
  obtain ⟨r, s, φ, hs, -, ht⟩ := hp
  rcases r.eq_zero_or_pos with rfl | hr
  · simpa using ht
  · exfalso
    let i : Fin r := ⟨0, hr⟩
    have h2 := hs i
    let p : Fin (s i) := ⟨0, by omega⟩
    let q : Fin (s i) := ⟨1, by omega⟩
    have hpq : p ≠ q := fun e => by simpa [p, q] using congrArg Fin.val e
    have hadj : ∀ j k : Fin (s i), H.Adj (φ i (Sum.inl j)) (φ i (Sum.inr k)) := fun j k =>
      (φ i).toHom.map_rel (by simp)
    exact h.false_of_adj (u := φ i (Sum.inl p)) (v := φ i (Sum.inl q)) (x := φ i (Sum.inr p))
      (y := φ i (Sum.inr q)) (fun e => hpq (by simpa using (φ i).injective e))
      (fun e => hpq (by simpa using (φ i).injective e)) (hadj _ _) (hadj _ _) (hadj _ _) (hadj _ _)

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
