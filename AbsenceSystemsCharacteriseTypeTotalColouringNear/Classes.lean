/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System

/-! # Class systems on equal sides

A class system consists of a proper vertex colouring and, for every vertex, a set of at most
`def(v)` further colours, such that every colour occurs equally often on the two sides. For equal
sides and small deficiencies it can be completed to an absence system. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable (G : BipGraph)

section
variable {K : Type*} [DecidableEq K]

/-- The number of vertices of `A` in the class `c`. -/
def ownA (f : G.V → K) (c : K) : ℕ := (Finset.univ.filter fun x : Fin G.a => f (Sum.inl x) = c).card

/-- The number of vertices of `B` in the class `c`. -/
def ownB (f : G.V → K) (c : K) : ℕ := (Finset.univ.filter fun y : Fin G.b => f (Sum.inr y) = c).card

/-- The number of vertices of `A` that hold a unit of the colour `c`. -/
def holdA (S : G.V → Finset K) (c : K) : ℕ :=
  (Finset.univ.filter fun x : Fin G.a => c ∈ S (Sum.inl x)).card

/-- The number of vertices of `B` that hold a unit of the colour `c`. -/
def holdB (S : G.V → Finset K) (c : K) : ℕ :=
  (Finset.univ.filter fun y : Fin G.b => c ∈ S (Sum.inr y)).card

variable [Fintype K]

theorem sum_ownA (f : G.V → K) : ∑ c, G.ownA f c = G.a := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin G.a => f (Sum.inl x))
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem sum_ownB (f : G.V → K) : ∑ c, G.ownB f c = G.b := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin G.b => f (Sum.inr x))
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem sum_holdA (S : G.V → Finset K) : ∑ c, G.holdA S c = ∑ x, (S (Sum.inl x)).card :=
  (sum_card_eq_sum_count fun x => S (Sum.inl x)).symm

theorem sum_holdB (S : G.V → Finset K) : ∑ c, G.holdB S c = ∑ x, (S (Sum.inr x)).card :=
  (sum_card_eq_sum_count fun x => S (Sum.inr x)).symm

end

/-- A class system for `G`: own colours `f v`, which colour the vertices properly, and units `S v`,
at most `def(v)` of them and none equal to `f v`, such that every colour occurs equally often on the
two sides. -/
def HasClassSystem : Prop :=
  ∃ (f : G.V → Fin (G.maxDeg + 1)) (S : G.V → Finset (Fin (G.maxDeg + 1))),
    (∀ u v, G.graph.Adj u v → f u ≠ f v) ∧ (∀ v, f v ∉ S v) ∧ (∀ v, (S v).card ≤ G.deficiency v) ∧
      ∀ c, G.ownA f c + G.holdA S c = G.ownB f c + G.holdB S c

variable {G}

theorem proper_iff {K : Type*} {f : G.V → K} : (∀ u v, G.graph.Adj u v → f u ≠ f v) ↔
    ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y) := by
  constructor
  · exact fun h x y hxy => h _ _ (G.graph_adj_lr.2 hxy)
  · rintro h (x | y) (x' | y') ha
    · exact absurd ha G.graph_adj_ll
    · exact h _ _ (G.graph_adj_lr.1 ha)
    · exact (h _ _ (G.graph_adj_rl.1 ha)).symm
    · exact absurd ha G.graph_adj_rr

/-- The part of a family of finite sets in which the element `c` is kept in only `t c` of the sets. -/
theorem exists_trim {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (S : I → Finset K) (t : K → ℕ) (ht : ∀ c, t c ≤ (Finset.univ.filter fun i => c ∈ S i).card) :
    ∃ S' : I → Finset K, (∀ i, S' i ⊆ S i) ∧
      ∀ c, (Finset.univ.filter fun i => c ∈ S' i).card = t c := by
  choose W hW hc using fun c => Finset.exists_subset_card_eq (ht c)
  refine ⟨fun i => Finset.univ.filter fun c => i ∈ W c, fun i c h => ?_, fun c => ?_⟩
  · exact (Finset.mem_filter.1 (hW c (Finset.mem_filter.1 h).2)).2
  · rw [← hc c]
    congr 1
    ext i
    simp

/-- Trim the two restrictions of the supply map `S` to the required excesses and embed the
colour set `K` into the palette of `D + 1` colours. -/
theorem hasClassSystem_of_supplies {K : Type*} [Fintype K] [DecidableEq K]
    (hK : Fintype.card K ≤ G.maxDeg + 1) (f : G.V → K) (S : G.V → Finset K)
    (hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y)) (hfS : ∀ v, f v ∉ S v)
    (hS : ∀ v, (S v).card ≤ G.deficiency v)
    (hB : ∀ c, G.ownA f c ≤ G.ownB f c + G.holdB S c)
    (hA : ∀ c, G.ownB f c ≤ G.ownA f c + G.holdA S c) : G.HasClassSystem := by
  classical
  obtain ⟨SA, hA1, hA2⟩ := exists_trim (fun x => S (Sum.inl x)) (fun c => G.ownB f c - G.ownA f c)
    fun c => by have := hA c; unfold holdA at this; omega
  obtain ⟨SB, hB1, hB2⟩ := exists_trim (fun x => S (Sum.inr x)) (fun c => G.ownA f c - G.ownB f c)
    fun c => by have := hB c; unfold holdB at this; omega
  obtain ⟨e⟩ : Nonempty (K ↪ Fin (G.maxDeg + 1)) :=
    Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hsub : ∀ v, Sum.elim SA SB v ⊆ S v := by rintro (x | y); exacts [hA1 x, hB1 y]
  refine ⟨fun v => e (f v), fun v => (Sum.elim SA SB v).map e, ?_, ?_, ?_, ?_⟩
  · exact proper_iff.2 fun x y h he => hf x y h (e.injective he)
  · intro v h
    rw [Finset.mem_map' e] at h
    exact hfS v (hsub v h)
  · intro v
    rw [Finset.card_map]
    exact (Finset.card_le_card (hsub v)).trans (hS v)
  · intro c
    by_cases hc : ∃ k, e k = c
    · obtain ⟨k, rfl⟩ := hc
      have h1 := hA2 k
      have h2 := hB2 k
      simp only [ownA, ownB, holdA, holdB, e.injective.eq_iff, Finset.mem_map', Sum.elim_inl,
        Sum.elim_inr] at h1 h2 ⊢
      rw [h1, h2]
      omega
    · have h0 : ∀ k, e k ≠ c := fun k hk => hc ⟨k, hk⟩
      simp [ownA, ownB, holdA, holdB, h0]

/-- An absence system is a class system: the units are the colours of `P v` other than `f v`. -/
theorem HasAbsenceSystem.hasClassSystem (hab : G.a = G.b) (h : G.HasAbsenceSystem) :
    G.HasClassSystem := by
  obtain ⟨P, f, hP, hf, hfP, hb⟩ := h
  refine ⟨f, fun v => (P v).erase (f v), hf, fun v => Finset.notMem_erase _ _, fun v => ?_,
    fun c => ?_⟩
  · rw [Finset.card_erase_of_mem (hfP v), hP]
    have := G.deg_add_deficiency v
    omega
  · have key : ∀ {n : ℕ} (i : Fin n → G.V),
        (Finset.univ.filter fun x => f (i x) = c).card +
          (Finset.univ.filter fun x => c ∈ (P (i x)).erase (f (i x))).card =
          (Finset.univ.filter fun x => c ∈ P (i x)).card := by
      intro n i
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (h | h)
          · exact h ▸ hfP _
          · exact h.2
        · intro h
          by_cases h' : f (i x) = c
          · exact Or.inl h'
          · exact Or.inr ⟨fun e => h' e.symm, h⟩
      · rw [Finset.disjoint_filter]
        intro x _ h h'
        exact (Finset.mem_erase.1 h').1 h.symm
    have h1 : G.ownA f c + G.holdA (fun v => (P v).erase (f v)) c = G.absentA P c := key Sum.inl
    have h2 : G.ownB f c + G.holdB (fun v => (P v).erase (f v)) c = G.absentB P c := key Sum.inr
    have h3 := hb c
    have h4 : G.absentA P c ≤ G.a := (Finset.card_filter_le _ _).trans (by simp)
    have h5 : G.absentB P c ≤ G.b := (Finset.card_filter_le _ _).trans (by simp)
    omega

/-- A class system in which the units on `B` make up exactly the excesses on `A`, and conversely. -/
theorem HasClassSystem.normal (h : G.HasClassSystem) :
    ∃ (f : G.V → Fin (G.maxDeg + 1)) (S : G.V → Finset (Fin (G.maxDeg + 1))),
      (∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y)) ∧ (∀ v, f v ∉ S v) ∧
      (∀ v, (S v).card ≤ G.deficiency v) ∧ (∀ c, G.holdA S c = G.ownB f c - G.ownA f c) ∧
        ∀ c, G.holdB S c = G.ownA f c - G.ownB f c := by
  classical
  obtain ⟨f, S, hf, hfS, hS, hb⟩ := h
  obtain ⟨SA, hA1, hA2⟩ := exists_trim (fun x => S (Sum.inl x)) (fun c => G.ownB f c - G.ownA f c)
    fun c => by have := hb c; unfold holdA at this; omega
  obtain ⟨SB, hB1, hB2⟩ := exists_trim (fun x => S (Sum.inr x)) (fun c => G.ownA f c - G.ownB f c)
    fun c => by have := hb c; unfold holdB at this; omega
  have hsub : ∀ v, Sum.elim SA SB v ⊆ S v := by rintro (x | y); exacts [hA1 x, hB1 y]
  exact ⟨f, Sum.elim SA SB, proper_iff.1 hf, fun v hv => hfS v (hsub v hv),
    fun v => (Finset.card_le_card (hsub v)).trans (hS v), hA2, hB2⟩

theorem card_filter_update {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (S : I → Finset K) (i : I) {c : K} (hc : c ∉ S i) (k : K) :
    (Finset.univ.filter fun j => k ∈ Function.update S i (insert c (S i)) j).card =
      (Finset.univ.filter fun j => k ∈ S j).card + if k = c then 1 else 0 := by
  by_cases hk : k = c
  · subst hk
    rw [ite_eq_left rfl, ← Finset.card_insert_of_notMem (a := i)
      (s := Finset.univ.filter fun j => k ∈ S j) (by simpa using hc)]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [ite_eq_right hk, add_zero]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp [hk]
    · simp [Function.update_of_ne hj]

/-- Completion of a class system on equal sides: as long as units are left, one on each side get a
common colour that neither of the two vertices has. -/
theorem HasClassSystem.hasAbsenceSystem (hab : G.a = G.b) {M : ℕ}
    (hM : ∀ v, G.deficiency v ≤ M) (hD : 2 * M + 2 ≤ G.maxDeg + 1) (h : G.HasClassSystem) :
    G.HasAbsenceSystem := by
  obtain ⟨f, S, hf, hfS, hS, hb⟩ := h
  have hd := G.shortfall_eq hab
  -- induction on the number of units that are left on `A`
  obtain ⟨S, hfS, hS, hb⟩ : ∃ S : G.V → Finset (Fin (G.maxDeg + 1)), (∀ v, f v ∉ S v) ∧
      (∀ v, (S v).card = G.deficiency v) ∧
      ∀ c, G.ownA f c + G.holdA S c = G.ownB f c + G.holdB S c := by
    induction hr : (∑ x, G.deficiency (Sum.inl x)) - ∑ x, (S (Sum.inl x)).card using
      Nat.strong_induction_on generalizing S with
    | _ r ih =>
    have e1 : ∑ x, (S (Sum.inl x)).card = ∑ y, (S (Sum.inr y)).card := by
      have := Finset.sum_congr rfl fun c (_ : c ∈ (Finset.univ : Finset (Fin (G.maxDeg + 1)))) => hb c
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ownA, sum_ownB, sum_holdA,
        sum_holdB] at this
      omega
    have e2 : ∑ x, G.deficiency (Sum.inl x) = ∑ y, G.deficiency (Sum.inr y) := hd.1.symm.trans hd.2
    by_cases hx : ∃ x, (S (Sum.inl x)).card < G.deficiency (Sum.inl x)
    · obtain ⟨x, hx⟩ := hx
      have l1 : ∑ x, (S (Sum.inl x)).card < ∑ x, G.deficiency (Sum.inl x) :=
        Finset.sum_lt_sum (fun x _ => hS _) ⟨x, Finset.mem_univ _, hx⟩
      obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_sum_lt (e1 ▸ e2 ▸ l1 :
        ∑ y, (S (Sum.inr y)).card < ∑ y, G.deficiency (Sum.inr y))
      obtain ⟨c, hc⟩ : ∃ c, c ∉ (insert (f (Sum.inl x)) (S (Sum.inl x))) ∪
          insert (f (Sum.inr y)) (S (Sum.inr y)) := by
        by_contra hn
        push Not at hn
        have h1 := Finset.card_le_card (fun c _ => hn c :
          (Finset.univ : Finset (Fin (G.maxDeg + 1))) ⊆ _)
        have h2 := h1.trans (Finset.card_union_le _ _)
        have h3 := Finset.card_insert_le (f (Sum.inl x)) (S (Sum.inl x))
        have h4 := Finset.card_insert_le (f (Sum.inr y)) (S (Sum.inr y))
        rw [Finset.card_univ, Fintype.card_fin] at h2
        have := hM (Sum.inl x)
        have := hM (Sum.inr y)
        omega
      simp only [Finset.mem_union, Finset.mem_insert, not_or] at hc
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
      let SA := Function.update (fun x => S (Sum.inl x)) x (insert c (S (Sum.inl x)))
      let SB := Function.update (fun x => S (Sum.inr x)) y (insert c (S (Sum.inr y)))
      have hSA : ∀ z, SA z = if z = x then insert c (S (Sum.inl z)) else S (Sum.inl z) := by
        intro z
        by_cases hz : z = x
        · subst hz; simp [SA]
        · simp [SA, hz]
      have hSB : ∀ z, SB z = if z = y then insert c (S (Sum.inr z)) else S (Sum.inr z) := by
        intro z
        by_cases hz : z = y
        · subst hz; simp [SB]
        · simp [SB, hz]
      refine ih _ ?_ (Sum.elim SA SB) ?_ ?_ ?_ rfl
      · have l2 : ∑ z, (S (Sum.inl z)).card < ∑ z, (Sum.elim SA SB (Sum.inl z)).card := by
          refine Finset.sum_lt_sum (fun z _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
          · rw [Sum.elim_inl, hSA]
            split_ifs
            · exact Finset.card_le_card (Finset.subset_insert _ _)
            · exact le_rfl
          · rw [Sum.elim_inl, hSA, ite_eq_left rfl, Finset.card_insert_of_notMem c2]
            exact Nat.lt_succ_self _
        omega
      · rintro (z | z)
        · rw [Sum.elim_inl, hSA]
          split_ifs with hz
          · subst hz
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => c1 h.symm, hfS _⟩
          · exact hfS _
        · rw [Sum.elim_inr, hSB]
          split_ifs with hz
          · subst hz
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => c3 h.symm, hfS _⟩
          · exact hfS _
      · rintro (z | z)
        · rw [Sum.elim_inl, hSA]
          split_ifs with hz
          · subst hz
            rw [Finset.card_insert_of_notMem c2]
            omega
          · exact hS _
        · rw [Sum.elim_inr, hSB]
          split_ifs with hz
          · subst hz
            rw [Finset.card_insert_of_notMem c4]
            omega
          · exact hS _
      · intro k
        have h1 : G.holdA (Sum.elim SA SB) k = G.holdA S k + if k = c then 1 else 0 :=
          card_filter_update (fun x => S (Sum.inl x)) x c2 k
        have h2 : G.holdB (Sum.elim SA SB) k = G.holdB S k + if k = c then 1 else 0 :=
          card_filter_update (fun x => S (Sum.inr x)) y c4 k
        have h3 := hb k
        omega
    · push Not at hx
      refine ⟨S, hfS, ?_, hb⟩
      have h1 : ∀ x, (S (Sum.inl x)).card = G.deficiency (Sum.inl x) := fun x =>
        le_antisymm (hS _) (hx x)
      have h2 : ∑ y, (S (Sum.inr y)).card = ∑ y, G.deficiency (Sum.inr y) := by
        rw [← e1, ← e2]
        exact Finset.sum_congr rfl fun x _ => h1 x
      have h3 := (Finset.sum_eq_sum_iff_of_le fun y _ => hS (Sum.inr y)).1 h2
      rintro (x | y)
      · exact h1 x
      · exact h3 y (Finset.mem_univ _)
  refine ⟨fun v => insert (f v) (S v), f, fun v => ?_, hf, fun v => Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem (hfS v), hS]
    have := G.deg_add_deficiency v
    omega
  · have key : ∀ {n : ℕ} (i : Fin n → G.V) (c),
        (Finset.univ.filter fun x => c ∈ insert (f (i x)) (S (i x))).card =
          (Finset.univ.filter fun x => f (i x) = c).card +
          (Finset.univ.filter fun x => c ∈ S (i x)).card := by
      intro n i c
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp [eq_comm]
      · rw [Finset.disjoint_filter]
        rintro x _ rfl
        exact hfS _
    intro c
    have h1 : G.absentA (fun v => insert (f v) (S v)) c = _ := key Sum.inl c
    have h2 : G.absentB (fun v => insert (f v) (S v)) c = _ := key Sum.inr c
    have h3 := hb c
    unfold ownA ownB holdA holdB at h3
    omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
