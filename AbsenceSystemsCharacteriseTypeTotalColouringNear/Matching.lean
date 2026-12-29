/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Matchings, edge colourings and zero-one matrices

Consequences of Hall's theorem that the other files use: perfect matchings of dense bipartite
graphs, edge colourings of a bipartite graph with as many colours as its maximum degree, zero-one
matrices with bounded rows, prescribed column sums and forbidden cells, and cyclic dealing. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

/-- Hall's theorem between two finite sets of equal size in which every element misses at most half
of the other set. -/
theorem exists_equiv_of_dense {α β : Type*} {X : Finset α}
    {Y : Finset β} (R : α → β → Prop) [∀ x y, Decidable (R x y)] (hc : X.card = Y.card)
    (hX : ∀ x ∈ X, 2 * (Y.filter fun y => ¬ R x y).card ≤ X.card)
    (hY : ∀ y ∈ Y, 2 * (X.filter fun x => ¬ R x y).card ≤ X.card) :
    ∃ e : X ≃ Y, ∀ x : X, R x (e x) := by
  classical
  let t : X → Finset β := fun x => Y.filter fun y => R x y
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases h : 2 * s.card ≤ X.card
    · have h1 : (t x).card ≤ (s.biUnion t).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem t hx)
      have h2 := Finset.card_filter_add_card_filter_not (s := Y) (fun y => R x y)
      have h3 := hX x x.2
      change (t x).card + _ = _ at h2
      omega
    · have h1 : Y ⊆ s.biUnion t := by
        intro y hy
        by_contra hn
        have h2 : s.map (Embedding.subtype _) ⊆ X.filter fun x => ¬ R x y := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
          refine Finset.mem_filter.2 ⟨z'.2, fun hr => hn ?_⟩
          exact Finset.mem_biUnion.2 ⟨z', hz', Finset.mem_filter.2 ⟨hy, hr⟩⟩
        have h3 := Finset.card_le_card h2
        rw [Finset.card_map] at h3
        have := hY y hy
        omega
      have h4 : s.card ≤ X.card := by simpa using s.card_le_univ
      exact h4.trans (hc.trans_le (Finset.card_le_card h1))
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let g : X → Y := fun x => ⟨f x, (Finset.mem_filter.1 (hm x)).1⟩
  have hg : Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun x y h => hf (congrArg Subtype.val h), by simpa using hc⟩
  exact ⟨Equiv.ofBijective g hg, fun x => (Finset.mem_filter.1 (hm x)).2⟩

/-! ## Regular matrices and edge colourings -/

/-- A square matrix of natural numbers with all row and column sums `D` is a sum of `D` permutation
matrices. -/
theorem exists_perms_of_regular {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ) :
    ∀ M : ι → ι → ℕ, (∀ i, ∑ j, M i j = D) → (∀ j, ∑ i, M i j = D) →
      ∃ σ : Fin D → ι ≃ ι, ∀ i j, M i j = (Finset.univ.filter fun c => σ c i = j).card := by
  induction D with
  | zero =>
    intro M h1 _
    refine ⟨fun c => c.elim0, fun i j => ?_⟩
    have := Finset.sum_eq_zero_iff.1 (h1 i) j (Finset.mem_univ j)
    simpa using this
  | succ D ih =>
    intro M h1 h2
    let t : ι → Finset ι := fun i => Finset.univ.filter fun j => M i j ≠ 0
    have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
      intro s
      have e1 : ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j = s.card * (D + 1) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← h1 i]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        by_contra h
        exact hj (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
      have e2 : ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j ≤ (s.biUnion t).card * (D + 1) := by
        rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← h2 j]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact Nat.le_of_mul_le_mul_right (e1 ▸ e2) (Nat.succ_pos D)
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have hbij : Bijective f := Finite.injective_iff_bijective.1 hf
    let τ : ι ≃ ι := Equiv.ofBijective f hbij
    have hpos : ∀ i, M i (τ i) ≠ 0 := fun i => (Finset.mem_filter.1 (hm i)).2
    have hle : ∀ i j, (if τ i = j then 1 else 0) ≤ M i j := by
      intro i j
      split_ifs with h
      · subst h; exact Nat.one_le_iff_ne_zero.2 (hpos i)
      · exact Nat.zero_le _
    obtain ⟨σ, hσ⟩ := ih (fun i j => M i j - if τ i = j then 1 else 0)
      (fun i => by
        rw [Finset.sum_tsub_distrib _ fun j _ => hle i j, h1]; simp)
      (fun j => by
        rw [Finset.sum_tsub_distrib _ fun i _ => hle i j, h2]
        have : (∑ i, if τ i = j then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (τ.symm j)] <;> simp +contextual [Equiv.eq_symm_apply]
        omega)
    refine ⟨Fin.cons τ σ, fun i j => ?_⟩
    have h3 := hσ i j
    have h4 := hle i j
    rw [Finset.card_filter] at h3 ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- A bipartite graph in which all degrees are at most `D` has a proper edge colouring with `D`
colours. -/
theorem exists_edge_colouring {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] (D : ℕ)
    (hα : ∀ x, (Finset.univ.filter fun y => R x y).card ≤ D)
    (hβ : ∀ y, (Finset.univ.filter fun x => R x y).card ≤ D) :
    ∃ c : α → β → ℕ, (∀ x y, R x y → c x y < D) ∧
      (∀ x y y', R x y → R x y' → y ≠ y' → c x y ≠ c x y') ∧
      ∀ x x' y, R x y → R x' y → x ≠ x' → c x y ≠ c x' y := by
  classical
  let M : α ⊕ β → α ⊕ β → ℕ := fun u v => match u, v with
    | .inl x, .inl x' => if x = x' then D - (Finset.univ.filter fun y => R x y).card else 0
    | .inl x, .inr y => if R x y then 1 else 0
    | .inr y, .inl x => if R x y then 1 else 0
    | .inr y, .inr y' => if y = y' then D - (Finset.univ.filter fun x => R x y).card else 0
  have h1 : ∀ i, ∑ j, M i j = D := by
    rintro (x | y)
    · have := hα x
      simp only [M, Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.card_filter]
      omega
    · have := hβ y
      simp only [M, Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.card_filter]
      omega
  have hsym : ∀ i j, M i j = M j i := by
    rintro (x | y) (x' | y')
    · simp only [M]
      by_cases h : x = x'
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · rfl
    · rfl
    · simp only [M]
      by_cases h : y = y'
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  obtain ⟨σ, hσ⟩ := exists_perms_of_regular D M h1 fun j => by
    rw [← h1 j]; exact Finset.sum_congr rfl fun i _ => hsym i j
  have hex : ∀ x y, R x y → ∃ c : Fin D, σ c (.inl x) = .inr y := by
    intro x y h
    have h2 : M (.inl x) (.inr y) = 1 := ite_eq_left h
    have h2 := (hσ (.inl x) (.inr y)).symm.trans h2
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (h2 ▸ Nat.one_pos)
    exact ⟨c, (Finset.mem_filter.1 hc).2⟩
  refine ⟨fun x y => if h : R x y then (hex x y h).choose else 0, fun x y h => ?_,
    fun x y y' h h' hne e => ?_, fun x x' y h h' hne e => ?_⟩
  · simp only [h, dite_true]
    exact Fin.is_lt _
  · simp only [h, h', dite_true] at e
    have e1 := (hex x y h).choose_spec
    have e2 := (hex x y' h').choose_spec
    rw [Fin.ext e] at e1
    exact hne (Sum.inr_injective (e1.symm.trans e2))
  · simp only [h, h', dite_true] at e
    have e1 := (hex x y h).choose_spec
    have e2 := (hex x' y h').choose_spec
    rw [Fin.ext e] at e1
    exact hne (Sum.inl_injective ((σ _).injective (e1.trans e2.symm)))

/-! ## Zero-one matrices -/

/-- Zero-one matrices with allowed cells `Ω`, row sums at most `r` and column sums `t`. Condition
(F) of the written proof is sufficient. The proof applies Hall's theorem to the graph with a pair of
vertices for each allowed cell, instead of a flow. -/
theorem exists_matrix {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Ω : I → J → Prop) [∀ i j, Decidable (Ω i j)] (r : I → ℕ) (t : J → ℕ)
    (h : ∀ W : Finset J, ∑ j ∈ W, t j ≤ ∑ i, min (r i) (W.filter fun j => Ω i j).card) :
    ∃ R : I → Finset J, (∀ i, (R i).card ≤ r i) ∧ (∀ i, ∀ j ∈ R i, Ω i j) ∧
      ∀ j, (Finset.univ.filter fun i => j ∈ R i).card = t j := by
  -- left: column units and cells, right: row units and cells
  classical
  let L := (Σ j : J, Fin (t j)) ⊕ {p : I × J // Ω p.1 p.2}
  let K := (Σ i : I, Fin (r i)) ⊕ {p : I × J // Ω p.1 p.2}
  let nb : L → Finset K := fun l => match l with
    | .inl u => Finset.univ.filter fun k => match k with
      | .inl _ => False
      | .inr p => p.1.2 = u.1
    | .inr p => Finset.univ.filter fun k => match k with
      | .inl u => u.1 = p.1.1
      | .inr p' => p' = p
  have hall : ∀ s : Finset L, s.card ≤ (s.biUnion nb).card := by
    intro s
    let W : Finset J := Finset.univ.filter fun j => ∃ k, (Sum.inl ⟨j, k⟩ : L) ∈ s
    let E : Finset {p : I × J // Ω p.1 p.2} := Finset.univ.filter fun p => (Sum.inr p : L) ∈ s
    let Q : Finset I := E.image fun p => p.1.1
    have c1 : s.card ≤ ∑ j ∈ W, t j + E.card := by
      have h1 : s ⊆ (W.sigma fun j => (Finset.univ : Finset (Fin (t j)))).disjSum E := by
        rintro (⟨j, k⟩ | p) hs
        · exact Finset.inl_mem_disjSum.2 (Finset.mem_sigma.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hs⟩, Finset.mem_univ _⟩)
        · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
      have h2 := Finset.card_le_card h1
      rwa [Finset.card_disjSum, Finset.card_sigma, Finset.sum_congr rfl fun j _ =>
        (Finset.card_univ.trans (Fintype.card_fin (t j)))] at h2
    -- cells in the columns `W` whose row is not used by `E`
    let F : Finset {p : I × J // Ω p.1 p.2} :=
      Finset.univ.filter fun p => p.1.2 ∈ W ∧ p.1.1 ∉ Q
    have hEF : Disjoint E F := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      exact (Finset.mem_filter.1 hp').2.2 (Finset.mem_image_of_mem _ hp)
    have c2 : ∑ i ∈ Q, r i + (E.card + F.card) ≤ (s.biUnion nb).card := by
      have h1 : (Q.sigma fun i => (Finset.univ : Finset (Fin (r i)))).disjSum (E ∪ F) ⊆
          s.biUnion nb := by
        rintro (⟨i, k⟩ | p) hk
        · have h2 := (Finset.mem_sigma.1 (Finset.inl_mem_disjSum.1 hk)).1
          obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 h2
          refine Finset.mem_biUnion.2 ⟨(.inr p : L), (Finset.mem_filter.1 hp).2, ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpi.symm⟩
        · rcases Finset.mem_union.1 (Finset.inr_mem_disjSum.1 hk) with hp | hp
          · refine Finset.mem_biUnion.2 ⟨(.inr p : L), (Finset.mem_filter.1 hp).2, ?_⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).2.1).2
            refine Finset.mem_biUnion.2 ⟨(.inl ⟨p.1.2, k⟩ : L), hk, ?_⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      have h2 := Finset.card_le_card h1
      rwa [Finset.card_disjSum, Finset.card_sigma, Finset.sum_congr rfl fun i _ =>
        (Finset.card_univ.trans (Fintype.card_fin (r i))), Finset.card_union_of_disjoint hEF] at h2
    have c3 : F.card = ∑ i ∈ Qᶜ, (W.filter fun j => Ω i j).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij' (fun p _ => ⟨p.1.1, p.1.2⟩)
        (fun q hq => ⟨(q.1, q.2), (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        have := (Finset.mem_filter.1 hp).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_compl.2 this.2, Finset.mem_filter.2 ⟨this.1, p.2⟩⟩
      · intro q hq
        have h1 := Finset.mem_sigma.1 hq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1.2).1,
          Finset.mem_compl.1 h1.1⟩
      · intro p _; rfl
      · intro q _; rfl
    have c4 : ∑ i, min (r i) (W.filter fun j => Ω i j).card ≤
        ∑ i ∈ Q, r i + ∑ i ∈ Qᶜ, (W.filter fun j => Ω i j).card := by
      rw [← Finset.sum_add_sum_compl Q]
      exact Nat.add_le_add (Finset.sum_le_sum fun i _ => min_le_left _ _)
        (Finset.sum_le_sum fun i _ => min_le_right _ _)
    have := h W
    omega
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).1 hall
  -- a cell belongs to the matrix if its left vertex goes to a row unit
  let S : I → J → Prop := fun i j => ∃ (hp : Ω i j) (k : Fin (r i)), f (.inr ⟨(i, j), hp⟩) = .inl ⟨i, k⟩
  have hcell : ∀ (i : I) (j : J) (hp : Ω i j), ¬ S i j → f (.inr ⟨(i, j), hp⟩) = .inr ⟨(i, j), hp⟩ := by
    intro i j hp hS
    have h1 := (Finset.mem_filter.1 (hm (.inr ⟨(i, j), hp⟩))).2
    rcases hfe : f (.inr ⟨(i, j), hp⟩) with ⟨i', k⟩ | p'
    · rw [hfe] at h1
      have h1 : i' = i := h1
      subst h1
      exact absurd ⟨hp, k, hfe⟩ hS
    · rw [hfe] at h1
      exact congrArg Sum.inr h1
  classical
  have hcol : ∀ j, t j ≤ (Finset.univ.filter fun i => S i j).card := by
    intro j
    have h1 : ∀ k : Fin (t j), ∃ i, ∃ hp : Ω i j, f (.inl ⟨j, k⟩) = .inr ⟨(i, j), hp⟩ := by
      intro k
      have h1 := (Finset.mem_filter.1 (hm (.inl ⟨j, k⟩))).2
      rcases hfe : f (.inl ⟨j, k⟩) with u | ⟨⟨i', j'⟩, hp⟩
      · rw [hfe] at h1; exact h1.elim
      · rw [hfe] at h1
        have h1 : j' = j := h1
        subst h1
        exact ⟨i', hp, rfl⟩
    choose g hg hgf using h1
    have hS : ∀ k, S (g k) j := by
      intro k
      by_contra hn
      have := hf ((hgf k).trans (hcell _ _ (hg k) hn).symm)
      cases this
    have hinj : Injective g := by
      intro k k' e
      have h2 : f (.inl ⟨j, k⟩) = f (.inl ⟨j, k'⟩) := by
        rw [hgf k, hgf k']
        congr 2
        exact Prod.ext e rfl
      exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (hf h2))).2
    calc t j = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card fun i hi => by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hS k⟩
  have hrow : ∀ i, (Finset.univ.filter fun j => S i j).card ≤ r i := by
    intro i
    let g : {j // S i j} → Fin (r i) := fun j => j.2.choose_spec.choose
    have hg : ∀ j : {j // S i j}, f (.inr ⟨(i, j.1), j.2.choose⟩) = .inl ⟨i, g j⟩ :=
      fun j => j.2.choose_spec.choose_spec
    have hinj : Injective g := by
      intro j j' e
      have h2 := hf ((hg j).trans ((by rw [e] : (Sum.inl ⟨i, g j⟩ : K) = .inl ⟨i, g j'⟩).trans
        (hg j').symm))
      exact Subtype.ext (congrArg (fun p => p.1.2) (Sum.inr_injective h2))
    have := Fintype.card_le_of_injective g hinj
    classical
    rwa [Fintype.card_fin, Fintype.card_subtype] at this
  -- thin out each column to the exact number
  choose C hC1 hC2 using fun j => Finset.exists_subset_card_eq (hcol j)
  refine ⟨fun i => Finset.univ.filter fun j => i ∈ C j, fun i => le_trans (Finset.card_le_card
    fun j hj => ?_) (hrow i), fun i j hj => ?_, fun j => ?_⟩
  · have := hC1 j (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).2⟩
  · have := hC1 j (Finset.mem_filter.1 hj).2
    exact (Finset.mem_filter.1 this).2.choose
  · rw [← hC2 j]
    congr 1
    ext i
    simp

/-- Double counting of a family of finite sets. -/
theorem sum_card_eq_sum_count {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (R : I → Finset J) :
    ∑ i, (R i).card = ∑ j, (Finset.univ.filter fun i => j ∈ R i).card := by
  have h : ∀ i, (R i).card = ∑ j, if j ∈ R i then 1 else 0 := fun i => by simp
  simp only [h, Finset.card_filter]
  exact Finset.sum_comm

/-- With equal totals the row sums are exact. -/
theorem exists_matrix_exact {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Ω : I → J → Prop) [∀ i j, Decidable (Ω i j)] (r : I → ℕ) (t : J → ℕ)
    (hs : ∑ i, r i = ∑ j, t j)
    (h : ∀ W : Finset J, ∑ j ∈ W, t j ≤ ∑ i, min (r i) (W.filter fun j => Ω i j).card) :
    ∃ R : I → Finset J, (∀ i, (R i).card = r i) ∧ (∀ i, ∀ j ∈ R i, Ω i j) ∧
      ∀ j, (Finset.univ.filter fun i => j ∈ R i).card = t j := by
  obtain ⟨R, h1, h2, h3⟩ := exists_matrix Ω r t h
  refine ⟨R, fun i => ?_, h2, h3⟩
  have h4 : ∑ i, (R i).card = ∑ i, r i := by
    rw [sum_card_eq_sum_count, hs]
    exact Finset.sum_congr rfl fun j _ => h3 j
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => h1 i).1 h4 i (Finset.mem_univ i)

/-! ## Cyclic dealing -/

/-- Deal the numbers `0, …, S - 1` in consecutive blocks of the prescribed sizes, and read them
modulo `m`. No block has a repeated residue if all sizes are at most `m`. -/
theorem exists_cyclic_deal {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m) (r : I → ℕ)
    (hr : ∀ i, r i ≤ m) :
    ∃ R : I → Finset (Fin m), (∀ i, (R i).card = r i) ∧
      ∀ c : Fin m, (Finset.univ.filter fun i => c ∈ R i).card =
        ((Finset.range (∑ i, r i)).filter fun k => k % m = c).card := by
  classical
  let e : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) :=
    (Fintype.equivFinOfCardEq (by simp))
  -- use an enumeration in which every block is an interval
  let n := Fintype.card I
  let u : Fin n ≃ I := (Fintype.equivFin I).symm
  let s : ℕ → ℕ := fun k => ∑ j : Fin n, if j.val < k then r (u j) else 0
  have hs : ∀ j : Fin n, s (j + 1) = s j + r (u j) := by
    intro j
    have h1 : ∀ i : Fin n, (if i.val < j.val + 1 then r (u i) else 0) =
        (if i.val < j.val then r (u i) else 0) + if i = j then r (u i) else 0 := by
      intro i
      by_cases h : i = j
      · subst h; simp
      · have : i.val ≠ j.val := fun e => h (Fin.ext e)
        by_cases h' : i.val < j.val
        · rw [ite_eq_left (by omega), ite_eq_left h', ite_eq_right h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h', ite_eq_right h]
    simp only [s, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmono : Monotone s := by
    intro k k' h
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  have htot : s n = ∑ i, r i := by
    rw [← Equiv.sum_comp u]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left j.2
  have h0 : s 0 = 0 := by simp [s]
  let R : I → Finset (Fin m) := fun i =>
    (Finset.Ico (s (u.symm i)) (s (u.symm i) + r i)).image fun k => ⟨k % m, Nat.mod_lt _ hm⟩
  have hinj : ∀ i, Set.InjOn (fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m))
      (Finset.Ico (s (u.symm i)) (s (u.symm i) + r i) : Set ℕ) := by
    intro i k hk k' hk' e
    have e1 : k % m = k' % m := congrArg Fin.val e
    have hk := Finset.mem_Ico.1 hk
    have hk' := Finset.mem_Ico.1 hk'
    have := hr i
    rcases le_total k k' with h | h
    · have h2 := (Nat.modEq_iff_dvd' h).1 e1
      have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
      omega
    · have h2 := (Nat.modEq_iff_dvd' h).1 e1.symm
      have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
      omega
  refine ⟨R, fun i => ?_, fun c => ?_⟩
  · rw [Finset.card_image_of_injOn (hinj i), Nat.card_Ico]
    omega
  · -- every number below the total lies in exactly one block
    have hblock : ∀ N ≤ n, ((Finset.range (s N)).filter fun k => k % m = c).card =
        ∑ j : Fin n, if j.val < N then
          ((Finset.Ico (s j) (s j + r (u j))).filter fun k => k % m = c).card else 0 := by
      intro N
      induction N with
      | zero => intro _; simp [h0]
      | succ N ih =>
        intro hN
        have h1 : ∀ i : Fin n, (if i.val < N + 1 then
            ((Finset.Ico (s i) (s i + r (u i))).filter fun k => k % m = c).card else 0) =
            (if i.val < N then
              ((Finset.Ico (s i) (s i + r (u i))).filter fun k => k % m = c).card else 0) +
            if i = ⟨N, hN⟩ then
              ((Finset.Ico (s i) (s i + r (u i))).filter fun k => k % m = c).card else 0 := by
          intro i
          by_cases h : i = ⟨N, hN⟩
          · subst h; simp
          · have : i.val ≠ N := fun e => h (Fin.ext e)
            by_cases h' : i.val < N
            · rw [ite_eq_left (by omega), ite_eq_left h', ite_eq_right h]; rfl
            · rw [ite_eq_right (by omega), ite_eq_right h', ite_eq_right h]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← ih (by omega), ← Finset.card_union_of_disjoint]
        · congr 1
          ext k
          have h2 := hs ⟨N, hN⟩
          have h3 := hmono (Nat.le_succ N)
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          simp only at h2
          constructor
          · rintro ⟨h4, h5⟩
            by_cases h6 : k < s N
            · exact Or.inl ⟨h6, h5⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, h5⟩
          · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
            · exact ⟨by omega, h5⟩
            · exact ⟨by omega, h5⟩
        · rw [Finset.disjoint_left]
          intro k hk hk'
          have h4 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
          have h5 : s N ≤ k := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk').1).1
          omega
    rw [← htot, hblock n le_rfl, Finset.card_filter, ← Equiv.sum_comp u]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left j.2]
    have h1 : ((Finset.Ico (s j) (s j + r (u j))).filter fun k => k % m = c).card ≤ 1 := by
      refine Finset.card_le_one.2 fun k hk k' hk' => ?_
      have hk := Finset.mem_filter.1 hk
      have hk' := Finset.mem_filter.1 hk'
      refine hinj (u j) ?_ ?_ (Fin.ext (hk.2.trans hk'.2.symm))
      · simpa using hk.1
      · simpa using hk'.1
    split_ifs with h
    · obtain ⟨k, hk, e⟩ := Finset.mem_image.1 h
      refine le_antisymm (Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨by simpa using hk, ?_⟩⟩) h1
      exact congrArg Fin.val e
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk e => h ?_)).symm
      exact Finset.mem_image.2 ⟨k, by simpa using hk, Fin.ext e⟩

/-- The number of `k < S` with residue `c` modulo `m`. -/
theorem card_residue (S : ℕ) {m : ℕ} (c : Fin m) :
    ((Finset.range S).filter fun k => k % m = c).card =
      S / m + if c.val < S % m then 1 else 0 := by
  have h := Nat.count_modEq_card (r := m) S (Fin.pos c) c.val
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt c.2] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  rw [Nat.ModEq, Nat.mod_eq_of_lt c.2]

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
