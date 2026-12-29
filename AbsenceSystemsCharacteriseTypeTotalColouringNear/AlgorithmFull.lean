/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.AlgorithmMatching
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GraphCode

/-! # The algorithm for `h = 0`

The condition `n ≤ e(J) + ν(J)` of part (4c) as a question about perfect matchings: add `e(J)` new
vertices to each side of `J` and join each of them to the whole opposite side. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
open BipGraph

variable (G : BipGraph)

/-! ## The matching number as the size of a partial injection -/

theorem bddAbove_matching : BddAbove {m : ℕ | ∃ M : Finset (Sym2 G.V),
    (M : Set (Sym2 G.V)) ⊆ G.graph.edgeSet ∧
    (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : G.V, ¬ (v ∈ e ∧ v ∈ e')) ∧ M.card = m} := by
  classical
  refine ⟨Fintype.card (Sym2 G.V), ?_⟩
  rintro m ⟨M, -, -, rfl⟩
  exact Finset.card_le_univ M

theorem exists_injection : ∃ (S : Finset (Fin G.a)) (g : Fin G.a → Fin G.b),
    S.card = matchingNumber G.graph ∧ Set.InjOn g S ∧ ∀ x ∈ S, G.adj x (g x) := by
  classical
  obtain ⟨M, h1, h2, h3⟩ := Nat.sSup_mem (s := {m : ℕ | ∃ M : Finset (Sym2 G.V),
    (M : Set (Sym2 G.V)) ⊆ G.graph.edgeSet ∧
    (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : G.V, ¬ (v ∈ e ∧ v ∈ e')) ∧ M.card = m})
    ⟨0, ∅, by simp, by simp, rfl⟩ (bddAbove_matching G)
  let S : Finset (Fin G.a) := Finset.univ.filter fun x => ∃ y, s(Sum.inl x, Sum.inr y) ∈ M
  have h4 : ∀ x ∈ S, ∃ y : Fin G.b, s((Sum.inl x : G.V), Sum.inr y) ∈ M :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have : Nonempty (Fin G.b) := ⟨⟨0, G.b_pos⟩⟩
  choose! g hg using h4
  have key : ∀ e ∈ M, ∀ e' ∈ M, ∀ v : G.V, v ∈ e → v ∈ e' → e = e' := fun e he e' he' v hv hv' => by
    by_contra hne
    exact h2 e he e' he' hne v ⟨hv, hv'⟩
  refine ⟨S, g, ?_, ?_, fun x hx => ?_⟩
  · change S.card = sSup _
    rw [← h3]
    refine Finset.card_bij (fun x _ => s((Sum.inl x : G.V), Sum.inr (g x))) hg ?_ ?_
    · intro x _ x' _ e
      have e : x = x' ∧ g x = g x' := by simpa using e
      exact e.1
    · intro e he
      obtain ⟨x, y, hxy, h5⟩ := G.exists_ends ⟨e, h1 he⟩
      simp only at h5
      subst h5
      have hx : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, y, he⟩
      exact ⟨x, hx, key _ (hg x hx) _ he (Sum.inl x) (by simp) (by simp)⟩
  · intro x hx x' hx' e
    have := key _ (hg x hx) _ (hg x' hx') (Sum.inr (g x)) (by simp) (by simp [e])
    simp only [Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at this
    exact this.1
  · exact G.graph_adj_lr.1 (h1 (hg x hx))

theorem card_le_matchingNumber (S : Finset (Fin G.a)) (g : Fin G.a → Fin G.b)
    (hg : Set.InjOn g S) (h : ∀ x ∈ S, G.adj x (g x)) : S.card ≤ matchingNumber G.graph := by
  classical
  refine le_csSup (bddAbove_matching G)
    ⟨S.image fun x => s((Sum.inl x : G.V), Sum.inr (g x)), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact G.graph_adj_lr.2 (h x hx)
  · intro e he e' he' hne v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 he'
    obtain ⟨h1, h2⟩ := hv
    rw [Sym2.mem_iff] at h1 h2
    have : x = x' := by
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact Sum.inl_injective h2
      · cases h2
      · cases h2
      · exact hg hx hx' (Sum.inr_injective h2)
    exact hne (by rw [this])
  · refine Finset.card_image_of_injective _ fun x x' e => ?_
    simp only [Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at e
    exact e.1

/-! ## The enlarged graph -/

/-- With `d` new vertices on each side, joined to the whole opposite side, there is a perfect matching
exactly if the old graph has a matching that leaves at most `d` vertices of `A` uncovered. -/
theorem enlarged_iff (hab : G.a = G.b) (d : ℕ) :
    (∃ σ : Fin (G.a + d) ≃ Fin (G.a + d), ∀ i, G.a ≤ i.val ∨ G.a ≤ (σ i).val ∨
      ∃ (hi : i.val < G.a) (hj : (σ i).val < G.b), G.adj ⟨i, hi⟩ ⟨σ i, hj⟩) ↔
      G.a ≤ d + matchingNumber G.graph := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    let up : Fin G.a → Fin (G.a + d) := Fin.castAdd d
    let S : Finset (Fin G.a) := Finset.univ.filter fun x => (σ (up x)).val < G.a
    let g : Fin G.a → Fin G.b := fun x =>
      if h : (σ (up x)).val < G.b then ⟨_, h⟩ else ⟨0, G.b_pos⟩
    have hS : ∀ x ∈ S, (σ (up x)).val < G.a := fun x hx => (Finset.mem_filter.1 hx).2
    have hgS : ∀ x ∈ S, (g x).val = (σ (up x)).val := fun x hx => by
      have h : (σ (up x)).val < G.b := (hS x hx).trans_eq hab
      simp only [g, dite_eq_left h]
    have hup : Injective up := Fin.castAdd_injective _ _
    have h1 : S.card ≤ matchingNumber G.graph := by
      refine card_le_matchingNumber G S g ?_ ?_
      · intro x hx x' hx' e
        have := congrArg Fin.val e
        rw [hgS x hx, hgS x' hx'] at this
        exact hup (σ.injective (Fin.ext this))
      · intro x hx
        rcases hσ (up x) with h | h | ⟨hi, hj, h⟩
        · exact absurd x.2 (not_lt.2 h)
        · exact absurd (hS x hx) (not_lt.2 h)
        · have : g x = ⟨_, hj⟩ := Fin.ext (hgS x hx)
          rw [this]; exact h
    have h2 : (Finset.univ.filter fun x => ¬ (σ (up x)).val < G.a).card ≤ d := by
      have : (Finset.univ.filter fun x => ¬ (σ (up x)).val < G.a).card ≤
          (Finset.range d).card := by
        refine Finset.card_le_card_of_injOn (fun x => (σ (up x)).val - G.a) (fun x hx => ?_) ?_
        · have hx := (Finset.mem_filter.1 hx).2
          have := (σ (up x)).2
          refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
          change (σ (up x)).val - G.a < d
          omega
        · intro x hx x' hx' e
          have hx := (Finset.mem_filter.1 hx).2
          have hx' := (Finset.mem_filter.1 hx').2
          have e : (σ (up x)).val - G.a = (σ (up x')).val - G.a := e
          exact hup (σ.injective (Fin.ext (by omega)))
      simpa using this
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
      (fun x => (σ (up x)).val < G.a)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    change S.card + _ = _ at h3
    omega
  · intro h
    obtain ⟨S, g, h1, h2, h3⟩ := exists_injection G
    have h4 : Fintype.card {x // x ∉ S} ≤ Fintype.card (Fin d) := by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨ι⟩ := Embedding.nonempty_of_card_le h4
    let φ : Fin (G.a + d) → Fin (G.a + d) := fun i =>
      if hi : i.val < G.a then if hS : (⟨i, hi⟩ : Fin G.a) ∈ S then
        ⟨g ⟨i, hi⟩, by have := (g ⟨i, hi⟩).2; omega⟩ else ⟨G.a + ι ⟨_, hS⟩, by omega⟩ else i
    have p1 : ∀ (i : Fin (G.a + d)) (hi : i.val < G.a) (_ : (⟨i, hi⟩ : Fin G.a) ∈ S), (φ i).val = g ⟨i, hi⟩ :=
      fun i hi hS => by simp only [φ, dite_eq_left hi, dite_eq_left hS]
    have p2 : ∀ (i : Fin (G.a + d)) (hi : i.val < G.a) (hS : (⟨i, hi⟩ : Fin G.a) ∉ S),
        (φ i).val = G.a + ι ⟨_, hS⟩ :=
      fun i hi hS => by simp only [φ, dite_eq_left hi, dite_eq_right hS]
    obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin (G.a + d))
      (t := (Finset.univ : Finset (Fin (G.a + d)))) (by simp)
      (s := Finset.univ.filter fun i => i.val < G.a) (f := φ) (Finset.subset_univ _) (by
        intro i hi j hj hij
        have hi : i.val < G.a := by simpa using hi
        have hj : j.val < G.a := by simpa using hj
        have hij := congrArg Fin.val hij
        by_cases a1 : (⟨i, hi⟩ : Fin G.a) ∈ S <;> by_cases a2 : (⟨j, hj⟩ : Fin G.a) ∈ S
        · rw [p1 i hi a1, p1 j hj a2] at hij
          have := congrArg Fin.val (h2 a1 a2 (Fin.ext hij))
          exact Fin.ext this
        · rw [p1 i hi a1, p2 j hj a2] at hij
          have := (g ⟨i, hi⟩).2; omega
        · rw [p2 i hi a1, p1 j hj a2] at hij
          have := (g ⟨j, hj⟩).2; omega
        · rw [p2 i hi a1, p2 j hj a2] at hij
          have := ι.injective (Fin.ext (Nat.add_left_cancel hij))
          have := congrArg (fun z => z.1.val) this
          exact Fin.ext this)
    refine ⟨e.trans (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x), fun i => ?_⟩
    change _ ∨ G.a ≤ (e i).1.val ∨ ∃ (hi : _) (hj : (e i).1.val < G.b), G.adj _ ⟨(e i).1.val, hj⟩
    by_cases hi : i.val < G.a
    · have h5 := he i (by simpa using hi)
      rw [h5]
      right
      by_cases hS : (⟨i, hi⟩ : Fin G.a) ∈ S
      · right
        have h6 := p1 i hi hS
        refine ⟨hi, h6 ▸ (g ⟨i, hi⟩).2, ?_⟩
        have : (⟨(φ i).val, h6 ▸ (g ⟨i, hi⟩).2⟩ : Fin G.b) = g ⟨i, hi⟩ := Fin.ext h6
        rw [this]
        exact h3 _ hS
      · left
        rw [p2 i hi hS]; exact Nat.le_add_right _ _
    · exact Or.inl (not_lt.1 hi)

/-! ## The decision -/

/-- A list with one entry for every missing edge, computed from the bit string. -/
def missing (w : List Bool) : List ℕ :=
  (idxA w).flatMap fun x => (idxB w).filter fun y => !adjBit w x y

/-- The relation of the enlarged graph. -/
def enlarged (w : List Bool) (i j : ℕ) : Bool :=
  (decide (sideA w ≤ i) || decide (sideA w ≤ j)) || !adjBit w i j

/-- The decision for `h = 0`. -/
def decideFull (w : List Bool) : Bool :=
  hasPerfect (idxA w ++ missing w).length (enlarged w)

theorem polyTime_decideFull : PolyTime decideFull := by
  refine polyTime_hasPerfect (u := fun w => Unary.mk (idxA w ++ missing w).length)
    (r := enlarged) ?_ ?_
  · unfold missing
    refine PolyTime.mk_length (PolyTime.append polyTime_idxA (PolyTime.flatMap polyTime_idxA
      (PolyTime.filter (polyTime_idxB.comp' (PolyTime.fst PolyTime.id')) ?_)))
    with_reducible_and_instances fun_prop
  · unfold enlarged
    with_reducible_and_instances fun_prop

theorem length_missing : (missing G.encode).length = G.compl.edgeCount := by
  classical
  rw [missing, List.length_flatMap, idxA_encode, edgeCount_eq_sum_A]
  have h1 : ∀ x : Fin G.a, ((idxB G.encode).filter fun y => !adjBit G.encode x y).length =
      G.compl.deg (Sum.inl x) := by
    intro x
    rw [idxB_encode, length_filter_range, compl_deg_inl']
    refine congrArg _ (Finset.filter_congr fun y _ => ?_)
    rw [← adjBit_encode]
    simp
  have h2 : ∀ (n : ℕ) (F : ℕ → ℕ), ((List.range n).map F).sum = ∑ i : Fin n, F i := by
    intro n F
    rw [Fin.sum_univ_eq_sum_range, Finset.sum_range]
    rw [← Fin.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [h2]
  exact Finset.sum_congr rfl fun x _ => h1 x

theorem decideFull_iff (hab : G.a = G.b) : decideFull G.encode = true ↔
    G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph := by
  rw [decideFull, hasPerfect_iff, List.length_append, length_missing, idxA_encode,
    List.length_range]
  refine Iff.trans ?_ (enlarged_iff G.compl hab G.compl.edgeCount)
  refine exists_congr fun σ => forall_congr' fun i => ?_
  change enlarged _ _ _ = true ↔ G.a ≤ i.val ∨ G.a ≤ (σ i).val ∨
    ∃ (hi : i.val < G.a) (hj : (σ i).val < G.b), ¬ G.adj ⟨i, hi⟩ ⟨σ i, hj⟩
  simp only [enlarged, sideA_encode, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  by_cases hi : i.val < G.a
  · by_cases hj : (σ i).val < G.b
    · have := G.adjBit_encode ⟨i, hi⟩ ⟨σ i, hj⟩
      simp only at this
      simp [← this, hi, hj]
    · have : G.a ≤ (σ i).val := by omega
      simp [this]
  · simp [not_lt.1 hi]

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
end
end
