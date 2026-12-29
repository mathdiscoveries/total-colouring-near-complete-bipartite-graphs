/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalClasses
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Sides whose sizes differ by one, with `D < |A|`

The classes are missing stars centred in `A`, given by a largest assignment of `B` to `A` with
capacity two, together with pairs and single vertices of the rest. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {n₀ : ℕ} {G : BipGraph}

/-- `j` disjoint missing cherries centred in `A`, as an assignment of `B` to `A`. -/
theorem exists_cherries (hG : G.NearComplete) {h : ℕ} (hh : 1 ≤ h)
    (hA : ∀ x, h + 1 ≤ G.compl.deg (Sum.inl x)) (hha : 100000 * h ≤ G.a) (j : ℕ) (hj : j ≤ 2 * h) :
    ∃ (φ : Fin G.b → Option (Fin G.a)) (C : Finset (Fin G.a)), (∀ y x, φ y = some x → ¬ G.adj x y) ∧
      C.card = j ∧ ∀ x, load φ x = if x ∈ C then 2 else 0 := by
  classical
  induction j with
  | zero => exact ⟨fun _ => none, ∅, by simp, rfl, by simp [load]⟩
  | succ j ih =>
    obtain ⟨φ, C, h1, h2, h3⟩ := ih (by omega)
    let U := Finset.univ.filter fun y => φ y ≠ none
    have hU : U.card = 2 * j := by
      have k1 := card_none_add_sum_load φ
      have k2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.b)))
        (fun y => φ y = none)
      have k3 : ∑ x, load φ x = 2 * j := by
        simp only [h3, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, h2, smul_eq_mul]
        ring
      rw [Finset.card_univ] at k2
      change (Finset.univ.filter fun y => ¬ φ y = none).card = _
      omega
    obtain ⟨x, hxC, hx⟩ : ∃ x, x ∉ C ∧ 1 < (Finset.univ.filter fun y => ¬ G.adj x y ∧ y ∉ U).card := by
      by_contra hn
      push Not at hn
      have k1 : ∀ x ∈ Cᶜ, h ≤ (U.filter fun y => ¬ G.adj x y).card := by
        intro x hx
        have k2 := hn x (Finset.mem_compl.1 hx)
        have k3 := hA x
        rw [compl_deg_inl'] at k3
        have k4 : (Finset.univ.filter fun y => ¬ G.adj x y) ⊆
            (Finset.univ.filter fun y => ¬ G.adj x y ∧ y ∉ U) ∪ U.filter fun y => ¬ G.adj x y := by
          intro y hy
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          by_cases hyU : y ∈ U
          · exact Or.inr ⟨hyU, hy⟩
          · exact Or.inl ⟨hy, hyU⟩
        have k5 := (Finset.card_le_card k4).trans (Finset.card_union_le _ _)
        omega
      have k2 := Finset.card_nsmul_le_sum _ _ _ k1
      have k3 : ∑ x ∈ Cᶜ, (U.filter fun y => ¬ G.adj x y).card =
          ∑ y ∈ U, (Cᶜ.filter fun x => ¬ G.adj x y).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun x y => ¬ G.adj x y
      have k4 : ∑ y ∈ U, (Cᶜ.filter fun x => ¬ G.adj x y).card ≤ U.card * (G.a / 100000) := by
        refine (Finset.sum_le_card_nsmul U _ (G.a / 100000) fun y _ => ?_).trans (by simp)
        have k5 := hG.inr y
        rw [compl_deg_inr'] at k5
        have k6 : (Cᶜ.filter fun x => ¬ G.adj x y).card ≤
            (Finset.univ.filter fun x => ¬ G.adj x y).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        omega
      rw [k3, smul_eq_mul, Finset.card_compl, Fintype.card_fin, h2] at k2
      rw [hU] at k4
      have k5 : (G.a - j) * h ≤ 4 * h * (G.a / 100000) :=
        (k2.trans k4).trans (Nat.mul_le_mul_right _ (by omega))
      have k6 : (4 * (G.a / 100000) + 1) * h ≤ (G.a - j) * h := Nat.mul_le_mul_right _ (by omega)
      have k7 : (4 * (G.a / 100000) + 1) * h = 4 * h * (G.a / 100000) + h := by ring
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, not_not] at hy hz
    refine ⟨update (update φ y (some x)) z (some x), insert x C, ?_, ?_, ?_⟩
    · intro y' x' h'
      by_cases e : y' = z
      · subst e; rw [update_self] at h'; cases h'; exact hz.1
      rw [update_of_ne e] at h'
      by_cases e : y' = y
      · subst e; rw [update_self] at h'; cases h'; exact hy.1
      rw [update_of_ne e] at h'
      exact h1 y' x' h'
    · rw [Finset.card_insert_of_notMem hxC, h2]
    · intro x'
      rw [load_update_some (by rw [update_of_ne hyz.symm]; exact hz.2), load_update_some hy.2, h3]
      by_cases e : x' = x
      · subst e; simp [hxC]
      · simp [e]

/-- The case `|B| = |A| + 1`, `D < |A|`. -/
theorem type_one_of_gap_one (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.b = G.a + 1) (hD : G.maxDeg < G.a) : G.chi = G.maxDeg + 1 := by
  classical
  have hNb : G.N = G.b := max_eq_right (by omega)
  have hb : 10 ^ 12 ≤ G.b := by rw [← hNb]; exact hn.trans hN
  obtain ⟨h, hh⟩ : ∃ h, G.a = G.maxDeg + h := ⟨G.a - G.maxDeg, by omega⟩
  have hh1 : 1 ≤ h := by omega
  have hJA : ∀ x : Fin G.a, G.compl.deg (Sum.inl x) = h + 1 + G.deficiency (Sum.inl x) := fun x => by
    have := G.compl_deg_add_maxDeg_inl x
    omega
  have hJB : ∀ y : Fin G.b, h ≤ G.compl.deg (Sum.inr y) := fun y => by
    have := G.compl_deg_add_maxDeg_inr y
    omega
  have hha : 100000 * h ≤ G.a := (Nat.mul_le_mul_left _ (hJB ⟨0, G.b_pos⟩)).trans (hG.inr _)
  obtain ⟨φ₀, C, p1, p2, p3⟩ := exists_cherries hG hh1 (fun x => (Nat.le_add_right _ _).trans (hJA x).ge) hha (2 * h) le_rfl
  obtain ⟨φ, S, h1, h2, h3, h4, h5, -⟩ := exists_max_assignment (E := fun y x => ¬ G.adj x y)
    (fun _ => 2) φ₀ p1 (fun x => by rw [p3]; split_ifs <;> omega)
  set L := (Finset.univ.filter fun y => φ y = none).card with hL
  let σ₀ := (Finset.univ.filter fun x => load φ x = 0).card
  let σ₂ := (Finset.univ.filter fun x => load φ x = 2).card
  have hσ2 : 2 * h ≤ σ₂ := by
    rw [← p2]
    refine Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have k1 := h3 x
    rw [p3, ite_eq_left hx] at k1
    exact le_antisymm (h2 x) k1
  have hσ : σ₀ + 1 = σ₂ + L := by
    have k1 := card_none_add_sum_load φ
    rw [Fintype.card_fin] at k1
    have k2 : ∑ x, (load φ x + if load φ x = 0 then 1 else 0) =
        ∑ x : Fin G.a, (1 + if load φ x = 2 then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have := h2 x
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at k2
    change _ + σ₀ = _ + σ₂ at k2
    omega
  have hLd : L ≤ ∑ x, G.deficiency (Sum.inl x) := by
    let S' := Finset.univ.filter fun y => y ∈ S
    let W := Finset.univ.filter fun x => ∃ y ∈ S, ¬ G.adj x y
    have k1 := card_closed φ S' W (fun y hy => by simpa [S'] using h4 y hy)
      (fun y hy x hx => by simpa [W] using ⟨y, by simpa [S'] using hy, h1 y x hx⟩)
      (fun x hx y hy => by
        obtain ⟨z, hz, hxz⟩ : ∃ y ∈ S, ¬ G.adj x y := by simpa [W] using hx
        simpa [S'] using (h5 z hz x hxz).2 y hy)
    have k2 : ∑ x ∈ W, load φ x = 2 * W.card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨z, hz, hxz⟩ : ∃ y ∈ S, ¬ G.adj x y := by simpa [W] using hx
      exact (h5 z hz x hxz).1
    have k3 : S'.card * h ≤ ∑ y ∈ S', (W.filter fun x => ¬ G.adj x y).card := by
      rw [← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
      have k4 := hJB y
      rw [compl_deg_inr'] at k4
      refine k4.trans (Finset.card_le_card fun x hx => ?_)
      have hx' : ¬ G.adj x y := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, y, by simpa [S'] using hy,
        hx'⟩, hx'⟩
    have k5 : ∑ y ∈ S', (W.filter fun x => ¬ G.adj x y).card =
        ∑ x ∈ W, (S'.filter fun y => ¬ G.adj x y).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun x y => ¬ G.adj x y).symm
    have k6 : ∑ x ∈ W, (S'.filter fun y => ¬ G.adj x y).card ≤
        ∑ x ∈ W, (h + 1 + G.deficiency (Sum.inl x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← hJA, compl_deg_inl']
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have k7 : ∑ x ∈ W, G.deficiency (Sum.inl x) ≤ ∑ x, G.deficiency (Sum.inl x) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ W)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at k6
    rw [← hL, k2] at k1
    rw [k1] at k3
    have k8 : (L + 2 * W.card) * h = L * h + W.card * h + W.card * h := by ring
    have k9 : W.card * (h + 1) = W.card * h + W.card := by ring
    have k10 : L * 1 ≤ L * h := Nat.mul_le_mul_left _ hh1
    have k11 : W.card * 1 ≤ W.card * h := Nat.mul_le_mul_left _ hh1
    omega
  -- the classes
  let m := (L + 1) / 2 + h - 1
  have hm : 2 * m ≤ σ₀ := by omega
  let e : {x // load φ x = 0} ≃ Fin σ₀ := Fintype.equivFinOfCardEq (Fintype.card_subtype _)
  let e' : {y // φ y = none} ≃ Fin L := Fintype.equivFinOfCardEq (Fintype.card_subtype _)
  let g : ℕ → ℕ := fun i => if i < 2 * m then i / 2 else i - m
  have hg : ∀ i, i < σ₀ → g i < σ₀ - m := fun i hi => by
    simp only [g]
    split_ifs <;> omega
  let K := {x // load φ x ≠ 0} ⊕ (Fin (σ₀ - m) ⊕ Fin ((L + 1) / 2))
  have hKc : Fintype.card K ≤ G.maxDeg + 1 := by
    have k1 := Fintype.card_subtype_compl fun x => load φ x = 0
    have k2 : Fintype.card {x // load φ x = 0} = σ₀ := Fintype.card_subtype _
    have k3 : σ₀ ≤ G.a := (Finset.card_filter_le _ _).trans (by simp)
    rw [k2, Fintype.card_fin] at k1
    have k4 : Fintype.card K = Fintype.card {x // load φ x ≠ 0} + ((σ₀ - m) + (L + 1) / 2) := by
      simp [K]
    have k5 : Fintype.card {x // load φ x ≠ 0} = G.a - σ₀ := k1
    omega
  have hfA : ∀ x, ∃ k : K, (∀ h : load φ x ≠ 0, k = .inl ⟨x, h⟩) ∧
      ∀ h : load φ x = 0, k = .inr (.inl ⟨g (e ⟨x, h⟩), hg _ (e ⟨x, h⟩).2⟩) := by
    intro x
    by_cases h : load φ x = 0
    · exact ⟨.inr (.inl ⟨g (e ⟨x, h⟩), hg _ (e ⟨x, h⟩).2⟩), fun h' => absurd h h', fun _ => rfl⟩
    · exact ⟨.inl ⟨x, h⟩, fun _ => rfl, fun h' => absurd h' h⟩
  have hfB : ∀ y, ∃ k : K, (∀ x, φ y = some x → ∃ h, k = .inl ⟨x, h⟩) ∧
      ∀ h : φ y = none, k = .inr (.inr ⟨(e' ⟨y, h⟩).val / 2, by
        have := (e' ⟨y, h⟩).2; omega⟩) := by
    intro y
    by_cases h : φ y = none
    · exact ⟨.inr (.inr ⟨(e' ⟨y, h⟩).val / 2, by have := (e' ⟨y, h⟩).2; omega⟩),
        fun x hx => absurd (h.symm.trans hx) (by simp), fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      have h0 : load φ x ≠ 0 := (Finset.card_pos.2 ⟨y, by simpa using hx⟩).ne'
      refine ⟨.inl ⟨x, h0⟩, fun x' hx' => ?_, fun h' => absurd h' h⟩
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      exact ⟨h0, rfl⟩
  choose fA fA1 fA2 using hfA
  choose fB fB1 fB2 using hfB
  let f : G.V → K := Sum.elim fA fB
  have fA_inl : ∀ x z, fA x = .inl z → z.1 = x := by
    intro x z hz
    by_cases h : load φ x = 0
    · rw [fA2 x h] at hz; cases hz
    · rw [fA1 x h] at hz; cases hz; rfl
  have fA_mid : ∀ x i, fA x = .inr (.inl i) → ∃ h : load φ x = 0, g (e ⟨x, h⟩) = i.val := by
    intro x i hz
    by_cases h : load φ x = 0
    · rw [fA2 x h] at hz; cases hz; exact ⟨h, rfl⟩
    · rw [fA1 x h] at hz; cases hz
  have fA_inr : ∀ x i, fA x ≠ .inr (.inr i) := by
    intro x i hz
    by_cases h : load φ x = 0
    · rw [fA2 x h] at hz; cases hz
    · rw [fA1 x h] at hz; cases hz
  have fB_inl : ∀ y z, fB y = .inl z → φ y = some z.1 := by
    intro y z hz
    cases h : φ y with
    | none => rw [fB2 y h] at hz; cases hz
    | some x =>
      obtain ⟨h', h''⟩ := fB1 y x h
      rw [h''] at hz; cases hz; rfl
  have fB_mid : ∀ y i, fB y ≠ .inr (.inl i) := by
    intro y i hz
    cases h : φ y with
    | none => rw [fB2 y h] at hz; cases hz
    | some x =>
      obtain ⟨h', h''⟩ := fB1 y x h
      rw [h''] at hz; cases hz
  have fB_inr : ∀ y i, fB y = .inr (.inr i) → ∃ h : φ y = none, (e' ⟨y, h⟩).val / 2 = i.val := by
    intro y i hz
    by_cases h : φ y = none
    · rw [fB2 y h] at hz; cases hz; exact ⟨h, rfl⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨h', h''⟩ := fB1 y x hx
      rw [h''] at hz; cases hz
  have cardB : ∀ (i : Fin ((L + 1) / 2)) (s : Finset ℕ), (∀ k, k < L → k / 2 = i.val → k ∈ s) →
      G.ownB f (.inr (.inr i)) ≤ s.card := by
    intro i s hs
    have k1 : ∀ y ∈ Finset.univ.filter fun y => f (Sum.inr y) = .inr (.inr i),
        ∃ h : φ y = none, (e' ⟨y, h⟩).val / 2 = i.val := fun y hy =>
      fB_inr y i (Finset.mem_filter.1 hy).2
    refine Finset.card_le_card_of_injOn
      (fun y => if h : φ y = none then (e' ⟨y, h⟩).val else 0) (fun y hy => ?_) fun y hy z hz hyz => ?_
    · obtain ⟨h, h'⟩ := k1 y hy
      simp only [h, dite_true]
      exact hs _ (e' ⟨y, h⟩).2 h'
    · obtain ⟨h, -⟩ := k1 y hy
      obtain ⟨h', -⟩ := k1 z hz
      simp only [h, h', dite_true] at hyz
      exact congrArg Subtype.val (e'.injective (Fin.ext hyz))
  have hB2 : ∀ c, G.ownB f c ≤ 2 := by
    rintro (z | i | i)
    · refine (Finset.card_le_card fun y hy => ?_).trans (h2 z.1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact fB_inl y z hy
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ => fB_mid y i)).le.trans ?_
      omega
    · exact (cardB i (Finset.Ico (2 * i.val) (2 * i.val + 2)) fun k _ hk => by
        rw [Finset.mem_Ico]; omega).trans (by simp)
  refine type_one_of_classes hP hn hN hG (by omega) hD.le hKc f (fun x y hxy he => ?_) (fun c => ?_)
    hB2 ((Finset.univ.filter fun i : Fin ((L + 1) / 2) => i.val < L / 2).image fun i =>
      .inr (.inr i)) (fun x hx => ?_) ?_ fun c => ?_
  · change fA x = fB y at he
    by_cases h : load φ x = 0
    · rw [fA2 x h] at he
      exact fB_mid y _ he.symm
    · rw [fA1 x h] at he
      exact h1 y x (fB_inl y _ he.symm) hxy
  · rcases c with z | i | i
    · refine (Finset.card_le_one.2 fun x hx y hy => ?_).trans (by omega)
      exact (fA_inl x z (Finset.mem_filter.1 hx).2).symm.trans (fA_inl y z (Finset.mem_filter.1 hy).2)
    · have k1 : ∀ x ∈ Finset.univ.filter fun x => f (Sum.inl x) = .inr (.inl i),
          ∃ h : load φ x = 0, g (e ⟨x, h⟩) = i.val := fun x hx =>
        fA_mid x i (Finset.mem_filter.1 hx).2
      have k2 : G.ownA f (.inr (.inl i)) ≤
          ({2 * i.val, 2 * i.val + 1, i.val + m} : Finset ℕ).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if h : load φ x = 0 then (e ⟨x, h⟩).val else 0) (fun x hx => ?_)
          fun x hx z hz hxz => ?_
        · obtain ⟨h, h'⟩ := k1 x hx
          simp only [h, dite_true, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          simp only [g] at h'
          split_ifs at h' <;> omega
        · obtain ⟨h, -⟩ := k1 x hx
          obtain ⟨h', -⟩ := k1 z hz
          simp only [h, h', dite_true] at hxz
          exact congrArg Subtype.val (e.injective (Fin.ext hxz))
      exact k2.trans (Finset.card_le_three.trans (by omega))
    · exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => fA_inr x i)).le.trans
        (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    exact fA_inr x i hi.symm
  · refine Finset.card_image_le.trans (le_trans ?_ hLd)
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · have k0 := hB2 c
    rcases c with z | i | i
    · have : 1 ≤ G.ownA f (.inl z) :=
        Finset.card_pos.2 ⟨z.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fA1 z.1 z.2⟩⟩
      omega
    · have : G.ownB f (.inr (.inl i)) = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ => fB_mid y i)
      omega
    · by_cases hi : i.val < L / 2
      · rw [ite_eq_left (Finset.mem_image_of_mem _ (by simpa using hi))]
        omega
      · have : G.ownB f (.inr (.inr i)) ≤ 1 := cardB i {2 * i.val} fun k hk hk' => by
          rw [Finset.mem_singleton]; omega
        omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
