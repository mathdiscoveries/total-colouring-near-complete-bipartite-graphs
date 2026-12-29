/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalSystem

/-! # Exchanging units before reserving a matching in `UnequalReserve.lean`

Here `|B| = |A| + 1`, `D = |A|`, and `A` has few units. Let `c` be a colour that must be seen by only few
vertices of `A`. Units on `B` are exchanged until all vertices of `A` and of `B` that must see `c` are
adjacent. A perfect matching between them can then be reserved for `c`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {n₀ : ℕ} {G : BipGraph}

section
variable {f : G.V → Fin (G.maxDeg + 1)} {c : Fin (G.maxDeg + 1)}

/-- The numbers in the exchange argument. The colour `c` is absent at all but `g` vertices of `A`,
with `20 g < |B|`, and `A` has fewer than `|A| / 1000` units. -/
structure ExchangeSetup (G : BipGraph) (f : G.V → Fin (G.maxDeg + 1)) (c : Fin (G.maxDeg + 1))
    (P : G.V → Finset (Fin (G.maxDeg + 1))) : Prop where
  near : G.NearComplete
  size : 10 ^ 12 ≤ G.b
  hab : G.b = G.a + 1
  hD : G.maxDeg = G.a
  units : 1000 * ∑ x, G.deficiency (Sum.inl x) < G.a
  card : ∀ v, (P v).card = G.maxDeg + 1 - G.deg v
  proper : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y)
  own : ∀ v, f v ∈ P v
  col : ∀ k, G.absentB P k = G.absentA P k + 1
  small : 20 * (G.a - G.absentA P c) < G.b

theorem absentA_le (P : G.V → Finset (Fin (G.maxDeg + 1))) (k) : G.absentA P k ≤ G.a :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem card_not_mem_A (P : G.V → Finset (Fin (G.maxDeg + 1))) (k) :
    (Finset.univ.filter fun x => k ∉ P (Sum.inl x)).card = G.a - G.absentA P k := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
    (fun x => k ∈ P (Sum.inl x))
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold absentA
  omega

theorem card_not_mem_B (P : G.V → Finset (Fin (G.maxDeg + 1))) (k) :
    (Finset.univ.filter fun y => k ∉ P (Sum.inr y)).card = G.b - G.absentB P k := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.b)))
    (fun y => k ∈ P (Sum.inr y))
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold absentB
  omega

theorem sum_absentA {P : G.V → Finset (Fin (G.maxDeg + 1))}
    (h : ∀ v, (P v).card = G.maxDeg + 1 - G.deg v) :
    ∑ k, G.absentA P k = G.a + ∑ x, G.deficiency (Sum.inl x) := by
  refine (sum_card_eq_sum_count fun x => P (Sum.inl x)).symm.trans ?_
  have h1 : ∀ x : Fin G.a, (P (Sum.inl x)).card = 1 + G.deficiency (Sum.inl x) := fun x => by
    have := G.deg_add_deficiency (Sum.inl x)
    rw [h]
    omega
  simp [h1, Finset.sum_add_distrib]

theorem two_absentA_le {P : G.V → Finset (Fin (G.maxDeg + 1))}
    (h : ∀ v, (P v).card = G.maxDeg + 1 - G.deg v) {k l} (hkl : k ≠ l) :
    G.absentA P k + G.absentA P l ≤ G.a + ∑ x, G.deficiency (Sum.inl x) := by
  rw [← sum_absentA h, ← Finset.sum_pair hkl]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- No vertex of `B` owns the colour `c`, since too many vertices of `A` own it. -/
theorem ExchangeSetup.not_own {P} (h : ExchangeSetup G f c P) (y) : f (Sum.inr y) ≠ c := by
  classical
  intro hy
  have h1 := h.near.inr y
  rw [compl_deg_inr'] at h1
  -- vertices of `A` with `c` as a unit are few
  have h2 : (Finset.univ.filter fun x => c ∈ P (Sum.inl x) ∧ f (Sum.inl x) ≠ c).card ≤
      ∑ x, G.deficiency (Sum.inl x) := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · have h3 := Finset.one_lt_card.2 ⟨_, hx.1, _, h.own (Sum.inl x), hx.2.symm⟩
      rw [h.card] at h3
      have := G.deg_add_deficiency (Sum.inl x)
      omega
    · exact Nat.zero_le _
  have h3 : (Finset.univ.filter fun x => c ∈ P (Sum.inl x)) ⊆
      (Finset.univ.filter fun x => c ∈ P (Sum.inl x) ∧ f (Sum.inl x) ≠ c) ∪
        Finset.univ.filter fun x => ¬ G.adj x y := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hf : f (Sum.inl x) = c
    · exact Or.inr fun hxy => h.proper x y hxy (hf.trans hy.symm)
    · exact Or.inl ⟨hx, hf⟩
  have h4 : G.absentA P c ≤ _ := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  have := h.small
  have := h.units
  have := h.hab
  have := h.size
  omega

/-- One exchange: the vertex `y` of `B` lacks `c` and has a missing neighbour `x`. It exchanges a
unit `i` for the unit `c` of a vertex `z` that is adjacent to all vertices of `A` that lack `c`. -/
theorem ExchangeSetup.exists_partner {P} (h : ExchangeSetup G f c P) {y} (hy : c ∉ P (Sum.inr y))
    {x} (hxy : ¬ G.adj x y) :
    ∃ i z, i ∈ P (Sum.inr y) ∧ i ≠ f (Sum.inr y) ∧ i ≠ c ∧ c ∈ P (Sum.inr z) ∧
      i ∉ P (Sum.inr z) ∧ ∀ x', c ∉ P (Sum.inl x') → G.adj x' z := by
  classical
  have hdy : 0 < G.deficiency (Sum.inr y) := by
    have h1 := G.compl_deg_add_maxDeg_inr y
    have h2 : 0 < G.compl.deg (Sum.inr y) := by
      rw [compl_deg_inr']
      exact Finset.card_pos.2 ⟨x, by simpa using hxy⟩
    have := h.hD
    omega
  obtain ⟨i, hi, hif⟩ : ∃ i ∈ P (Sum.inr y), i ≠ f (Sum.inr y) := by
    refine Finset.exists_mem_ne ?_ _
    have := G.deg_add_deficiency (Sum.inr y)
    rw [h.card]
    omega
  have hic : i ≠ c := fun e => hy (e ▸ hi)
  let U := Finset.univ.filter fun x => c ∉ P (Sum.inl x)
  have hU : U.card = G.a - G.absentA P c := card_not_mem_A P c
  have b1 : (Finset.univ.filter fun z => c ∉ P (Sum.inr z)).card ≤ G.a - G.absentA P c := by
    rw [card_not_mem_B, h.col, h.hab]
    omega
  have b2 : (Finset.univ.filter fun z => i ∈ P (Sum.inr z)).card ≤
      G.a - G.absentA P c + ∑ x, G.deficiency (Sum.inl x) + 1 := by
    have h1 := two_absentA_le h.card hic
    have h2 := h.col i
    have h3 := absentA_le P c
    unfold absentB at h2
    omega
  have b3 : (Finset.univ.filter fun z => ∃ x' ∈ U, ¬ G.adj x' z).card ≤
      G.a - G.absentA P c + ∑ x, G.deficiency (Sum.inl x) := by
    have h1 : (Finset.univ.filter fun z => ∃ x' ∈ U, ¬ G.adj x' z) ⊆
        U.biUnion fun x' => Finset.univ.filter fun z => ¬ G.adj x' z := by
      intro z hz
      simpa using hz
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
    have h2 : ∀ x' : Fin G.a, (Finset.univ.filter fun z => ¬ G.adj x' z).card =
        1 + G.deficiency (Sum.inl x') := by
      intro x'
      have h3 := G.compl_deg_add_maxDeg_inl x'
      have := h.hD
      have := h.hab
      rw [← compl_deg_inl']
      omega
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hU]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
  obtain ⟨z, hz⟩ : ∃ z, z ∉ (Finset.univ.filter fun z => c ∉ P (Sum.inr z)) ∪
      ((Finset.univ.filter fun z => i ∈ P (Sum.inr z)) ∪
        Finset.univ.filter fun z => ∃ x' ∈ U, ¬ G.adj x' z) := by
    by_contra hn
    push Not at hn
    have h1 := Finset.card_le_card (fun z _ => hn z : (Finset.univ : Finset (Fin G.b)) ⊆ _)
    have h2 := h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := h.small
    have := h.units
    have := h.hab
    have := h.size
    omega
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not,
    not_exists, not_and, U] at hz
  exact ⟨i, z, hi, hif, hic, hz.1, hz.2.1, hz.2.2⟩

/-- Exchanges until `G` is complete between the vertices of `A` and of `B` that lack `c`. The sets on
`A` do not change. -/
theorem ExchangeSetup.exists_clear {P} (h : ExchangeSetup G f c P) :
    ∃ P', ExchangeSetup G f c P' ∧ (∀ x, P' (Sum.inl x) = P (Sum.inl x)) ∧
      ∀ x y, c ∉ P' (Sum.inl x) → c ∉ P' (Sum.inr y) → G.adj x y := by
  classical
  induction hr : (Finset.univ.filter fun y => c ∉ P (Sum.inr y) ∧
      ∃ x, c ∉ P (Sum.inl x) ∧ ¬ G.adj x y).card using Nat.strong_induction_on generalizing P with
  | _ r ih =>
  by_cases hn : ∃ y x, c ∉ P (Sum.inr y) ∧ c ∉ P (Sum.inl x) ∧ ¬ G.adj x y
  swap
  · push Not at hn
    exact ⟨P, h, fun _ => rfl, fun x y hx hy => hn y x hy hx⟩
  obtain ⟨y, x, hy, hx, hxy⟩ := hn
  obtain ⟨i, z, hi, hif, hic, hz, hiz, hzadj⟩ := h.exists_partner hy hxy
  have hyz : y ≠ z := fun e => hy (e ▸ hz)
  let P' : G.V → Finset (Fin (G.maxDeg + 1)) := Sum.elim (fun x => P (Sum.inl x)) fun w =>
    if w = y then insert c ((P (Sum.inr y)).erase i)
    else if w = z then insert i ((P (Sum.inr z)).erase c) else P (Sum.inr w)
  have hy' : P' (Sum.inr y) = insert c ((P (Sum.inr y)).erase i) := ite_eq_left rfl
  have hz' : P' (Sum.inr z) = insert i ((P (Sum.inr z)).erase c) :=
    (ite_eq_right hyz.symm).trans (ite_eq_left rfl)
  have hw' : ∀ w, w ≠ y → w ≠ z → P' (Sum.inr w) = P (Sum.inr w) := fun w h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hcol : ∀ k, G.absentB P' k = G.absentB P k := by
    intro k
    let σ : Fin G.b ≃ Fin G.b := if k = c ∨ k = i then Equiv.swap y z else Equiv.refl _
    refine Finset.card_bij (fun w _ => σ w) (fun w hw => ?_) (fun _ _ _ _ e => σ.injective e)
      fun w hw => ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    all_goals
      have hσ : σ = if k = c ∨ k = i then Equiv.swap y z else Equiv.refl _ := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    · by_cases hk : k = c ∨ k = i
      · rw [hσ, ite_eq_left hk]
        by_cases e1 : w = y
        · subst e1
          rw [Equiv.swap_apply_left]
          rw [hy'] at hw
          rcases hk with rfl | rfl
          · exact hz
          · simp [hic] at hw
        by_cases e2 : w = z
        · subst e2
          rw [Equiv.swap_apply_right]
          rw [hz'] at hw
          rcases hk with rfl | rfl
          · simp [hic.symm] at hw
          · exact hi
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, ← hw' w e1 e2]
        exact hw
      · rw [hσ, ite_eq_right hk]
        rw [not_or] at hk
        change k ∈ P (Sum.inr w)
        by_cases e1 : w = y
        · subst e1
          rw [hy'] at hw
          simpa [hk.1, hk.2] using hw
        by_cases e2 : w = z
        · subst e2
          rw [hz'] at hw
          simpa [hk.1, hk.2] using hw
        rw [← hw' w e1 e2]
        exact hw
    · by_cases hk : k = c ∨ k = i
      · rw [hσ, ite_eq_left hk, Equiv.symm_swap]
        by_cases e1 : w = y
        · subst e1
          rw [Equiv.swap_apply_left, hz']
          rcases hk with rfl | rfl
          · exact absurd hw hy
          · simp
        by_cases e2 : w = z
        · subst e2
          rw [Equiv.swap_apply_right, hy']
          rcases hk with rfl | rfl
          · simp
          · exact absurd hw hiz
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, hw' w e1 e2]
        exact hw
      · rw [hσ, ite_eq_right hk]
        rw [not_or] at hk
        change k ∈ P' (Sum.inr w)
        by_cases e1 : w = y
        · subst e1
          rw [hy']
          simpa [hk.1, hk.2] using hw
        by_cases e2 : w = z
        · subst e2
          rw [hz']
          simpa [hk.1, hk.2] using hw
        rw [hw' w e1 e2]
        exact hw
  have hfz : f (Sum.inr z) ≠ c := h.not_own z
  have h' : ExchangeSetup G f c P' := by
    refine ⟨h.near, h.size, h.hab, h.hD, h.units, ?_, h.proper, ?_, fun k => ?_, h.small⟩
    · rintro (v | v)
      · exact h.card _
      · by_cases e1 : v = y
        · subst e1
          rw [hy', Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_add_one hi, h.card]
        by_cases e2 : v = z
        · subst e2
          rw [hz', Finset.card_insert_of_notMem (by simp [hiz]), Finset.card_erase_add_one hz, h.card]
        rw [hw' v e1 e2, h.card]
    · rintro (v | v)
      · exact h.own _
      · by_cases e1 : v = y
        · subst e1
          rw [hy']
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hif.symm, h.own _⟩)
        by_cases e2 : v = z
        · subst e2
          rw [hz']
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hfz, h.own _⟩)
        rw [hw' v e1 e2]
        exact h.own _
    · rw [hcol]
      exact h.col k
  have hlt : (Finset.univ.filter fun w => c ∉ P' (Sum.inr w) ∧
      ∃ x, c ∉ P' (Sum.inl x) ∧ ¬ G.adj x w).card < r := by
    rw [← hr]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2
      ⟨y, by simpa using ⟨hy, x, hx, hxy⟩, by simp [hy']⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have e1 : w ≠ y := by
      rintro rfl
      exact hw.1 (hy' ▸ Finset.mem_insert_self _ _)
    have e2 : w ≠ z := by
      rintro rfl
      obtain ⟨-, x', h1, h2⟩ := hw
      exact h2 (hzadj x' h1)
    rw [← hw' w e1 e2]
    exact hw
  obtain ⟨Q, q1, q2, q3⟩ := ih _ hlt h' rfl
  exact ⟨Q, q1, q2, q3⟩

end

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
