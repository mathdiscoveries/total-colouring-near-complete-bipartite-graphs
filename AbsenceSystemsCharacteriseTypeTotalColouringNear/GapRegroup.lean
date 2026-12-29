/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GapAssign

/-! # The regrouping of edges in the proof of (4a)

If a largest matching misses fewer than `h - 1` vertices on either side, single edges are dissolved:
the two ends of an edge `E` join the classes of two other edges `F` and `L`. For `F = L` the result
is a complete bipartite graph with two vertices on either side. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

variable {X Y K : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq K]

/-- A partition into classes with one or two vertices on either side, with labels in `M`. A class
outside `U` is a single edge. A vertex that carries the whole of `∑ δ` lies in no class outside `U`,
and not on the smaller side of a class. -/
structure Grouping (J : X → Y → Prop) (δX : X → ℕ) (δY : Y → ℕ) (M U : Finset K) (f : X → K)
    (g : Y → K) : Prop where
  adj : ∀ x y, f x = g y → J x y
  memX : ∀ x, f x ∈ M
  memY : ∀ y, g y ∈ M
  posX : ∀ c ∈ M, 0 < (Finset.univ.filter fun x => f x = c).card
  posY : ∀ c ∈ M, 0 < (Finset.univ.filter fun y => g y = c).card
  leX : ∀ c, (Finset.univ.filter fun x => f x = c).card ≤ 2
  leY : ∀ c, (Finset.univ.filter fun y => g y = c).card ≤ 2
  freeY : ∀ c, (Finset.univ.filter fun x => f x = c).card = 2 →
    (Finset.univ.filter fun y => g y = c).card = 1 → ∀ y, g y = c → δY y < ∑ y, δY y
  freeX : ∀ c, (Finset.univ.filter fun y => g y = c).card = 2 →
    (Finset.univ.filter fun x => f x = c).card = 1 → ∀ x, f x = c → δX x < ∑ x, δX x
  plain : ∀ c ∈ M, c ∉ U → (Finset.univ.filter fun x => f x = c).card = 1 ∧
    (Finset.univ.filter fun y => g y = c).card = 1 ∧ (∀ y, g y = c → δY y < ∑ y, δY y) ∧
      ∀ x, f x = c → δX x < ∑ x, δX x

omit [DecidableEq X] in
theorem card_filter_ite {f : X → K} {E F c : K} (hEF : F ≠ E) (hc : c ≠ E) :
    (Finset.univ.filter fun x => (if f x = E then F else f x) = c).card =
      (Finset.univ.filter fun x => f x = c).card +
        if c = F then (Finset.univ.filter fun x => f x = E).card else 0 := by
  classical
  split_ifs with h
  · subst h
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      by_cases hx : f x = E
      · simp [hx]
      · simp [hx]
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact hc (h1.symm.trans h2)
  · rw [add_zero]
    congr 1
    ext x
    by_cases hx : f x = E
    · simp [hx, Ne.symm h, Ne.symm hc]
    · simp [hx]

omit [DecidableEq X] in
/-- Most vertices of single edges have a neighbour in another single edge. -/
theorem few_bad (J : X → Y → Prop) [∀ x y, Decidable (J x y)] {h n : ℕ} (h2 : 2 ≤ h) (δY : Y → ℕ)
    (U : Finset K) (f : X → K) (g : Y → K)
    (hX : ∀ x, h ≤ (Finset.univ.filter fun y => J x y).card)
    (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δY y)
    (hΔ : ∀ y, 100000 * (h + δY y) ≤ n) (hU : U.card ≤ 2 * h)
    (hg : ∀ c, (Finset.univ.filter fun y => g y = c).card ≤ 2) (B : Finset X)
    (hB : ∀ x ∈ B, (Finset.univ.filter fun y => g y = f x).card = 1 ∧
      ∀ y, J x y → g y = f x ∨ g y ∈ U) : 100000 * B.card ≤ 8 * n := by
  let W : Finset Y := Finset.univ.filter fun y => g y ∈ U
  have hW : W.card ≤ 2 * U.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (s := W) (t := U) (f := g)
      (fun y hy => (Finset.mem_filter.1 hy).2) 2 fun c _ => ?_
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hg c)
  have h1 := edge_bound J B W h (h - 1) δY hY fun x hx => by
    obtain ⟨e1, e2⟩ := hB x hx
    have e3 : (Finset.univ.filter fun y => J x y) ⊆
        (Finset.univ.filter fun y => g y = f x) ∪ W.filter fun y => J x y := by
      intro y hy
      have hy := (Finset.mem_filter.1 hy).2
      rcases e2 y hy with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hy⟩)
    have e4 := (Finset.card_le_card e3).trans (Finset.card_union_le _ _)
    have := hX x
    omega
  have h3 : 100000 * (W.card * h + ∑ y ∈ W, δY y) ≤ W.card * n := by
    rw [← smul_eq_mul W.card h, ← Finset.sum_const, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← smul_eq_mul W.card n, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y _ => hΔ y
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  have h4 : W.card * n ≤ (k + 1) * (8 * n) := by
    have : W.card ≤ (k + 1) * 8 := by omega
    calc W.card * n ≤ (k + 1) * 8 * n := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h5 : (k + 1) * (100000 * B.card) ≤ (k + 1) * (8 * n) := by
    refine le_trans ?_ (h3.trans h4)
    calc (k + 1) * (100000 * B.card) = 100000 * (B.card * (k + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  exact Nat.le_of_mul_le_mul_left h5 (Nat.succ_pos k)

/-- One edge class is dissolved. -/
theorem Grouping.step {J : X → Y → Prop} [∀ x y, Decidable (J x y)] {δX : X → ℕ} {δY : Y → ℕ}
    {M U : Finset K} {f : X → K} {g : Y → K} (H : Grouping J δX δY M U f g) {h n : ℕ} (h2 : 2 ≤ h)
    (hX : ∀ x, (Finset.univ.filter fun y => J x y).card = h + δX x)
    (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δY y)
    (hΔX : ∀ x, 100000 * (h + δX x) ≤ n) (hΔY : ∀ y, 100000 * (h + δY y) ≤ n)
    (hn : 0 < n) (hU : U.card ≤ 2 * h) (hM : n ≤ M.card + h) (hh : 100000 * h ≤ n) :
    ∃ (M' U' : Finset K) (f' : X → K) (g' : Y → K), Grouping J δX δY M' U' f' g' ∧
      M'.card + 1 = M.card ∧ U'.card ≤ U.card + 2 := by
  let BX : Finset X := Finset.univ.filter fun x => f x ∉ U ∧ ∀ y, J x y → g y = f x ∨ g y ∈ U
  let BY : Finset Y := Finset.univ.filter fun y => g y ∉ U ∧ ∀ x, J x y → f x = g y ∨ f x ∈ U
  have b1 : 100000 * BX.card ≤ 8 * n := few_bad J h2 δY U f g
    (fun x => (Nat.le_add_right _ _).trans (hX x).ge) hY hΔY hU H.leY BX fun x hx => by
      obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hx
      exact ⟨(H.plain _ (H.memX x) k1).2.1, k2⟩
  have b2 : 100000 * BY.card ≤ 8 * n := few_bad (fun y x => J x y) h2 δX U g f
    (fun x => (Nat.le_add_right _ _).trans (hY x).ge) hX hΔX hU H.leX BY fun x hx => by
      obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hx
      exact ⟨(H.plain _ (H.memY x) k1).1, k2⟩
  obtain ⟨E, hE⟩ : (M \ (U ∪ (BX.image f ∪ BY.image g))).Nonempty := by
    rw [← Finset.card_pos]
    have k1 := Finset.le_card_sdiff (U ∪ (BX.image f ∪ BY.image g)) M
    have k2 := Finset.card_union_le U (BX.image f ∪ BY.image g)
    have k3 := Finset.card_union_le (BX.image f) (BY.image g)
    have k4 := Finset.card_image_le (s := BX) (f := f)
    have k5 := Finset.card_image_le (s := BY) (f := g)
    omega
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hE
  obtain ⟨hEM, hEU, hEX, hEY⟩ := hE
  obtain ⟨sE, tE, δE, γE⟩ := H.plain E hEM hEU
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (sE ▸ Nat.one_pos)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (tE ▸ Nat.one_pos)
  have ex := (Finset.mem_filter.1 hx₀).2
  have ey := (Finset.mem_filter.1 hy₀).2
  have single : ∀ {c}, c ∈ M → c ∉ U → (∀ x x', f x = c → f x' = c → x = x') ∧
      ∀ y y', g y = c → g y' = c → y = y' := fun hc hcU => by
    obtain ⟨k1, k2, -, -⟩ := H.plain _ hc hcU
    exact ⟨fun x x' h h' => Finset.card_le_one.1 k1.le x
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩),
      fun x x' h h' => Finset.card_le_one.1 k2.le x
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩
  obtain ⟨y₁, hJ1, hF1, hF2⟩ : ∃ y, J x₀ y ∧ g y ≠ E ∧ g y ∉ U := by
    by_contra hn
    push Not at hn
    refine hEX (Finset.mem_image.2 ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ex ▸ hEU, ?_⟩, ex⟩)
    intro y hy
    by_cases e : g y = E
    · exact Or.inl (e.trans ex.symm)
    · exact Or.inr (hn y hy e)
  obtain ⟨x₁, hJ2, hL1, hL2⟩ : ∃ x, J x y₀ ∧ f x ≠ E ∧ f x ∉ U := by
    by_contra hn
    push Not at hn
    refine hEY (Finset.mem_image.2 ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ey ▸ hEU, ?_⟩, ey⟩)
    intro y hy
    by_cases e : f y = E
    · exact Or.inl (e.trans ey.symm)
    · exact Or.inr (hn y hy e)
  generalize hF : g y₁ = F at *
  generalize hL : f x₁ = L at *
  have hFM : F ∈ M := hF ▸ H.memY y₁
  have hLM : L ∈ M := hL ▸ H.memX x₁
  obtain ⟨sF, tF, δF, γF⟩ := H.plain F hFM hF2
  obtain ⟨sL, tL, δL, γL⟩ := H.plain L hLM hL2
  let f' : X → K := fun x => if f x = E then F else f x
  let g' : Y → K := fun y => if g y = E then L else g y
  have cX : ∀ c, c ≠ E → (Finset.univ.filter fun x => f' x = c).card =
      (Finset.univ.filter fun x => f x = c).card + if c = F then 1 else 0 := fun c hc => by
    rw [← sE]
    exact card_filter_ite hF1 hc
  have cY : ∀ c, c ≠ E → (Finset.univ.filter fun x => g' x = c).card =
      (Finset.univ.filter fun x => g x = c).card + if c = L then 1 else 0 := fun c hc => by
    rw [← tE]
    exact card_filter_ite hL1 hc
  have cXE : (Finset.univ.filter fun x => f' x = E).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    by_cases hx : f x = E
    · simp only [f', hx, ite_true] at h; exact hF1 h
    · simp only [f', hx, ite_false] at h
  have cYE : (Finset.univ.filter fun x => g' x = E).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    by_cases hx : g x = E
    · simp only [g', hx, ite_true] at h; exact hL1 h
    · simp only [g', hx, ite_false] at h
  have fX : ∀ x c, c ≠ F → f' x = c → f x = c := fun x c hc h => by
    by_cases hx : f x = E
    · simp only [f', hx, ite_true] at h; exact absurd h.symm hc
    · simpa only [f', hx, ite_false] using h
  have fY : ∀ x c, c ≠ L → g' x = c → g x = c := fun x c hc h => by
    by_cases hx : g x = E
    · simp only [g', hx, ite_true] at h; exact absurd h.symm hc
    · simpa only [g', hx, ite_false] using h
  refine ⟨M.erase E, insert F (insert L U), f', g', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    Finset.card_erase_add_one hEM, ?_⟩
  · intro x y he
    by_cases hx : f x = E <;> by_cases hy : g y = E
    · exact H.adj x y (hx.trans hy.symm)
    · simp only [f', g', hx, hy, ite_true, ite_false] at he
      rw [(single hEM hEU).1 x x₀ hx ex, (single hFM hF2).2 y y₁ he.symm hF]
      exact hJ1
    · simp only [f', g', hx, hy, ite_true, ite_false] at he
      rw [(single hEM hEU).2 y y₀ hy ey, (single hLM hL2).1 x x₁ he hL]
      exact hJ2
    · simp only [f', g', hx, hy, ite_false] at he
      exact H.adj x y he
  · intro x
    by_cases hx : f x = E
    · simp only [f', hx, ite_true]; exact Finset.mem_erase.2 ⟨hF1, hFM⟩
    · simp only [f', hx, ite_false]; exact Finset.mem_erase.2 ⟨hx, H.memX x⟩
  · intro x
    by_cases hx : g x = E
    · simp only [g', hx, ite_true]; exact Finset.mem_erase.2 ⟨hL1, hLM⟩
    · simp only [g', hx, ite_false]; exact Finset.mem_erase.2 ⟨hx, H.memY x⟩
  · intro c hc
    obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hc
    rw [cX c h1]
    exact Nat.add_pos_left (H.posX c h3) _
  · intro c hc
    obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hc
    rw [cY c h1]
    exact Nat.add_pos_left (H.posY c h3) _
  · intro c
    by_cases hc : c = E
    · rw [hc, cXE]; exact Nat.zero_le _
    · rw [cX c hc]
      have := H.leX c
      split_ifs with e
      · rw [e, sF]
      · exact this
  · intro c
    by_cases hc : c = E
    · rw [hc, cYE]; exact Nat.zero_le _
    · rw [cY c hc]
      have := H.leY c
      split_ifs with e
      · rw [e, tL]
      · exact this
  · intro c h1 h3 y hy
    by_cases hc : c = E
    · rw [hc, cXE] at h1; cases h1
    rw [cX c hc] at h1
    rw [cY c hc] at h3
    by_cases e : c = L
    · rw [e, tL, ite_eq_left rfl] at h3; cases h3
    · rw [ite_eq_right e] at h3
      by_cases e' : c = F
      · exact δF y ((fY y c e hy).trans e')
      · rw [ite_eq_right e'] at h1
        exact H.freeY c h1 h3 y (fY y c e hy)
  · intro c h1 h3 y hy
    by_cases hc : c = E
    · rw [hc, cYE] at h1; cases h1
    rw [cY c hc] at h1
    rw [cX c hc] at h3
    by_cases e : c = F
    · rw [e, sF, ite_eq_left rfl] at h3; cases h3
    · rw [ite_eq_right e] at h3
      by_cases e' : c = L
      · exact γL y ((fX y c e hy).trans e')
      · rw [ite_eq_right e'] at h1
        exact H.freeX c h1 h3 y (fX y c e hy)
  · intro c hc hcU
    obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hc
    simp only [Finset.mem_insert, not_or] at hcU
    obtain ⟨u1, u2, u3⟩ := hcU
    obtain ⟨k1, k2, k3, k4⟩ := H.plain c h3 u3
    rw [cX c h1, cY c h1, ite_eq_right u1, ite_eq_right u2]
    exact ⟨k1, k2, fun y hy => k3 y (fY y c u2 hy), fun x hx => k4 x (fX x c u1 hx)⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))

/-- Repeated regrouping: `l` steps of `Grouping.step`, each of which lowers the number of the classes by
one and adds at most two labels to `U`. -/
theorem Grouping.iterate {J : X → Y → Prop} [∀ x y, Decidable (J x y)] {δX : X → ℕ}
    {δY : Y → ℕ} {h n : ℕ} (h2 : 2 ≤ h)
    (hX : ∀ x, (Finset.univ.filter fun y => J x y).card = h + δX x)
    (hY : ∀ y, (Finset.univ.filter fun x => J x y).card = h + δY y)
    (hΔX : ∀ x, 100000 * (h + δX x) ≤ n) (hΔY : ∀ y, 100000 * (h + δY y) ≤ n)
    (hn : 0 < n) (hh : 100000 * h ≤ n) (l : ℕ) {M U : Finset K} {f : X → K} {g : Y → K} {r : ℕ}
    (H : Grouping J δX δY M U f g) (hU : U.card ≤ 2 * r) (hr : r + l ≤ h)
    (hM : n + l ≤ M.card + h) :
    ∃ (M' U' : Finset K) (f' : X → K) (g' : Y → K), Grouping J δX δY M' U' f' g' ∧
      M'.card + l = M.card := by
  induction l generalizing M U f g r with
  | zero => exact ⟨M, U, f, g, H, rfl⟩
  | succ l ih =>
    obtain ⟨M₁, U₁, f₁, g₁, H₁, e1, e2⟩ := H.step h2 hX hY hΔX hΔY hn (by omega) (by omega) hh
    obtain ⟨M', U', f', g', H', e3⟩ := ih H₁ (r := r + 1) (by omega) (by omega) (by omega)
    exact ⟨M', U', f', g', H', by omega⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
