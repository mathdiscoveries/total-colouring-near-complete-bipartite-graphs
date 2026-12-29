/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Examples

/-! # The examples of (5b)

The bipartite complement consists of two stars with centres in `B`, with `r + 4` and `r - 2` leaves,
two stars with centres in `A`, with `r + 1` leaves each, and isolated edges. The shortfall is
`d = 2 * r`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph

/-- The number of the star that contains the vertex `x` of `A`. -/
def starA (r x : ℕ) : ℕ :=
  if x < r + 4 then 0 else if x < 2 * r + 2 then 1 else x - 2 * r

/-- The number of the star that contains the vertex `y` of `B`. -/
def starB (r y : ℕ) : ℕ :=
  if y < 2 then y else if y < r + 3 then 2 else if y < 2 * r + 4 then 3 else y - 2 * r

theorem starA_inj {r x x' : ℕ} (h : starA r x = starA r x') (h2 : 2 ≤ starA r x) : x = x' := by
  unfold starA at h h2
  split_ifs at h h2 <;> omega

theorem starB_eq {r y : ℕ} (h : starB r y ≤ 1) : starB r y = y := by
  unfold starB at h ⊢
  split_ifs at h ⊢ <;> omega

theorem starB_inj {r y y' : ℕ} (h : starB r y = starB r y') (h2 : starB r y ≠ 2)
    (h3 : starB r y ≠ 3) : y = y' := by
  unfold starB at h h2 h3
  split_ifs at h h2 h3 <;> omega

/-- Two vertices of `A` and two vertices of `B` in one star: one of the two pairs is not a pair. -/
theorem star_eq {r x x' y y' : ℕ} (h1 : starA r x = starB r y) (h2 : starA r x' = starB r y)
    (h3 : starA r x = starB r y') : x = x' ∨ y = y' := by
  by_cases h : 2 ≤ starA r x
  · exact Or.inl (starA_inj (h1.trans h2.symm) h)
  · exact Or.inr (starB_inj (h1.symm.trans h3) (by omega) (by omega))

theorem card_interval {n a b : ℕ} (hb : b ≤ n) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ x : Fin n, p x ↔ a ≤ x.val ∧ x.val < b) : (Finset.univ.filter p).card = b - a := by
  rw [← Nat.card_Ico a b, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hp x).1 hx
  · intro hi
    exact ⟨⟨i, by omega⟩, (hp _).2 hi, rfl⟩

/-- The vertices of `B` in the star of `x` form an interval. -/
theorem starB_iff {n r : ℕ} (hr : 3 ≤ r) (x y : Fin n) : starA r x = starB r y ↔
    (if x.val < r + 4 then 0 else if x.val < 2 * r + 2 then 1 else if x.val = 2 * r + 2 then 2 else
      if x.val = 2 * r + 3 then r + 3 else x.val) ≤ y.val ∧
    y.val < if x.val < r + 4 then 1 else if x.val < 2 * r + 2 then 2 else if x.val = 2 * r + 2 then
      r + 3 else if x.val = 2 * r + 3 then 2 * r + 4 else x.val + 1 := by
  generalize hA : starA r x = p
  generalize hB : starB r y = q
  unfold starA at hA
  unfold starB at hB
  split_ifs at hA hB <;> split_ifs <;> omega

/-- The vertices of `A` in the star of `y` form an interval. -/
theorem starA_iff {n r : ℕ} (hr : 3 ≤ r) (x y : Fin n) : starA r x = starB r y ↔
    (if y.val = 0 then 0 else if y.val = 1 then r + 4 else if y.val < r + 3 then 2 * r + 2 else
      if y.val < 2 * r + 4 then 2 * r + 3 else y.val) ≤ x.val ∧
    x.val < if y.val = 0 then r + 4 else if y.val = 1 then 2 * r + 2 else if y.val < r + 3 then
      2 * r + 3 else if y.val < 2 * r + 4 then 2 * r + 4 else y.val + 1 := by
  generalize hA : starA r x = p
  generalize hB : starB r y = q
  unfold starA at hA
  unfold starB at hB
  split_ifs at hA hB <;> split_ifs <;> omega

/-- The number of vertices of `B` in the star of `x`. -/
theorem card_starB {n r : ℕ} (hr : 3 ≤ r) (hn : 2 * r + 4 ≤ n) (x : Fin n) :
    (Finset.univ.filter fun y : Fin n => starA r x = starB r y).card =
      if x.val = 2 * r + 2 ∨ x.val = 2 * r + 3 then r + 1 else 1 := by
  have hx := x.2
  rw [card_interval ?_ _ fun y => starB_iff hr x y]
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- The number of vertices of `A` in the star of `y`. -/
theorem card_starA {n r : ℕ} (hr : 3 ≤ r) (hn : 2 * r + 4 ≤ n) (y : Fin n) :
    (Finset.univ.filter fun x : Fin n => starA r x = starB r y).card =
      if y.val = 0 then r + 4 else if y.val = 1 then r - 2 else 1 := by
  have hy := y.2
  rw [card_interval ?_ _ fun x => starA_iff hr x y]
  · split_ifs <;> omega
  · split_ifs <;> omega

end BipGraph

open BipGraph in
/-- The examples of (5b): for every even `d ≥ 6` and all large `n` there is a near-complete graph
with equal sides of size `n`, `D = n - 1` and shortfall `d`, in which one vertex has deficiency
`d / 2 + 3`, all others have deficiency at most `d / 2`, and `χ''(G) = D + 2`. -/
theorem half_deficiency_type_two_examples (d : ℕ) (hd : Even d) (h6 : 6 ≤ d) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∃ v, G.deficiency v = d / 2 + 3 ∧ ∀ w, w ≠ v → G.deficiency w ≤ d / 2) ∧
      G.chi = G.maxDeg + 2 := by
  classical
  obtain ⟨r, hr⟩ := hd
  have hr3 : 3 ≤ r := by omega
  refine ⟨100000 * (r + 4), fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn4 : 2 * r + 4 ≤ n := by omega
  let G := ofMissing n hn0 fun x y => starA r x = starB r y
  have dA : ∀ x : Fin n, G.compl.deg (Sum.inl x) =
      if x.val = 2 * r + 2 ∨ x.val = 2 * r + 3 then r + 1 else 1 := fun x => by
    rw [← card_starB hr3 hn4 x]
    exact (ofMissing_compl_deg_inl x).trans (by congr)
  have dB : ∀ y : Fin n, G.compl.deg (Sum.inr y) =
      if y.val = 0 then r + 4 else if y.val = 1 then r - 2 else 1 := fun y => by
    rw [← card_starA hr3 hn4 y]
    exact (ofMissing_compl_deg_inr y).trans (by congr)
  have hD : G.maxDeg + 1 = n := by
    refine ofMissing_maxDeg ?_ ⟨0, hn0⟩ ?_
    · rintro (x | y)
      · refine le_trans ?_ (dA x).ge
        split_ifs <;> omega
      · refine le_trans ?_ (dB y).ge
        split_ifs <;> omega
    · rw [dA, ite_eq_right (by simp only; omega)]
  have δA : ∀ x : Fin n, G.deficiency (Sum.inl x) =
      if x.val = 2 * r + 2 ∨ x.val = 2 * r + 3 then r else 0 := fun x => by
    refine Nat.add_right_cancel ((ofMissing_deficiency hD (Sum.inl x)).trans ((dA x).trans ?_))
    split_ifs <;> rfl
  have δB : ∀ y : Fin n, G.deficiency (Sum.inr y) =
      if y.val = 0 then r + 3 else if y.val = 1 then r - 3 else 0 := fun y => by
    refine Nat.add_right_cancel ((ofMissing_deficiency hD (Sum.inr y)).trans ((dB y).trans ?_))
    split_ifs <;> omega
  let b1 : Fin n := ⟨0, by omega⟩
  let b2 : Fin n := ⟨1, by omega⟩
  let a1 : Fin n := ⟨2 * r + 2, by omega⟩
  let a2 : Fin n := ⟨2 * r + 3, by omega⟩
  have hs : G.shortfall = d := by
    rw [(G.shortfall_eq rfl).2]
    refine (Finset.sum_congr rfl fun y _ => δB y).trans ?_
    refine (Finset.sum_subset (Finset.subset_univ {b1, b2}) fun y _ hy => ?_).symm.trans ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, b1, b2, Fin.ext_iff] at hy
      rw [ite_eq_right hy.1, ite_eq_right hy.2]
    · refine (Finset.sum_pair fun e => absurd (congrArg Fin.val e) (by simp [b1, b2])).trans ?_
      simp only [b1, b2, ite_true, one_ne_zero, ite_false]
      omega
  refine ⟨G, G.nearComplete_of_compl_deg ?_ ?_, rfl, rfl, hD, hs, ⟨Sum.inr b1, ?_, ?_⟩, ?_⟩
  · intro x
    have h := dA x
    refine (Nat.mul_le_mul_left _ h.le).trans ?_
    change _ ≤ n
    split_ifs <;> omega
  · intro y
    have h := dB y
    refine (Nat.mul_le_mul_left _ h.le).trans ?_
    change _ ≤ n
    split_ifs <;> omega
  · rw [δB, ite_eq_left rfl]
    omega
  · rintro (x | y) hw
    · refine (δA x).le.trans ?_
      split_ifs <;> omega
    · refine (δB y).le.trans ?_
      have : y.val ≠ 0 := fun e => hw (congrArg Sum.inr (Fin.ext e))
      rw [ite_eq_right this]
      split_ifs <;> omega
  refine G.chi_eq_or.resolve_left fun hc => ?_
  obtain ⟨f, S, hf, hfS, hS, hA, hB⟩ := ((G.hasAbsenceSystem_of_chi hc).hasClassSystem rfl).normal
  -- a class with vertices on both sides lies in one star
  have hJ : ∀ (x y : Fin n), f (Sum.inl x) = f (Sum.inr y) → starA r x = starB r y :=
    fun x y h => by
      by_contra hne
      exact hf x y hne h
  have hmin : ∀ c, min (G.ownA f c) (G.ownB f c) ≤ 1 := by
    intro c
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le hlt (min_le_left _ _))
    obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le hlt (min_le_right _ _))
    have hx := (Finset.mem_filter.1 hx).2
    have hx' := (Finset.mem_filter.1 hx').2
    have hy := (Finset.mem_filter.1 hy).2
    have hy' := (Finset.mem_filter.1 hy').2
    rcases star_eq (hJ x y (hx.trans hy.symm)) (hJ x' y (hx'.trans hy.symm))
      (hJ x y' (hx.trans hy'.symm)) with e | e
    · exact hxx (Fin.ext e)
    · exact hyy (Fin.ext e)
  have hsum : ∑ c, min (G.ownA f c) (G.ownB f c) ≤ n - 2 * r := by
    let W := Finset.univ.filter fun c => 0 < min (G.ownA f c) (G.ownB f c)
    have e1 : ∑ c, min (G.ownA f c) (G.ownB f c) = W.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := hmin c
      split_ifs <;> omega
    rw [e1, ← Finset.card_range (n - 2 * r)]
    have hW : ∀ c ∈ W, ∃ (x y : Fin n), f (Sum.inl x) = c ∧ f (Sum.inr y) = c := by
      intro c hc
      have h0 := (Finset.mem_filter.1 hc).2
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (lt_of_lt_of_le h0 (min_le_left _ _))
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le h0 (min_le_right _ _))
      exact ⟨x, y, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    choose! X Y hX hY using hW
    refine Finset.card_le_card_of_injOn (fun c => starA r (X c)) (fun c hc => ?_) ?_
    · have := (X c).2
      simp only [Finset.coe_range, Set.mem_Iio, starA]
      split_ifs <;> omega
    · intro c hc c' hc' e
      have k1 := hJ _ _ ((hX c hc).trans (hY c hc).symm)
      have k2 := hJ _ _ ((hX c' hc').trans (hY c' hc').symm)
      have e : starA r (X c) = starA r (X c') := e
      rcases star_eq k1 (e.symm.trans k1) (e.trans k2) with h | h
      · rw [← hX c hc, ← hX c' hc', Fin.ext h]
      · rw [← hY c hc, ← hY c' hc', Fin.ext h]
  have e2 : ∑ c, min (G.ownA f c) (G.ownB f c) + ∑ c, (G.ownA f c - G.ownB f c) = n :=
    sum_min_add_excess f
  have e3 := card_classes f
  have e4 := card_classes_le f
  rw [Fintype.card_fin] at e4
  have e5 : ∑ c, (G.ownA f c - G.ownB f c) ≤ d := by
    rw [← Finset.sum_congr rfl fun c _ => hB c, ← hs]
    exact sum_holdB_le rfl hS
  have e6 : ∑ y, (S (Sum.inr y)).card = ∑ y, G.deficiency (Sum.inr y) := by
    refine le_antisymm (Finset.sum_le_sum fun _ _ => hS _) ?_
    rw [← (G.shortfall_eq rfl).2, ← sum_holdB, Finset.sum_congr rfl fun c _ => hB c]
    omega
  have e7 : ∑ x, (S (Sum.inl x)).card = ∑ x, G.deficiency (Sum.inl x) := by
    refine le_antisymm (Finset.sum_le_sum fun _ _ => hS _) ?_
    rw [← (G.shortfall_eq rfl).1, ← sum_holdA, Finset.sum_congr rfl fun c _ => hA c,
      ← sum_excess rfl]
    omega
  have hS1 : (S (Sum.inr b1)).card = r + 3 :=
    ((Finset.sum_eq_sum_iff_of_le fun _ _ => hS _).1 e6 b1 (Finset.mem_univ _)).trans
      ((δB b1).trans (ite_eq_left rfl))
  have hS2 : (S (Sum.inl a1)).card = r :=
    ((Finset.sum_eq_sum_iff_of_le fun _ _ => hS _).1 e7 a1 (Finset.mem_univ _)).trans
      ((δA a1).trans (ite_eq_left (Or.inl rfl)))
  -- `b1` serves pure classes and at most one other class
  have q1 : S (Sum.inr b1) ⊆ insert (f (Sum.inr b2))
      (Finset.univ.filter fun c => 0 < G.ownA f c ∧ G.ownB f c = 0) := by
    intro c hc
    have h1 : 0 < G.holdB S c :=
      Finset.card_pos.2 ⟨b1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
    rw [hB] at h1
    by_cases h0 : G.ownB f c = 0
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, h0⟩)
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.1 (show 1 < G.ownA f c by omega)
      have hy := (Finset.mem_filter.1 hy).2
      have k1 := hJ x y ((Finset.mem_filter.1 hx).2.trans hy.symm)
      have k2 := hJ x' y ((Finset.mem_filter.1 hx').2.trans hy.symm)
      have k3 : ¬ 2 ≤ starA r x := fun h => hxx (Fin.ext (starA_inj (k1.trans k2.symm) h))
      have k4 := starB_eq (r := r) (y := y.val) (by omega)
      refine Finset.mem_insert.2 (Or.inl ?_)
      rcases Nat.eq_zero_or_pos y.val with h | h
      · exact absurd hc (hy ▸ (show y = b1 from Fin.ext h) ▸ hfS _)
      · rw [← hy, show y = b2 from Fin.ext (show y.val = 1 by omega)]
  -- `a1` serves pure classes and at most one other class
  have q2 : S (Sum.inl a1) ⊆ insert (f (Sum.inl a2))
      (Finset.univ.filter fun c => G.ownA f c = 0 ∧ 0 < G.ownB f c) := by
    intro c hc
    have h1 : 0 < G.holdA S c :=
      Finset.card_pos.2 ⟨a1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
    rw [hA] at h1
    by_cases h0 : G.ownA f c = 0
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, by omega⟩)
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.1 (show 1 < G.ownB f c by omega)
      have hx := (Finset.mem_filter.1 hx).2
      have k1 := hJ x y (hx.trans (Finset.mem_filter.1 hy).2.symm)
      have k2 := hJ x y' (hx.trans (Finset.mem_filter.1 hy').2.symm)
      have k3 : starB r y = 2 ∨ starB r y = 3 := by
        by_contra hn
        rw [not_or] at hn
        exact hyy (Fin.ext (starB_inj (k1.symm.trans k2) hn.1 hn.2))
      have k4 : x.val = 2 * r + 2 ∨ x.val = 2 * r + 3 := by
        have k5 : 2 ≤ starA r x ∧ starA r x ≤ 3 := by omega
        unfold starA at k5
        split_ifs at k5 <;> omega
      refine Finset.mem_insert.2 (Or.inl ?_)
      rcases k4 with h | h
      · exact absurd hc (hx ▸ (show x = a1 from Fin.ext h) ▸ hfS _)
      · rw [← hx, show x = a2 from Fin.ext h]
  have e8 : ∑ c, (min (G.ownA f c) (G.ownB f c) - 1) = 0 :=
    Finset.sum_eq_zero fun c _ => Nat.sub_eq_zero_of_le (hmin c)
  have q3 := (Finset.card_le_card q1).trans (Finset.card_insert_le _ _)
  have q4 := (Finset.card_le_card q2).trans (Finset.card_insert_le _ _)
  omega

/-- The examples of (5b) with a constant `c` above `1 / 2` in the place of `1 / 2`: the condition of
(5a) does not suffice with any such constant. -/
theorem no_constant_above_half (c : ℝ) (hc : 1 / 2 < c) :
    ∃ d n₁ : ℕ, 0 < d ∧ ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∀ v, (G.deficiency v : ℝ) ≤ c * d) ∧ G.chi = G.maxDeg + 2 := by
  obtain ⟨r, hr⟩ := exists_nat_ge (3 / (2 * c - 1))
  have hc' : 0 < 2 * c - 1 := by linarith
  have h1 : 3 ≤ (r : ℝ) * (2 * c - 1) := (div_le_iff₀ hc').1 hr
  let s := max r 3
  have hs : (r : ℝ) ≤ s := by exact_mod_cast le_max_left r 3
  have h2 : (3 : ℝ) ≤ s * (2 * c - 1) := h1.trans (by nlinarith)
  obtain ⟨n₁, h⟩ := half_deficiency_type_two_examples (2 * s) (even_two_mul s)
    (by have := le_max_right r 3; omega)
  refine ⟨2 * s, n₁, by have := le_max_right r 3; omega, fun n hn => ?_⟩
  obtain ⟨G, k1, k2, k3, k4, k5, ⟨v, k6, k7⟩, k8⟩ := h n hn
  refine ⟨G, k1, k2, k3, k4, k5, fun w => ?_, k8⟩
  have h3 : G.deficiency w ≤ s + 3 := by
    by_cases hw : w = v
    · subst hw; omega
    · have := k7 w hw; omega
  have h4 : (G.deficiency w : ℝ) ≤ s + 3 := by exact_mod_cast h3
  push_cast
  linarith

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
