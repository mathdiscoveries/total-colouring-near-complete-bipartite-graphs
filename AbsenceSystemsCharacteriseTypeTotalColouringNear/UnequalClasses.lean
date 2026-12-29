/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Assign
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalSystem

/-! # Class partitions for unequal sides

Assume near-completeness, `10¹² ≤ n₀ ≤ N` and `PaletteBound n₀`. We apply the completion rule
when `|B| ≥ |A| + 2` and `D ≤ |A|`, or when `|B| = |A| + 1`, `D = |A|` and the sum of
deficiencies on `A` is at least `|A|/1000`. The case `|B| = |A| + 1` with `D < |A|` is in
`UnequalGap.lean`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

theorem card_filter_div_le {n k : ℕ} (hk : 0 < k) (s : ℕ) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, p i → i.val / k = s) : (Finset.univ.filter p).card ≤ k := by
  have h : (Finset.univ.filter p).card ≤ (Finset.Ico (s * k) (s * k + k)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i.val) (fun i hi => ?_) Fin.val_injective.injOn
    have h1 := hp i (Finset.mem_filter.1 hi).2
    have h2 := (Nat.div_eq_iff hk).1 h1
    simp only [Finset.coe_Ico, Set.mem_Ico]
    rw [Nat.mul_comm] at *
    omega
  simpa using h

namespace BipGraph
variable {n₀ : ℕ} {G : BipGraph}

/-- The case `|B| ≥ |A| + 2`. -/
theorem type_one_of_gap_two (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.a + 2 ≤ G.b) (hD : G.maxDeg ≤ G.a) :
    G.chi = G.maxDeg + 1 := by
  have hNb : G.N = G.b := max_eq_right (by omega)
  have hb : 10 ^ 12 ≤ G.b := by rw [← hNb]; exact hn.trans hN
  obtain ⟨-, hbD, -⟩ := unequal_bounds hG (by omega) hD
  let p := G.a / 40 + 1
  let g : G.V → ℕ := Sum.elim (fun x => x.val / 40) fun y => p + y.val / 2
  have hg : ∀ v, g v < G.maxDeg + 1 := by
    rintro (x | y)
    · have := x.2
      change x.val / 40 < _
      omega
    · have := y.2
      change G.a / 40 + 1 + y.val / 2 < _
      omega
  have hgx : ∀ x, g (Sum.inl x) < p := fun x => by
    have := x.2
    change x.val / 40 < G.a / 40 + 1
    omega
  have hgy : ∀ y, p ≤ g (Sum.inr y) := fun y => Nat.le_add_right _ _
  refine type_one_of_classes hP hn hN hG (by omega) hD (K := Fin (G.maxDeg + 1)) (by simp)
    (fun v => ⟨g v, hg v⟩) (fun x y _ h => ?_) (fun c => ?_) (fun c => ?_) ∅ (by simp) (by simp)
    fun c => ?_
  · have h1 := hgx x
    have h2 := hgy y
    rw [show g (Sum.inl x) = g (Sum.inr y) from congrArg Fin.val h] at h1
    omega
  · exact (card_filter_div_le (k := 40) (by omega) c.val _ fun x hx => congrArg Fin.val hx).trans
      (by omega)
  · refine card_filter_div_le (k := 2) (by omega) (c.val - p) _ fun y hy => ?_
    have : p + y.val / 2 = c.val := congrArg Fin.val hy
    omega
  · have : G.ownB (fun v => (⟨g v, hg v⟩ : Fin (G.maxDeg + 1))) c ≤ 2 := by
      refine card_filter_div_le (k := 2) (by omega) (c.val - p) _ fun y hy => ?_
      have : p + y.val / 2 = c.val := congrArg Fin.val hy
      omega
    omega

/-- The case `|B| = |A| + 1`, `D = |A|`, with at least `|A| / 1000` units on `A`. -/
theorem type_one_of_many_units (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hd : G.a ≤ 1000 * ∑ x, G.deficiency (Sum.inl x)) : G.chi = G.maxDeg + 1 := by
  have hNb : G.N = G.b := max_eq_right (by omega)
  have hb : 10 ^ 12 ≤ G.b := by rw [← hNb]; exact hn.trans hN
  let p := G.a / 2000 + 1
  let g : G.V → ℕ := Sum.elim (fun x => x.val / 2000)
    fun y => if y.val < 2 * p then p + y.val / 2 else y.val
  have hgx : ∀ x, g (Sum.inl x) < p := fun x => by
    have := x.2
    change x.val / 2000 < G.a / 2000 + 1
    omega
  have hgy : ∀ y, p ≤ g (Sum.inr y) := fun y => by
    change p ≤ if y.val < 2 * p then p + y.val / 2 else y.val
    split_ifs <;> omega
  have hg : ∀ v, g v < G.maxDeg + 1 := by
    rintro (x | y)
    · have := hgx x
      omega
    · have := y.2
      change (if y.val < 2 * p then p + y.val / 2 else y.val) < _
      split_ifs <;> omega
  let f : G.V → Fin (G.maxDeg + 1) := fun v => ⟨g v, hg v⟩
  have hB : ∀ c, G.ownB f c ≤ 2 := by
    intro c
    by_cases hc : c.val < 2 * p
    · refine card_filter_div_le (k := 2) (by omega) (c.val - p) _ fun y hy => ?_
      have : (if y.val < 2 * p then p + y.val / 2 else y.val) = c.val := congrArg Fin.val hy
      split_ifs at this <;> omega
    · refine (Finset.card_le_one.2 fun y hy z hz => Fin.ext ?_).trans one_le_two
      have h1 : (if y.val < 2 * p then p + y.val / 2 else y.val) = c.val :=
        congrArg Fin.val (Finset.mem_filter.1 hy).2
      have h2 : (if z.val < 2 * p then p + z.val / 2 else z.val) = c.val :=
        congrArg Fin.val (Finset.mem_filter.1 hz).2
      split_ifs at h1 h2 <;> omega
  refine type_one_of_classes hP hn hN hG (by omega) hD.le (K := Fin (G.maxDeg + 1)) (by simp)
    f (fun x y _ h => ?_) (fun c => ?_) hB
    (Finset.univ.filter fun c => p ≤ c.val ∧ c.val < 2 * p) (fun x => ?_) ?_ fun c => ?_
  · have h1 := hgx x
    have h2 := hgy y
    rw [show g (Sum.inl x) = g (Sum.inr y) from congrArg Fin.val h] at h1
    omega
  · exact card_filter_div_le (k := 2000) (by omega) c.val _ fun x hx => congrArg Fin.val hx
  · have := hgx x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
    intro h
    exact absurd h (not_le.2 this)
  · have h1 : (Finset.univ.filter fun c : Fin (G.maxDeg + 1) => p ≤ c.val ∧ c.val < 2 * p).card ≤
        (Finset.Ico p (2 * p)).card :=
      Finset.card_le_card_of_injOn (fun c => c.val) (fun c hc => by simpa using hc)
        Fin.val_injective.injOn
    rw [Nat.card_Ico] at h1
    omega
  · have h1 := hB c
    split_ifs with hc
    · omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hc
      have : G.ownB f c ≤ 1 := by
        refine Finset.card_le_one.2 fun y hy z hz => Fin.ext ?_
        have h1 : (if y.val < 2 * p then p + y.val / 2 else y.val) = c.val :=
          congrArg Fin.val (Finset.mem_filter.1 hy).2
        have h2 : (if z.val < 2 * p then p + z.val / 2 else z.val) = c.val :=
          congrArg Fin.val (Finset.mem_filter.1 hz).2
        split_ifs at h1 h2 <;> omega
      omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
