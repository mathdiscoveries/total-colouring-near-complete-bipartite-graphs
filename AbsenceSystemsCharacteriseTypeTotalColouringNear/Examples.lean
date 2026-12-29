/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Counting
public import Mathlib.Algebra.Group.Fin.Basic

/-! # The examples of (4b)

Type 2 graphs on equal sides whose bipartite complement has no 4-cycle. The missing edges are shifts
by `2 ^ i - 1` modulo `n`, and `h - 2` further edges. The first section describes graphs that are given
by their missing edges. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph

/-- The bipartite graph with sides `Fin n` whose missing edges are given by `J`. -/
def ofMissing (n : ℕ) (hn : 0 < n) (J : Fin n → Fin n → Prop) : BipGraph :=
  ⟨n, n, hn, hn, fun x y => ¬ J x y⟩

section
variable {n : ℕ} {hn : 0 < n} {J : Fin n → Fin n → Prop}

open Classical in
theorem ofMissing_compl_deg_inl (x : Fin n) :
    (ofMissing n hn J).compl.deg (Sum.inl x) = (Finset.univ.filter fun y => J x y).card := by
  refine ((ofMissing n hn J).compl.deg_inl x).trans ?_
  change {y : Fin n | ¬ ¬ J x y}.ncard = _
  simp only [not_not]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
theorem ofMissing_compl_deg_inr (y : Fin n) :
    (ofMissing n hn J).compl.deg (Sum.inr y) = (Finset.univ.filter fun x => J x y).card := by
  refine ((ofMissing n hn J).compl.deg_inr y).trans ?_
  change {x : Fin n | ¬ ¬ J x y}.ncard = _
  simp only [not_not]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

theorem ofMissing_compl_adj {x y : Fin n} : (ofMissing n hn J).compl.adj x y ↔ J x y := not_not

/-- If all missing degrees are at least `h` and one of them is `h`, then `D = n - h`. -/
theorem ofMissing_maxDeg {h : ℕ} (h1 : ∀ v, h ≤ (ofMissing n hn J).compl.deg v)
    (x : Fin n) (h2 : (ofMissing n hn J).compl.deg (Sum.inl x) = h) :
    (ofMissing n hn J).maxDeg + h = n := by
  have e1 := fun x => (ofMissing n hn J).compl_deg_inl x
  have e2 := fun x => (ofMissing n hn J).compl_deg_inr x
  change ∀ x : Fin n, _ = n at e1
  change ∀ x : Fin n, _ = n at e2
  have h3 := e1 x
  rw [(ofMissing n hn J).maxDeg_eq (m := n - h) ?_ (Sum.inl x) (by omega)]
  · omega
  · rintro (z | z)
    · have := e1 z
      have := h1 (Sum.inl z)
      omega
    · have := e2 z
      have := h1 (Sum.inr z)
      omega

theorem ofMissing_deficiency {h : ℕ} (hD : (ofMissing n hn J).maxDeg + h = n)
    (v : (ofMissing n hn J).V) :
    (ofMissing n hn J).deficiency v + h = (ofMissing n hn J).compl.deg v := by
  have key : ∀ {c D δ : ℕ}, D + h = n → c + D = n + δ → δ + h = c := by omega
  rcases v with x | y
  · exact key hD ((ofMissing n hn J).compl_deg_add_maxDeg_inl x)
  · exact key hD ((ofMissing n hn J).compl_deg_add_maxDeg_inr y)

end

/-! ## Shifts by one less than the powers of two -/

theorem two_pow_add {i j k l : ℕ} (h : 2 ^ j + 2 ^ k = 2 ^ l + 2 ^ i) : j = l ∨ j = i := by
  have key : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → a = c ∧ b = d := by
    intro a b c d hab hcd h
    have p1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have p2 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hcd
    have q1 : 0 < 2 ^ a := by positivity
    have q2 : 0 < 2 ^ c := by positivity
    have hbd : b = d := by
      rcases lt_trichotomy b d with hlt | he | hlt
      · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt hlt)
        rw [pow_succ] at this
        omega
      · exact he
      · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt hlt)
        rw [pow_succ] at this
        omega
    subst hbd
    exact ⟨Nat.pow_right_injective le_rfl (by simpa using h), rfl⟩
  rcases le_total j k with h1 | h1 <;> rcases le_total l i with h2 | h2
  · exact Or.inl (key h1 h2 h).1
  · exact Or.inr (key h1 h2 (h.trans (add_comm _ _))).1
  · exact Or.inr (key h1 h2 ((add_comm _ _).trans h)).2
  · exact Or.inl (key h1 h2 ((add_comm _ _).trans (h.trans (add_comm _ _)))).2

/-- The missing edges of the example of (4b): shifts by `2 ^ i - 1` for `i < h`, and `h - 2` edges
of the shift by `2 ^ h - 1`. -/
def shifts (n h : ℕ) (x y : Fin n) : Prop :=
  ∃ i, i ≤ h ∧ (i < h ∨ x.val < h - 2) ∧ y.val ≡ x.val + (2 ^ i - 1) [MOD n]

section
variable {n h : ℕ} (hn : 2 ^ (h + 3) ≤ n)
include hn

theorem pow_lt_of_le {i : ℕ} (hi : i ≤ h) : 2 ^ i * 8 ≤ n := by
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi
  have e : 2 ^ (h + 3) = 2 ^ h * 8 := by rw [pow_add]; norm_num
  omega

theorem shifts_squareFree {x x' y y' : Fin n} (hx : x ≠ x') (hy : y ≠ y')
    (h1 : shifts n h x y) (h2 : shifts n h x y') (h3 : shifts n h x' y) (h4 : shifts n h x' y') :
    False := by
  obtain ⟨i, hi, -, h1⟩ := h1
  obtain ⟨k, hk, -, h2⟩ := h2
  obtain ⟨j, hj, -, h3⟩ := h3
  obtain ⟨l, hl, -, h4⟩ := h4
  have b1 := pow_lt_of_le hn hi
  have b2 := pow_lt_of_le hn hj
  have b3 := pow_lt_of_le hn hk
  have b4 := pow_lt_of_le hn hl
  have q1 : 0 < 2 ^ i := by positivity
  have q2 : 0 < 2 ^ j := by positivity
  have q3 : 0 < 2 ^ k := by positivity
  have q4 : 0 < 2 ^ l := by positivity
  have c1 := h1.symm.trans h3
  have c2 := (h2.symm.trans h4).symm
  have c3 := c1.add c2
  have c4 : (x.val + x'.val) + (2 ^ i + 2 ^ l) ≡ (x.val + x'.val) + (2 ^ j + 2 ^ k) [MOD n] := by
    have := c3.add_right 2
    convert this using 1 <;> omega
  have c5 := (Nat.ModEq.add_left_cancel' _ c4).eq_of_lt_of_lt (by omega) (by omega)
  have e : j = l ∨ j = i := two_pow_add (k := k) (by omega)
  rcases e with e | e
  · subst e
    exact hy (Fin.ext ((h3.trans h4.symm).eq_of_lt_of_lt y.2 y'.2))
  · subst e
    exact hx (Fin.ext ((Nat.ModEq.add_right_cancel' _ c1).eq_of_lt_of_lt x.2 x'.2))

open Classical in
theorem card_shifts_right (x : Fin n) : (Finset.univ.filter fun y => shifts n h x y).card =
    h + if x.val < h - 2 then 1 else 0 := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let I : Finset ℕ := (Finset.range (h + 1)).filter fun i => i < h ∨ x.val < h - 2
  have hI : I.card = h + if x.val < h - 2 then 1 else 0 := by
    split_ifs with hx
    · exact (congrArg Finset.card (Finset.filter_true_of_mem fun i _ => Or.inr hx)).trans
        (Finset.card_range _)
    · have : I = Finset.range h := by
        ext i
        simp only [I, Finset.mem_filter, Finset.mem_range]
        omega
      rw [this, Finset.card_range]
      rfl
  rw [← hI]
  symm
  refine Finset.card_bij (fun i _ => ⟨(x.val + (2 ^ i - 1)) % n, Nat.mod_lt _ hn0⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, Nat.lt_succ_iff.1 (Finset.mem_range.1 h1), h2,
      Nat.mod_modEq _ _⟩
  · intro i hi j hj e
    have b1 := pow_lt_of_le hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1))
    have b2 := pow_lt_of_le hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
    have q1 : 0 < 2 ^ i := by positivity
    have q2 : 0 < 2 ^ j := by positivity
    have e1 : x.val + (2 ^ i - 1) ≡ x.val + (2 ^ j - 1) [MOD n] := congrArg Fin.val e
    have e2 := (Nat.ModEq.add_left_cancel' _ e1).eq_of_lt_of_lt (by omega) (by omega)
    exact Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ j by omega)
  · intro y hy
    obtain ⟨i, h1, h2, h3⟩ := (Finset.mem_filter.1 hy).2
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h1), h2⟩, Fin.ext ?_⟩
    exact Eq.trans h3.symm (Nat.mod_eq_of_lt y.2)

open Classical in
theorem card_shifts_left (y : Fin n) : h ≤ (Finset.univ.filter fun x => shifts n h x y).card ∧
    (Finset.univ.filter fun x => shifts n h x y).card ≤ h + 1 := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let g : ℕ → Fin n := fun i => ⟨(y.val + (n - (2 ^ i - 1))) % n, Nat.mod_lt _ hn0⟩
  have hg : ∀ i ≤ h, y.val ≡ (g i).val + (2 ^ i - 1) [MOD n] := by
    intro i hi
    have b1 := pow_lt_of_le hn hi
    have := (Nat.mod_modEq (y.val + (n - (2 ^ i - 1))) n).add_right (2 ^ i - 1)
    rw [show y.val + (n - (2 ^ i - 1)) + (2 ^ i - 1) = y.val + n by omega] at this
    exact (this.trans (by simp [Nat.ModEq])).symm
  constructor
  · refine (Finset.card_range h).symm.le.trans (Finset.card_le_card_of_injOn g ?_ ?_)
    · intro i hi
      have hi := Finset.mem_range.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi.le, Or.inl hi, hg i hi.le⟩
    · intro i hi j hj e
      have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      have b1 := pow_lt_of_le hn hi.le
      have b2 := pow_lt_of_le hn hj.le
      have q1 : 0 < 2 ^ i := by positivity
      have q2 : 0 < 2 ^ j := by positivity
      have e1 := (hg i hi.le).symm.trans (hg j hj.le)
      rw [e] at e1
      have e2 := (Nat.ModEq.add_left_cancel' _ e1).eq_of_lt_of_lt (by omega) (by omega)
      exact Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ j by omega)
  · rw [← Finset.card_range (h + 1)]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := g))
    intro x hx
    obtain ⟨i, h1, -, h3⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le h1), Fin.ext ?_⟩
    exact (Nat.ModEq.add_right_cancel' _ (h3.symm.trans (hg i h1))).symm.eq_of_lt_of_lt
      (Fin.isLt _) x.2

end
end BipGraph

/-- The examples of (4b): for every `h ≥ 2` and all large `n` there is a near-complete graph with
equal sides of size `n`, `D = n - h`, `d = h - 2`, no 4-cycle in `J`, and `χ''(G) = D + 2`. -/
theorem square_free_type_two_examples (h : ℕ) (hh : 2 ≤ h) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + h = n ∧ G.shortfall = h - 2 ∧
      SquareFree G.compl.graph ∧ G.chi = G.maxDeg + 2 := by
  classical
  refine ⟨max (2 ^ (h + 3)) (100000 * (h + 1)), fun n hn => ?_⟩
  have h1 := (le_max_left _ _).trans hn
  have h2 := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  let G := BipGraph.ofMissing n hn0 (BipGraph.shifts n h)
  have dA : ∀ x : Fin n, G.compl.deg (Sum.inl x) = h + if x.val < h - 2 then 1 else 0 := fun x => by
    rw [← BipGraph.card_shifts_right h1 x]
    exact BipGraph.ofMissing_compl_deg_inl x
  have dB : ∀ y : Fin n, h ≤ G.compl.deg (Sum.inr y) ∧ G.compl.deg (Sum.inr y) ≤ h + 1 := by
    intro y
    have := BipGraph.card_shifts_left h1 y
    rw [show G.compl.deg (Sum.inr y) = _ from BipGraph.ofMissing_compl_deg_inr y]
    exact this
  have hD : G.maxDeg + h = n := by
    refine BipGraph.ofMissing_maxDeg ?_ ⟨n - 1, by omega⟩ ?_
    · rintro (x | y)
      · exact (Nat.le_add_right _ _).trans (dA x).ge
      · exact (dB y).1
    · rw [dA, ite_eq_right (by simp only; omega), add_zero]
  have hd : G.shortfall = h - 2 := by
    rw [(G.shortfall_eq rfl).1]
    have : ∀ x : Fin n, G.deficiency (Sum.inl x) = if x.val < h - 2 then 1 else 0 := fun x => by
      have := (BipGraph.ofMissing_deficiency hD (Sum.inl x)).trans (dA x)
      exact Nat.add_right_cancel (this.trans (add_comm _ _))
    refine (Finset.sum_congr rfl fun x _ => this x).trans ?_
    refine (Finset.card_filter (fun x : Fin n => x.val < h - 2) Finset.univ).symm.trans ?_
    rw [Fin.card_filter_val_lt]
    omega
  have hs : SquareFree G.compl.graph := by
    refine G.compl.squareFree_of_adj fun x x' y y' hx hy a1 a2 a3 a4 => ?_
    exact BipGraph.shifts_squareFree h1 hx hy (BipGraph.ofMissing_compl_adj.1 a1)
      (BipGraph.ofMissing_compl_adj.1 a2) (BipGraph.ofMissing_compl_adj.1 a3)
      (BipGraph.ofMissing_compl_adj.1 a4)
  refine ⟨G, G.nearComplete_of_compl_deg ?_ ?_, rfl, rfl, hD, hd, hs, ?_⟩
  · intro x
    have := dA x
    change _ ≤ n
    split_ifs at this <;> omega
  · intro y
    have := dB y
    change _ ≤ n
    omega
  · refine G.chi_eq_or.resolve_left fun hc => ?_
    have := hs.packing_eq_zero (packing_of_type_one G rfl hc)
    change n - G.maxDeg - 1 - G.shortfall = 0 at this
    omega

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
