/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Matching
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Distinguishing colourings: dealing colours to rows

Cyclic dealing that starts at a chosen colour, different singletons on an interval of colours, and
zero-one matrices whose column sums are small in comparison with the total. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The number of the positions `k < S` that go to the colour `c` in a cyclic deal on `m` colours
that starts at the colour `o`. -/
def dealt (m o S : ℕ) (c : Fin m) : ℕ := ((Finset.range S).filter fun k => (k + o) % m = c).card

omit [DecidableEq I] in
theorem exists_offset_deal {m : ℕ} (hm : 0 < m) (o : ℕ) (r : I → ℕ) (hr : ∀ i, r i ≤ m) :
    ∃ R : I → Finset (Fin m), (∀ i, (R i).card = r i) ∧
      ∀ c : Fin m, (Finset.univ.filter fun i => c ∈ R i).card = dealt m o (∑ i, r i) c := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨R, h1, h2⟩ := exists_cyclic_deal hm r hr
  let e : Fin m ≃ Fin m := Equiv.addRight (Fin.ofNat m o)
  refine ⟨fun i => (R i).map e.toEmbedding, fun i => (Finset.card_map _).trans (h1 i), fun c => ?_⟩
  have h3 := h2 (e.symm c)
  have h4 : (Finset.univ.filter fun i => c ∈ (R i).map e.toEmbedding) =
      Finset.univ.filter fun i => e.symm c ∈ R i := by
    ext i
    simp [Finset.mem_map_equiv]
  rw [h4, h3]
  unfold dealt
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  have h5 : ∀ d : Fin m, (e d).val = (d.val + o) % m := fun d => by
    simp [e, Fin.val_add]
  constructor
  · intro h
    have := h5 (e.symm c)
    rw [Equiv.apply_symm_apply, ← h] at this
    rw [this, Nat.mod_add_mod]
  · intro h
    have h6 := h5 ⟨k % m, Nat.mod_lt _ hm⟩
    rw [Nat.mod_add_mod, h] at h6
    rw [← Fin.ext h6, Equiv.symm_apply_apply]

theorem dealt_zero (m S : ℕ) (c : Fin m) :
    dealt m 0 S c = S / m + if c.val < S % m then 1 else 0 := by
  rw [← card_residue]; rfl

theorem dealt_le (m o S : ℕ) (c : Fin m) : dealt m o S c ≤ S / m + 1 := by
  have hm : 0 < m := c.pos
  have : NeZero m := ⟨hm.ne'⟩
  let e : Fin m ≃ Fin m := Equiv.addRight (Fin.ofNat m o)
  have h5 : ∀ d : Fin m, (e d).val = (d.val + o) % m := fun d => by
    simp [e, Fin.val_add]
  have h : dealt m o S c = ((Finset.range S).filter fun k => k % m = (e.symm c).val).card := by
    unfold dealt
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    constructor
    · intro h
      have h6 := h5 ⟨k % m, Nat.mod_lt _ hm⟩
      rw [Nat.mod_add_mod, h] at h6
      rw [← Fin.ext h6, Equiv.symm_apply_apply]
    · intro h
      have := h5 (e.symm c)
      rw [Equiv.apply_symm_apply, ← h] at this
      rw [this, Nat.mod_add_mod]
  rw [h, card_residue]
  split_ifs <;> omega

/-- Different singletons with the colours `o, …, o + |X| - 1` on `X`, and empty sets elsewhere. -/
theorem exists_singletons (X : Finset I) {m o : ℕ} (h : o + X.card ≤ m) :
    ∃ s : I → Finset (Fin m), (∀ i, (s i).card = if i ∈ X then 1 else 0) ∧
      (∀ i ∈ X, ∀ j ∈ X, s i = s j → i = j) ∧ (∀ i, ∀ c ∈ s i, o ≤ c.val ∧ c.val < o + X.card) ∧
      ∀ c : Fin m, (Finset.univ.filter fun i => c ∈ s i).card =
        if o ≤ c.val ∧ c.val < o + X.card then 1 else 0 := by
  let e := X.equivFin
  let g : X → Fin m := fun i => ⟨o + (e i).val, by have := (e i).2; omega⟩
  have hg : Injective g := fun i j hij => e.injective (Fin.ext (by
    have := congrArg Fin.val hij
    simpa [g] using this))
  refine ⟨fun i => if hi : i ∈ X then {g ⟨i, hi⟩} else ∅, fun i => ?_, fun i hi j hj hij => ?_,
    fun i c hc => ?_, fun c => ?_⟩
  · by_cases hi : i ∈ X <;> simp [hi]
  · simp only [dite_eq_left hi, dite_eq_left hj] at hij
    exact congrArg Subtype.val (hg (Finset.singleton_injective hij))
  · beta_reduce at hc
    split_ifs at hc with hi
    · rw [Finset.mem_singleton] at hc
      subst hc
      have := (e ⟨i, hi⟩).2
      simp only [g]
      omega
    · simp at hc
  · split_ifs with hc
    · let i := e.symm ⟨c.val - o, by omega⟩
      have hi : g i = c := Fin.ext (by simp [g, i]; omega)
      rw [Finset.card_eq_one]
      refine ⟨i.1, ?_⟩
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hj⟩
        beta_reduce at hj
        split_ifs at hj with hjX
        · rw [Finset.mem_singleton, ← hi] at hj
          exact (congrArg Subtype.val (hg hj)).symm
        · simp at hj
      · rintro rfl
        refine ⟨Finset.mem_univ _, ?_⟩
        beta_reduce
        rw [dite_eq_left i.2, Finset.mem_singleton]
        exact hi.symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      beta_reduce at hi
      split_ifs at hi with hiX
      · rw [Finset.mem_singleton] at hi
        subst hi
        have := (e ⟨i, hiX⟩).2
        simp only [g] at hc
        omega
      · simp at hi

omit [DecidableEq I] in
theorem card_count_union {C : Type*} [DecidableEq C] (R s : I → Finset C)
    (h : ∀ i, R i = ∅ ∨ s i = ∅) (c : C) :
    (Finset.univ.filter fun i => c ∈ R i ∪ s i).card =
      (Finset.univ.filter fun i => c ∈ R i).card + (Finset.univ.filter fun i => c ∈ s i).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h]

/-- A cyclic deal from the colour `0` on, in which the rows of size one in `X` come first and get
different colours. -/
theorem exists_deal_singletons (X : Finset I) {m : ℕ} (hm : 0 < m) (r : I → ℕ)
    (hr : ∀ i, r i ≤ m) (h1 : ∀ i ∈ X, r i = 1) (hX : X.card ≤ m) :
    ∃ R : I → Finset (Fin m), (∀ i, (R i).card = r i) ∧
      (∀ c, (Finset.univ.filter fun i => c ∈ R i).card = dealt m 0 (∑ i, r i) c) ∧
      (∀ i ∈ X, ∀ j ∈ X, R i = R j → i = j) ∧
      ∀ c, (Xᶜ.filter fun i => c ∈ R i).card ≤ (∑ i ∈ Xᶜ, r i) / m + 1 := by
  obtain ⟨s, s1, s2, -, s4⟩ := exists_singletons X (m := m) (o := 0) (by omega)
  obtain ⟨R, t1, t2⟩ := exists_offset_deal hm X.card (fun i => if i ∈ X then 0 else r i)
    fun i => by split_ifs <;> simp [hr]
  have hsum : ∑ i, (if i ∈ X then 0 else r i) = ∑ i ∈ Xᶜ, r i := by
    rw [← Finset.sum_add_sum_compl X, Finset.sum_eq_zero fun i hi => ite_eq_left hi, zero_add]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.1 hi)
  rw [hsum] at t2
  have e1 : ∀ i ∈ X, R i = ∅ := fun i hi => Finset.card_eq_zero.1 ((t1 i).trans (ite_eq_left hi))
  have e2 : ∀ i, i ∉ X → s i = ∅ := fun i hi => Finset.card_eq_zero.1 ((s1 i).trans (ite_eq_right hi))
  have e3 : ∀ i, R i = ∅ ∨ s i = ∅ := fun i => by
    by_cases hi : i ∈ X
    · exact Or.inl (e1 i hi)
    · exact Or.inr (e2 i hi)
  refine ⟨fun i => R i ∪ s i, fun i => ?_, fun c => ?_, fun i hi j hj h => ?_, fun c => ?_⟩
  · beta_reduce
    by_cases hi : i ∈ X
    · rw [e1 i hi, Finset.empty_union, s1, ite_eq_left hi, h1 i hi]
    · rw [e2 i hi, Finset.union_empty, t1, ite_eq_right hi]
  · rw [card_count_union R s e3, t2, s4]
    have hS : ∑ i, r i = X.card + ∑ i ∈ Xᶜ, r i := by
      rw [← Finset.sum_add_sum_compl X, Finset.sum_congr rfl h1]
      simp
    rw [hS]
    unfold dealt
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_add, add_comm]
    congr 1
    · rw [← Finset.card_filter]
      split_ifs with hc
      · symm
        rw [Finset.card_eq_one]
        refine ⟨c.val, ?_⟩
        ext k
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h, h'⟩
          rwa [add_zero, Nat.mod_eq_of_lt (by omega)] at h'
        · rintro rfl
          exact ⟨by omega, Nat.mod_eq_of_lt c.2⟩
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk h'
        rw [Finset.mem_range] at hk
        rw [add_zero, Nat.mod_eq_of_lt (by omega)] at h'
        omega
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_zero, add_comm]
  · simp only [e1 i hi, e1 j hj, Finset.empty_union] at h
    exact s2 i hi j hj h
  · refine le_trans (Finset.card_le_card fun i hi => ?_) ((t2 c).trans_le (dealt_le _ _ _ _))
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hi
    beta_reduce at h'
    rw [e2 i (Finset.mem_compl.1 h), Finset.union_empty] at h'
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩

/-- A zero-one matrix with given row sums at most `M` and given column sums at most `T` exists if
the totals agree and are at least `M * T`. -/
theorem exists_matrix_dense {J : Type*} [Fintype J] [DecidableEq J] (r : I → ℕ) (t : J → ℕ)
    {M T : ℕ} (hr : ∀ i, r i ≤ M) (ht : ∀ j, t j ≤ T) (hs : ∑ i, r i = ∑ j, t j)
    (h : M * T ≤ ∑ i, r i) :
    ∃ R : I → Finset J, (∀ i, (R i).card = r i) ∧
      ∀ j, (Finset.univ.filter fun i => j ∈ R i).card = t j := by
  obtain ⟨R, h1, -, h2⟩ := exists_matrix_exact (fun (_ : I) (_ : J) => True) r t hs fun W => by
    rw [Finset.filter_true]
    by_cases hW : M ≤ W.card
    · rw [Finset.sum_congr rfl fun i _ => min_eq_left ((hr i).trans hW), hs]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ W)
    · push Not at hW
      refine Nat.le_of_mul_le_mul_left (c := M) ?_ (by omega)
      have k1 : ∑ j ∈ W, t j ≤ W.card * T := by
        simpa using Finset.sum_le_card_nsmul W t T fun j _ => ht j
      have k2 : ∀ i, W.card * r i ≤ M * min (r i) W.card := fun i => by
        rcases min_cases (r i) W.card with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e]; exact Nat.mul_le_mul_right _ hW.le
        · rw [e, mul_comm M]; exact Nat.mul_le_mul_left _ (hr i)
      calc M * ∑ j ∈ W, t j ≤ M * (W.card * T) := Nat.mul_le_mul_left _ k1
        _ = W.card * (M * T) := by ring
        _ ≤ W.card * ∑ i, r i := Nat.mul_le_mul_left _ h
        _ ≤ _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => k2 i
  exact ⟨R, h1, h2⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
