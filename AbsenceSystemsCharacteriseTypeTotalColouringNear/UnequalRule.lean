/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalFlip

/-! # The completion rule for unequal sides

The two tools of the rule: `exists_units` spreads the units of the smaller side `A` evenly over the
colours, and `exists_matrix_dense` gives a zero-one matrix with the column sums that the units of `B`
then have to meet. The rule itself, with its conditions on the graph and on the classes, is
`type_one_of_classes` in `UnequalSystem.lean`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

/-- A zero-one matrix with given row and column sums in which row `i` avoids the column `φ i`. -/
theorem exists_matrix_dense {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : I → J) (r : I → ℕ) (t : J → ℕ) {M T Y : ℕ} (hr : ∀ i, r i ≤ M) (ht : ∀ j, t j ≤ T)
    (hY : ∀ j, (Finset.univ.filter fun i => φ i = j).card ≤ Y) (hs : ∑ i, r i = ∑ j, t j)
    (hS : M * (2 * T + Y) ≤ ∑ i, r i) :
    ∃ R : I → Finset J, (∀ i, (R i).card = r i) ∧ (∀ i, φ i ∉ R i) ∧
      ∀ j, (Finset.univ.filter fun i => j ∈ R i).card = t j := by
  suffices hall : ∀ W : Finset J, ∑ j ∈ W, t j ≤
      ∑ i, min (r i) (W.filter fun j => φ i ≠ j).card by
    obtain ⟨R, h1, h2, h3⟩ := exists_matrix_exact (fun i j => φ i ≠ j) r t hs hall
    exact ⟨R, h1, fun i h => h2 i _ h rfl, h3⟩
  intro W
  have hal : ∀ i, W.card ≤ (W.filter fun j => φ i ≠ j).card + if φ i ∈ W then 1 else 0 := by
    intro i
    rw [← Finset.card_filter_add_card_filter_not (s := W) (fun j => φ i ≠ j)]
    refine Nat.add_le_add_left ?_ _
    split_ifs with h
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, not_not] at ha hb
      exact ha.2.symm.trans hb.2
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj hn => ?_)).le
      exact h (not_not.1 hn ▸ hj)
  by_cases hy : M + 1 ≤ W.card
  · refine (Finset.sum_le_sum_of_subset (Finset.subset_univ W)).trans (hs.symm.le.trans ?_)
    refine Finset.sum_le_sum fun i _ => le_min le_rfl ?_
    have h1 := hal i
    have h2 := hr i
    split_ifs at h1 <;> omega
  · have hy' : W.card ≤ M := by omega
    have h0 : ∑ j ∈ W, t j ≤ W.card * T := by
      simpa using Finset.sum_le_card_nsmul W t T fun j _ => ht j
    refine h0.trans ?_
    let X := Finset.univ.filter fun i => (W.filter fun j => φ i ≠ j).card < r i
    have h1 : ∑ i, min (r i) (W.filter fun j => φ i ≠ j).card =
        ∑ i ∈ X, (W.filter fun j => φ i ≠ j).card + ∑ i ∈ Xᶜ, r i := by
      rw [← Finset.sum_add_sum_compl X]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => min_eq_right (Finset.mem_filter.1 hi).2.le
      · refine Finset.sum_congr rfl fun i hi => min_eq_left ?_
        simpa [X] using hi
    have h2 : ∑ i, r i ≤ X.card * M + ∑ i ∈ Xᶜ, r i := by
      rw [← Finset.sum_add_sum_compl X]
      refine Nat.add_le_add_right ?_ _
      simpa using Finset.sum_le_card_nsmul X r M fun i _ => hr i
    have h3 : ∑ i, (if φ i ∈ W then 1 else 0) ≤ W.card * Y := by
      have hmap : ∀ i ∈ Finset.univ.filter fun i => φ i ∈ W, φ i ∈ W :=
        fun i hi => (Finset.mem_filter.1 hi).2
      rw [← Finset.card_filter, Finset.card_eq_sum_card_fiberwise hmap]
      refine (Finset.sum_le_card_nsmul W _ Y fun j _ => ?_).trans (by simp)
      refine (Finset.card_le_card fun i hi => ?_).trans (hY j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    have h4 : X.card * W.card ≤ ∑ i ∈ X, (W.filter fun j => φ i ≠ j).card + W.card * Y := by
      have h5 : X.card * W.card ≤ ∑ i ∈ X, ((W.filter fun j => φ i ≠ j).card +
          if φ i ∈ W then 1 else 0) := by
        simpa using Finset.card_nsmul_le_sum X _ W.card fun i _ => hal i
      rw [Finset.sum_add_distrib] at h5
      have h6 : ∑ i ∈ X, (if φ i ∈ W then 1 else 0) ≤ ∑ i, (if φ i ∈ W then 1 else 0) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ X)
      omega
    rw [h1]
    rcases le_total X.card (T + Y) with hx | hx
    · have := Nat.mul_le_mul_right M hx
      have := Nat.mul_le_mul_right T hy'
      nlinarith
    · have := Nat.mul_le_mul_right W.card hx
      have := Nat.zero_le (∑ i ∈ Xᶜ, r i)
      nlinarith

/-- Spreading the units: row `i` gets `δ i` colours other than `φ i`, every colour of `Z` occurs, and
no colour occurs much more often than the average. -/
theorem exists_units {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (φ : I → Fin q) (δ : I → ℕ)
    (Z : Finset (Fin q)) {M : ℕ} (hδ : ∀ i, δ i ≤ M) (hM : M + 1 ≤ q) (hZ : ∀ i, φ i ∉ Z)
    (hZc : Z.card ≤ ∑ i, δ i) :
    ∃ S : I → Finset (Fin q), (∀ i, (S i).card = δ i) ∧ (∀ i, φ i ∉ S i) ∧
      (∀ c ∈ Z, 1 ≤ (Finset.univ.filter fun i => c ∈ S i).card) ∧
      ∀ c, ((Finset.univ.filter fun i => c ∈ S i).card - 1) * (q - (M + 1)) ≤ ∑ i, δ i := by
  classical
  let good : Finset (I → Finset (Fin q)) := Finset.univ.filter fun S =>
    (∀ i, (S i).card = δ i) ∧ (∀ i, φ i ∉ S i) ∧
      ∀ c ∈ Z, 1 ≤ (Finset.univ.filter fun i => c ∈ S i).card
  have hne : good.Nonempty := by
    obtain ⟨e⟩ : Nonempty (Z ↪ Σ i, Fin (δ i)) :=
      Embedding.nonempty_of_card_le (by simpa using hZc)
    have h0 : ∀ i, ∃ s : Finset (Fin q), (∀ c : Z, (e c).1 = i → c.1 ∈ s) ∧ φ i ∉ s ∧
        s.card = δ i := by
      intro i
      let s₀ : Finset (Fin q) := (Finset.univ.filter fun c : Z => (e c).1 = i).map
        (Embedding.subtype _)
      have h1 : s₀.card ≤ δ i := by
        rw [Finset.card_map]
        have : (Finset.univ.filter fun c : Z => (e c).1 = i).card ≤
            (Finset.univ.filter fun u : Σ i, Fin (δ i) => u.1 = i).card :=
          Finset.card_le_card_of_injOn e (fun c hc => by simpa using hc) e.injective.injOn
        refine this.trans ?_
        have h2 : (Finset.univ.filter fun u : Σ i, Fin (δ i) => u.1 = i) ⊆
            Finset.univ.map (Embedding.sigmaMk (β := fun i => Fin (δ i)) i) := by
          rintro ⟨j, k⟩ hj
          obtain rfl : j = i := by simpa using hj
          exact Finset.mem_map.2 ⟨k, Finset.mem_univ _, rfl⟩
        simpa using Finset.card_le_card h2
      have h2 : s₀ ⊆ Finset.univ.erase (φ i) := by
        intro c hc
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hc
        exact Finset.mem_erase.2 ⟨fun h => hZ i (h ▸ z.2), Finset.mem_univ _⟩
      have h3 : δ i ≤ (Finset.univ.erase (φ i)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := hδ i
        omega
      obtain ⟨s, k1, k2, k3⟩ := Finset.exists_subsuperset_card_eq h2 h1 h3
      refine ⟨s, fun c hc => k1 (Finset.mem_map.2 ⟨c, by simpa using hc, rfl⟩), fun h => ?_, k3⟩
      exact (Finset.mem_erase.1 (k2 h)).1 rfl
    choose s k1 k2 k3 using h0
    refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, k3, k2, fun c hc => ?_⟩⟩
    exact Finset.card_pos.2 ⟨(e ⟨c, hc⟩).1, by simpa using k1 _ ⟨c, hc⟩ rfl⟩
  obtain ⟨S, hS, hmin⟩ := good.exists_min_image
    (fun S => ∑ c, (Finset.univ.filter fun i => c ∈ S i).card ^ 2) hne
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hS
  refine ⟨S, h1, h2, h3, fun c => ?_⟩
  let l : Fin q → ℕ := fun c => (Finset.univ.filter fun i => c ∈ S i).card
  change (l c - 1) * _ ≤ _
  by_cases hl : l c ≤ 1
  · rw [Nat.sub_eq_zero_of_le hl, Nat.zero_mul]
    exact Nat.zero_le _
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < l c by omega)
  replace hx : c ∈ S x := by simpa using hx
  have key : ∀ y ∈ (insert (φ x) (S x))ᶜ, l c - 1 ≤ l y := by
    intro y hy
    by_contra hlt
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hy
    have hyc : y ≠ c := fun h => hy.2 (h ▸ hx)
    let S' := update S x (insert y ((S x).erase c))
    have hS' : ∀ i, S' i = if i = x then insert y ((S i).erase c) else S i := by
      intro i
      by_cases hi : i = x
      · subst hi; simp [S']
      · simp [S', hi]
    let l' : Fin q → ℕ := fun c => (Finset.univ.filter fun i => c ∈ S' i).card
    have e1 : l' c + 1 = l c := by
      have : (Finset.univ.filter fun i => c ∈ S' i) = (Finset.univ.filter fun i => c ∈ S i).erase x := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hS']
        split_ifs with hi
        · simp [hyc.symm, hi]
        · simp [hi]
      simp only [l', this]
      exact Finset.card_erase_add_one (by simpa using hx)
    have e2 : l' y = l y + 1 := by
      have : (Finset.univ.filter fun i => y ∈ S' i) = insert x (Finset.univ.filter fun i => y ∈ S i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hS']
        split_ifs with hi
        · simp [hi]
        · simp [hi]
      simp only [l', this]
      exact Finset.card_insert_of_notMem (by simpa using hy.2)
    have e3 : ∀ k, k ≠ c → k ≠ y → l' k = l k := by
      intro k hc hk
      simp only [l', l]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS']
      split_ifs with hi
      · simp [hc, hk]
      · rfl
    have hg : S' ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_, fun i => ?_, fun k hk => ?_⟩
      · rw [hS']
        split_ifs with hi
        · subst hi
          rw [Finset.card_insert_of_notMem (by simp [hy.2]), Finset.card_erase_add_one hx, h1]
        · exact h1 i
      · rw [hS']
        split_ifs with hi
        · subst hi
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => hy.1 h.symm, fun _ => h2 _⟩
        · exact h2 i
      · change 1 ≤ l' k
        by_cases k1 : k = c
        · subst k1; omega
        by_cases k2 : k = y
        · subst k2; omega
        · rw [e3 k k1 k2]
          exact h3 k hk
    have h4 : ∑ k, l k ^ 2 ≤ ∑ k, l' k ^ 2 := hmin S' hg
    have h5 : ∑ k, (l' k ^ 2 + if k = c then 2 * l c - 1 else 0) =
        ∑ k, (l k ^ 2 + if k = y then 2 * l y + 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases k1 : k = c
      · subst k1
        rw [ite_eq_left rfl, ite_eq_right hyc.symm, ← e1]
        have : 2 * (l' k + 1) - 1 = 2 * l' k + 1 := by omega
        rw [this]
        ring
      by_cases k2 : k = y
      · subst k2
        rw [ite_eq_right k1, ite_eq_left rfl, e2]
        ring
      · rw [ite_eq_right k1, ite_eq_right k2, e3 k k1 k2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)] at h5
    omega
  calc (l c - 1) * (q - (M + 1)) ≤ ∑ y ∈ (insert (φ x) (S x))ᶜ, l y := by
        have h4 := Finset.card_nsmul_le_sum _ l _ key
        rw [smul_eq_mul, mul_comm] at h4
        refine (Nat.mul_le_mul_left _ ?_).trans h4
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_insert_le (φ x) (S x)
        have := h1 x
        have := hδ x
        omega
    _ ≤ ∑ y, l y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ i, δ i := by
        rw [← Finset.sum_congr rfl fun i _ => h1 i]
        exact (sum_card_eq_sum_count S).symm

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
