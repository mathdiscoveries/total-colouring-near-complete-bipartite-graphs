/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Distinguishing colourings: the swap lemma

A family of finite sets, the rows, is changed by exchanges of two colours between two rows of a
pool. Let `M` bound the sizes of the rows of the pool, and let `T` and `T₀` bound the numbers of the
rows with a given colour, in the pool and in the whole family. If every protected row of the pool has
at least two colours, and the sizes of the rows of the pool add up to more than `2 M T + 2 T₀ T`, then
exchanges make every protected row of the pool different from all other protected rows. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- The number of the ordered pairs of different rows in `K` that are equal sets. -/
def equalPairs (K : Finset I) (R : I → Finset C) : ℕ :=
  (K.offDiag.filter fun p => R p.1 = R p.2).card

/-- One exchange. -/
theorem exists_swap (R : I → Finset C) (pool K : Finset I) {T T₀ M : ℕ}
    (hT : ∀ c, (pool.filter fun i => c ∈ R i).card ≤ T)
    (hT₀ : ∀ c, (Finset.univ.filter fun i => c ∈ R i).card ≤ T₀)
    (hM : ∀ i ∈ pool, (R i).card ≤ M) (h2 : ∀ i ∈ pool, i ∈ K → 2 ≤ (R i).card)
    (hW : 2 * M * T + 2 * T₀ * T < ∑ i ∈ pool, (R i).card)
    {v v' : I} (hv : v ∈ pool) (hvK : v ∈ K) (hvK' : v' ∈ K) (hne : v ≠ v') (he : R v = R v') :
    ∃ R' : I → Finset C, (∀ i, i ∉ pool → R' i = R i) ∧ (∀ i, (R' i).card = (R i).card) ∧
      (∀ Z, pool ⊆ Z → ∀ c, (Z.filter fun i => c ∈ R' i).card = (Z.filter fun i => c ∈ R i).card) ∧
      equalPairs K R' < equalPairs K R := by
  classical
  set Q := R v with hQ
  have hQ2 : 2 ≤ Q.card := h2 v hv hvK
  -- all exchanges
  let E : Finset (I × C × C) := pool.biUnion fun u =>
    ((Q \ R u) ×ˢ (R u \ Q)).image fun p => (u, p.1, p.2)
  have hE : ∀ u c c', (u, c, c') ∈ E ↔ u ∈ pool ∧ (c ∈ Q ∧ c ∉ R u) ∧ c' ∈ R u ∧ c' ∉ Q := by
    intro u c c'
    simp only [E, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨u, h, a, b, h', rfl, rfl, rfl⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨u, h, c, c', h', rfl, rfl, rfl⟩
  have hEc : E.card = ∑ u ∈ pool, (Q \ R u).card * (R u \ Q).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective, Finset.card_product]
      intro p p' h
      exact Prod.ext (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2) h)
    · intro u _ u' _ huu
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p', -, h⟩ := Finset.mem_image.1 hx'
      exact huu (congrArg Prod.fst h).symm
  have hEl : Q.card * ∑ u ∈ pool, (R u).card ≤ E.card + Q.card * (2 * M * T) := by
    have h1 : ∑ u ∈ pool, (Q ∩ R u).card ≤ Q.card * T := by
      have h3 : ∀ u, (Q ∩ R u).card = ∑ c ∈ Q, if c ∈ R u then 1 else 0 := fun u => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      simp only [h3]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ T fun c _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [← Finset.card_filter]
      exact hT c
    have h4 : ∀ u ∈ pool, Q.card * (R u).card ≤
        (Q \ R u).card * (R u \ Q).card + (Q ∩ R u).card * (2 * M) := by
      intro u hu
      have k1 := Finset.card_sdiff_add_card_inter Q (R u)
      have k2 := Finset.card_sdiff_add_card_inter (R u) Q
      rw [Finset.inter_comm] at k2
      have k3 := hM u hu
      have k4 := hM v hv
      rw [← hQ] at k4
      nlinarith
    rw [Finset.mul_sum, hEc]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    refine Nat.add_le_add_left ((Nat.mul_le_mul_right _ h1).trans_eq ?_) _
    ring
  -- the exchanges after which `v` agrees with a protected row
  have hκ : ∀ X Y : Finset C, ∃ x : Option C, ∀ y, X \ Y = {y} → x = some y := by
    intro X Y
    by_cases h : ∃ y, X \ Y = {y}
    · obtain ⟨y, hy⟩ := h
      refine ⟨some y, fun z hz => ?_⟩
      rw [hy] at hz
      rw [Finset.singleton_injective hz]
    · exact ⟨none, fun y hy => absurd ⟨y, hy⟩ h⟩
  choose κ hκ using hκ
  have hg : ∀ (c : C) (X : Finset C), ∃ x : C, 2 ≤ X.card → x ∈ X ∧ x ≠ c := by
    intro c X
    by_cases h : 2 ≤ X.card
    · obtain ⟨x, hx⟩ := Finset.exists_mem_ne h c
      exact ⟨x, fun _ => hx⟩
    · exact ⟨c, fun h' => absurd h' h⟩
  choose g hg using hg
  let bad₁ := E.filter fun p => ∃ w ∈ K, insert p.2.2 (Q.erase p.2.1) = R w
  have hb₁ : bad₁.card ≤ Q.card * (T₀ * T) := by
    refine le_trans (Finset.card_le_card (t := Q.biUnion fun c =>
      (Finset.univ.filter fun w => g c Q ∈ R w).biUnion fun w =>
        (pool.filter fun u => ∃ d, κ (R w) Q = some d ∧ d ∈ R u).image fun u =>
          (u, c, (κ (R w) Q).getD c)) ?_) ?_
    · rintro ⟨u, c, c'⟩ hp
      obtain ⟨hp, w, -, hw⟩ := Finset.mem_filter.1 hp
      obtain ⟨hu, ⟨hc, hcu⟩, hc', hcQ⟩ := (hE _ _ _).1 hp
      have hw : insert c' (Q.erase c) = R w := hw
      have h3 : R w \ Q = {c'} := by
        rw [← hw]
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h.2 h'
        · rintro rfl; exact ⟨Or.inl rfl, hcQ⟩
      have h4 := hκ _ _ _ h3
      have h5 := hg c Q hQ2
      refine Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2 ⟨w, ?_, Finset.mem_image.2
        ⟨u, Finset.mem_filter.2 ⟨hu, c', h4, hc'⟩, by rw [h4]; rfl⟩⟩⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← hw]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h5.2, h5.1⟩)
    · refine Finset.card_biUnion_le_card_mul _ _ _ fun c _ => ?_
      refine (Finset.card_biUnion_le_card_mul _ _ T fun w _ => ?_).trans
        (Nat.mul_le_mul_right _ (hT₀ _))
      refine Finset.card_image_le.trans ?_
      cases h : κ (R w) Q with
      | none => simp
      | some d => simpa using hT d
  let bad₂ := E.filter fun p => p.1 ∈ K ∧ ∃ w ∈ K, insert p.2.1 ((R p.1).erase p.2.2) = R w
  have hb₂ : bad₂.card ≤ Q.card * (T₀ * T) := by
    refine le_trans (Finset.card_le_card (t := Q.biUnion fun c =>
      (Finset.univ.filter fun w => c ∈ R w).biUnion fun w =>
        (pool.filter fun u => g c (R w) ∈ R u).image fun u =>
          (u, c, (κ (R u) (R w)).getD c)) ?_) ?_
    · rintro ⟨u, c, c'⟩ hp
      obtain ⟨hp, huK, w, -, hw⟩ := Finset.mem_filter.1 hp
      obtain ⟨hu, ⟨hc, hcu⟩, hc', hcQ⟩ := (hE _ _ _).1 hp
      have hw : insert c ((R u).erase c') = R w := hw
      have huK : u ∈ K := huK
      have hcc : c' ≠ c := fun h => hcu (h ▸ hc')
      have h3 : R u \ R w = {c'} := by
        rw [← hw]
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
          not_or, not_and]
        constructor
        · rintro ⟨h, h', h''⟩
          by_contra hd
          exact h'' hd h
        · rintro rfl; exact ⟨hc', hcc, fun h => absurd rfl h⟩
      have h4 := hκ _ _ _ h3
      have hwc : 2 ≤ (R w).card := by
        rw [← hw, Finset.card_insert_of_notMem fun h => hcu (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hc']
        have := h2 u hu huK
        omega
      have h5 := hg c (R w) hwc
      refine Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2 ⟨w, ?_, Finset.mem_image.2
        ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩, by rw [h4]; rfl⟩⟩⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [← hw]
        exact Finset.mem_insert_self _ _
      · have h6 : g c (R w) ∈ insert c ((R u).erase c') := by rw [hw]; exact h5.1
        exact Finset.mem_of_mem_erase ((Finset.mem_insert.1 h6).resolve_left h5.2)
    · refine Finset.card_biUnion_le_card_mul _ _ _ fun c _ => ?_
      refine (Finset.card_biUnion_le_card_mul _ _ T fun w _ => ?_).trans
        (Nat.mul_le_mul_right _ (hT₀ _))
      exact Finset.card_image_le.trans (hT _)
  -- a good exchange
  obtain ⟨⟨u, c, c'⟩, hp, hgood⟩ : ∃ p ∈ E, p ∉ bad₁ ∪ bad₂ := by
    by_contra hcon
    push Not at hcon
    have l1 := (Finset.card_le_card (fun p hp => hcon p hp : E ⊆ _)).trans
      (Finset.card_union_le _ _)
    have l2 := Nat.mul_lt_mul_of_pos_left hW (by omega : 0 < Q.card)
    rw [mul_add] at l2
    have l3 : Q.card * (2 * T₀ * T) = 2 * (Q.card * (T₀ * T)) := by ring
    omega
  obtain ⟨hu, ⟨hc, hcu⟩, hc', hcQ⟩ := (hE _ _ _).1 hp
  rw [Finset.mem_union, not_or] at hgood
  have g₁ : ∀ w ∈ K, insert c' (Q.erase c) ≠ R w := fun w hw h =>
    hgood.1 (Finset.mem_filter.2 ⟨hp, w, hw, h⟩)
  have g₂ : u ∈ K → ∀ w ∈ K, insert c ((R u).erase c') ≠ R w := fun huK w hw h =>
    hgood.2 (Finset.mem_filter.2 ⟨hp, huK, w, hw, h⟩)
  have huv : u ≠ v := fun h => hcu (h ▸ hc)
  have hcc : c' ≠ c := fun h => hcu (h ▸ hc')
  let R' : I → Finset C := fun i => if i = v then insert c' (Q.erase c) else
    if i = u then insert c ((R u).erase c') else R i
  have r1 : R' v = insert c' (Q.erase c) := ite_eq_left rfl
  have r2 : R' u = insert c ((R u).erase c') := (ite_eq_right huv).trans (ite_eq_left rfl)
  have r3 : ∀ i, i ≠ v → i ≠ u → R' i = R i := fun i h h' =>
    (ite_eq_right h).trans (ite_eq_right h')
  refine ⟨R', fun i hi => r3 i (fun h => hi (h ▸ hv)) fun h => hi (h ▸ hu), fun i => ?_,
    fun Z hZ d => ?_, ?_⟩
  · by_cases h : i = v
    · subst h
      rw [r1, Finset.card_insert_of_notMem fun h => hcQ (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hc]
      have : Q.card = (R i).card := rfl
      omega
    by_cases h' : i = u
    · subst h'
      rw [r2, Finset.card_insert_of_notMem fun h => hcu (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hc']
      have := Finset.card_pos.2 ⟨c', hc'⟩
      omega
    rw [r3 i h h']
  · have hvZ := hZ hv
    have huZ : u ∈ Z.erase v := Finset.mem_erase.2 ⟨huv, hZ hu⟩
    rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hvZ,
      ← Finset.add_sum_erase _ _ hvZ, ← Finset.add_sum_erase _ _ huZ,
      ← Finset.add_sum_erase _ _ huZ]
    have hrest : ∑ i ∈ (Z.erase v).erase u, (if d ∈ R' i then 1 else 0) =
        ∑ i ∈ (Z.erase v).erase u, if d ∈ R i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
      rw [r3 i (Finset.mem_erase.1 h2).1 h1]
    rw [hrest, r1, r2, ← add_assoc, ← add_assoc]
    congr 1
    rw [← hQ]
    by_cases hd : d = c
    · subst hd
      simp [hc, hcu, hcc.symm]
    by_cases hd' : d = c'
    · subst hd'
      simp [hc', hcQ, hcc]
    simp [hd, hd']
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun p hp => ?_, fun h => ?_⟩)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨i, j⟩ := p
      obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp1
      have hp2 : R' i = R' j := hp2
      have d1 : c' ∈ R' v := by rw [r1]; exact Finset.mem_insert_self _ _
      have d2 : c' ∉ R' u := by
        rw [r2, Finset.mem_insert, not_or]
        exact ⟨hcc, fun h => (Finset.mem_erase.1 h).1 rfl⟩
      have key : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → R' i = R' j → i ≠ v ∧ i ≠ u := by
        intro i hi j hj hij h
        constructor
        · rintro rfl
          by_cases hj' : j = u
          · subst hj'; exact d2 (h ▸ d1)
          · rw [r1, r3 j hij.symm hj'] at h
            exact g₁ j hj h
        · rintro rfl
          by_cases hj' : j = v
          · subst hj'; exact d2 (h ▸ d1)
          · rw [r2, r3 j hj' hij.symm] at h
            exact g₂ hi j hj h
      have f1 := key i hi j hj hij hp2
      have f2 := key j hj i hi hij.symm hp2.symm
      refine Finset.mem_filter.2 ⟨hp1, ?_⟩
      rwa [r3 i f1.1 f1.2, r3 j f2.1 f2.2] at hp2
    · have hm : (v, v') ∈ K.offDiag.filter fun p => R p.1 = R p.2 :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hvK, hvK', hne⟩, he⟩
      rw [← h] at hm
      have h3 : R' v = R' v' := (Finset.mem_filter.1 hm).2
      have h4 : v' ≠ u := fun h => hcu (h ▸ he ▸ hc)
      rw [r1, r3 v' hne.symm h4] at h3
      exact g₁ v' hvK' h3

/-- The swap lemma, iterated until no protected row of the pool is equal to another protected row.
-/
theorem exists_swapped (R : I → Finset C) (pool K : Finset I) {T T₀ M : ℕ}
    (hT : ∀ c, (pool.filter fun i => c ∈ R i).card ≤ T)
    (hT₀ : ∀ c, (Finset.univ.filter fun i => c ∈ R i).card ≤ T₀)
    (hM : ∀ i ∈ pool, (R i).card ≤ M) (h2 : ∀ i ∈ pool, i ∈ K → 2 ≤ (R i).card)
    (hW : 2 * M * T + 2 * T₀ * T < ∑ i ∈ pool, (R i).card) :
    ∃ R' : I → Finset C, (∀ i, i ∉ pool → R' i = R i) ∧ (∀ i, (R' i).card = (R i).card) ∧
      (∀ Z, pool ⊆ Z → ∀ c, (Z.filter fun i => c ∈ R' i).card = (Z.filter fun i => c ∈ R i).card) ∧
      ∀ i ∈ pool, i ∈ K → ∀ j ∈ K, i ≠ j → R' i ≠ R' j := by
  induction hm : equalPairs K R using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    by_cases h : ∀ i ∈ pool, i ∈ K → ∀ j ∈ K, i ≠ j → R i ≠ R j
    · exact ⟨R, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, h⟩
    · push Not at h
      obtain ⟨i, hi, hiK, j, hjK, hij, he⟩ := h
      obtain ⟨R₁, a1, a2, a3, a4⟩ := exists_swap R pool K hT hT₀ hM h2 hW hi hiK hjK hij he
      obtain ⟨R₂, b1, b2, b3, b4⟩ := ih _ (hm ▸ a4) R₁
        (fun c => (a3 pool subset_rfl c).trans_le (hT c))
        (fun c => (a3 _ (Finset.subset_univ _) c).trans_le (hT₀ c))
        (fun i hi => (a2 i).trans_le (hM i hi)) (fun i hi hiK => (h2 i hi hiK).trans_eq (a2 i).symm)
        (by simpa only [a2] using hW) rfl
      exact ⟨R₂, fun i hi => (b1 i hi).trans (a1 i hi), fun i => (b2 i).trans (a2 i),
        fun Z hZ c => (b3 Z hZ c).trans (a3 Z hZ c), b4⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
