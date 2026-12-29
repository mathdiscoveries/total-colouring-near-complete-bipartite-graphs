/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingCount
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Matching

/-! # Distinguishing colourings: colouring row by row

For a small side `A` the edges are coloured one vertex of `A` after the other. In every row one of
many pairwise disjoint perfect matchings between the neighbours and the colours is chosen, so that a
potential that measures how much the sets seen on `B` overlap grows slowly. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

/-- Pairwise different finite sets of prescribed sizes. -/
theorem exists_distinct_sets {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (d : I → ℕ)
    (h : ∀ j, (Finset.univ.filter fun i => d i = j).card ≤ k.choose j) :
    ∃ Q : I → Finset (Fin k), (∀ i, (Q i).card = d i) ∧ Injective Q := by
  classical
  have h1 : ∀ j, Nonempty ({i // d i = j} ↪ {s : Finset (Fin k) // s.card = j}) := by
    intro j
    refine Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]
    exact h j
  let e := fun j => (h1 j).some
  refine ⟨fun i => (e (d i) ⟨i, rfl⟩).1, fun i => (e (d i) ⟨i, rfl⟩).2, ?_⟩
  intro i i' hi
  have hd : d i = d i' := by
    rw [← (e (d i) ⟨i, rfl⟩).2, ← (e (d i') ⟨i', rfl⟩).2]
    exact congrArg Finset.card hi
  have key : ∀ j (hj : d i = j) (hj' : d i' = j), (e j ⟨i, hj⟩).1 = (e j ⟨i', hj'⟩).1 → i = i' :=
    fun j hj hj' h => congrArg Subtype.val ((e j).injective (Subtype.ext h))
  refine key (d i') hd rfl ?_
  rw [← show (e (d i') ⟨i', rfl⟩).1 = _ from rfl, ← show _ = (e (d i') ⟨i', rfl⟩).1 from hi]
  have : ∀ j (hj : d i = j), (e j ⟨i, hj⟩).1 = (e (d i) ⟨i, rfl⟩).1 := by
    rintro j rfl; rfl
  exact this _ hd

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

omit [Fintype K] in
/-- Many pairwise disjoint perfect matchings between the neighbours `X` and the colours `Y` that
avoid the colours `S y` seen before. -/
theorem exists_disjoint_matchings [Nonempty K] (X : Finset β) (Y : Finset K)
    (hXY : X.card = Y.card) (S : β → Finset K) (i : ℕ) (h1 : ∀ y, (S y).card ≤ i)
    (h2 : ∀ c, (Finset.univ.filter fun y => c ∈ S y).card ≤ i) (r : ℕ)
    (hr : 2 * (i + r) ≤ X.card + 2) :
    ∃ e : Fin r → β → K, (∀ t, Set.BijOn (e t) X Y) ∧ (∀ t, ∀ y ∈ X, e t y ∉ S y) ∧
      ∀ t t', t ≠ t' → ∀ y ∈ X, e t y ≠ e t' y := by
  induction r with
  | zero => exact ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  | succ r ih =>
    obtain ⟨e, e1, e2, e3⟩ := ih (by omega)
    obtain ⟨g, hg⟩ := exists_equiv_of_dense (X := X) (Y := Y)
      (fun y c => c ∉ S y ∧ ∀ t, e t y ≠ c) hXY (by
        intro y hy
        have : (Y.filter fun c => ¬ (c ∉ S y ∧ ∀ t, e t y ≠ c)) ⊆
            S y ∪ Finset.univ.image fun t => e t y := by
          intro c hc
          have := (Finset.mem_filter.1 hc).2
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          by_contra hn
          push Not at hn
          exact this ⟨hn.1, hn.2⟩
        have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h4 : (Finset.univ.image fun t => e t y).card ≤ r :=
          Finset.card_image_le.trans (by simp)
        have := h1 y
        omega) (by
        intro c hc
        have : (X.filter fun y => ¬ (c ∉ S y ∧ ∀ t, e t y ≠ c)) ⊆
            (Finset.univ.filter fun y => c ∈ S y) ∪
              Finset.univ.biUnion fun t => X.filter fun y => e t y = c := by
          intro y hy
          have h3 := Finset.mem_filter.1 hy
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter]
          by_contra hn
          push Not at hn
          exact h3.2 ⟨hn.1, fun t => hn.2 t h3.1⟩
        have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h4 : (Finset.univ.biUnion fun t => X.filter fun y => e t y = c).card ≤ r := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
          refine Finset.card_le_one.2 fun y hy y' hy' => ?_
          have k1 := Finset.mem_filter.1 hy
          have k2 := Finset.mem_filter.1 hy'
          exact (e1 t).injOn k1.1 k2.1 (k1.2.trans k2.2.symm)
        have := h2 c
        omega)
    let g' : β → K := fun y => if h : y ∈ X then g ⟨y, h⟩ else Classical.arbitrary K
    have hg' : ∀ y (h : y ∈ X), g' y = g ⟨y, h⟩ := fun y h => dite_eq_left h
    refine ⟨Fin.snoc e g', ?_, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · rw [Fin.snoc_last]
        refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun c hc => ?_⟩
        · rw [hg' y hy]; exact (g ⟨y, hy⟩).2
        · rw [hg' y hy, hg' y' hy'] at h
          exact congrArg Subtype.val (g.injective (Subtype.ext h))
        · refine ⟨(g.symm ⟨c, hc⟩).1, (g.symm ⟨c, hc⟩).2, ?_⟩
          rw [hg' _ (g.symm ⟨c, hc⟩).2]
          simp
      · rw [Fin.snoc_castSucc]; exact e1 t
    · intro t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · rw [Fin.snoc_last]
        intro y hy
        rw [hg' y hy]
        exact (hg ⟨y, hy⟩).1
      · rw [Fin.snoc_castSucc]; exact e2 t
    · intro t t'
      refine Fin.lastCases ?_ (fun t => ?_) t <;> refine Fin.lastCases ?_ (fun t' => ?_) t'
      · exact fun h => absurd rfl h
      · intro _ y hy
        rw [Fin.snoc_last, Fin.snoc_castSucc, hg' y hy]
        exact ((hg ⟨y, hy⟩).2 t').symm
      · intro _ y hy
        rw [Fin.snoc_last, Fin.snoc_castSucc, hg' y hy]
        exact (hg ⟨y, hy⟩).2 t
      · intro h y hy
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact e3 t t' (fun h' => h (h' ▸ rfl)) y hy

/-- The potential: every ordered pair of different elements of `B` whose sets overlap in `w` colours
contributes `2 ^ w`. -/
def potential (S : β → Finset K) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset β).offDiag, 2 ^ (S p.1 ∩ S p.2).card

/-- The sets after one more row in which `y ∈ X` gets the colour `e y`. -/
def extend (X : Finset β) (S : β → Finset K) (e : β → K) (y : β) : Finset K :=
  if y ∈ X then insert (e y) (S y) else S y

omit [Fintype β] [Fintype K] in
theorem card_extend_inter_le (X : Finset β) (S : β → Finset K) (e : β → K)
    (he : Set.InjOn e X) {y y' : β} (hy : y ≠ y') :
    (extend X S e y ∩ extend X S e y').card ≤ (S y ∩ S y').card +
      ((if y ∈ X ∧ e y ∈ S y' then 1 else 0) + if y' ∈ X ∧ e y' ∈ S y then 1 else 0) := by
  have hsub : extend X S e y ∩ extend X S e y' ⊆ (S y ∩ S y') ∪
      ((if y ∈ X ∧ e y ∈ S y' then {e y} else ∅) ∪ if y' ∈ X ∧ e y' ∈ S y then {e y'} else ∅) := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hc
    have k1 : c ∈ S y ∨ y ∈ X ∧ c = e y := by
      unfold extend at h1
      split_ifs at h1 with h
      · exact (Finset.mem_insert.1 h1).symm.imp id fun h' => ⟨h, h'⟩
      · exact Or.inl h1
    have k2 : c ∈ S y' ∨ y' ∈ X ∧ c = e y' := by
      unfold extend at h2
      split_ifs at h2 with h
      · exact (Finset.mem_insert.1 h2).symm.imp id fun h' => ⟨h, h'⟩
      · exact Or.inl h2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter]
    rcases k1 with k1 | ⟨k1, rfl⟩ <;> rcases k2 with k2 | ⟨k2, k3⟩
    · exact Or.inl ⟨k1, k2⟩
    · subst k3
      exact Or.inr (Or.inr (by rw [ite_eq_left ⟨k2, k1⟩]; exact Finset.mem_singleton_self _))
    · exact Or.inr (Or.inl (by rw [ite_eq_left ⟨k1, k2⟩]; exact Finset.mem_singleton_self _))
    · exact absurd (he k1 k2 k3) hy
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ((Finset.card_union_le _ _).trans ?_) _
  refine Nat.add_le_add ?_ ?_ <;> split_ifs <;> simp

omit [Fintype K] in
/-- Averaging over disjoint matchings: for one of them the potential grows by a factor of at most
`1 + 3 i / r`. -/
theorem exists_small_potential (X : Finset β) (S : β → Finset K) (i : ℕ)
    (h1 : ∀ y, (S y).card ≤ i) {r : ℕ} (hr : 0 < r) (e : Fin r → β → K)
    (e1 : ∀ t, Set.InjOn (e t) X) (e3 : ∀ t t', t ≠ t' → ∀ y ∈ X, e t y ≠ e t' y) :
    ∃ t, r * potential (extend X S (e t)) ≤ (r + 3 * i) * potential S := by
  have hhit : ∀ y y', ∑ t, (if y ∈ X ∧ e t y ∈ S y' then 1 else 0) ≤ i := by
    intro y y'
    rw [← Finset.card_filter]
    refine le_trans (Finset.card_le_card_of_injOn (fun t => e t y) ?_ ?_) (h1 y')
    · intro t ht
      exact (Finset.mem_filter.1 ht).2.2
    · intro t ht t' _ h
      by_contra hne
      exact e3 t t' hne y (Finset.mem_filter.1 ht).2.1 h
  have hpow : ∀ (y y' : β) (t : Fin r), y ≠ y' →
      2 * 2 ^ (extend X S (e t) y ∩ extend X S (e t) y').card ≤ 2 ^ (S y ∩ S y').card *
        (2 + 3 * ((if y ∈ X ∧ e t y ∈ S y' then 1 else 0) +
          if y' ∈ X ∧ e t y' ∈ S y then 1 else 0)) := by
    intro y y' t hy
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) (card_extend_inter_le X S (e t) (e1 t) hy)
    rw [pow_add] at h
    have h' : ∀ u v : ℕ, u ≤ 1 → v ≤ 1 → 2 * 2 ^ (u + v) ≤ 2 + 3 * (u + v) := by
      intro u v hu hv
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with rfl | rfl <;> norm_num
    calc _ ≤ 2 * _ := Nat.mul_le_mul_left 2 h
      _ = _ * (2 * _) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h' _ _ (by split_ifs <;> omega) (by split_ifs <;> omega))
  have hsum : ∑ t, 2 * potential (extend X S (e t)) ≤ 2 * ((r + 3 * i) * potential S) := by
    unfold potential
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => ?_
    have hne := (Finset.mem_offDiag.1 hp).2.2
    refine (Finset.sum_le_sum fun t _ => hpow p.1 p.2 t hne).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have k1 := hhit p.1 p.2
    have k2 := hhit p.2 p.1
    have k3 : ∑ _t : Fin r, 2 = 2 * r := by simp [mul_comm]
    rw [k3]
    calc _ ≤ 2 ^ (S p.1 ∩ S p.2).card * (2 * r + 3 * (i + i)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  by_contra hn
  push Not at hn
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h3 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin r)))
    Finset.univ_nonempty fun t _ => hn t
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  rw [← Finset.mul_sum] at h3
  have := Nat.lt_of_mul_lt_mul_left h3
  omega

omit [Fintype K] in
/-- The colouring of the edges row by row. Row `x` uses exactly the colours of `Q x`, and the
potential of the sets seen on the other side is at most `(27 / 20) ^ i * |B| ^ 2` after `i` rows. -/
theorem exists_rows {n : ℕ} [Nonempty K] (adj : Fin n → β → Prop) [∀ x y, Decidable (adj x y)]
    (Q : Fin n → Finset K) (hQ : ∀ x, (Finset.univ.filter fun y => adj x y).card = (Q x).card)
    (hn : ∀ x, 134 * n ≤ 7 * (Q x).card) (i : ℕ) (hi : i ≤ n) :
    ∃ (c : Fin n → β → K) (S : β → Finset K),
      (∀ x : Fin n, x.val < i → Set.BijOn (c x) {y | adj x y} (Q x)) ∧
      (∀ x x' : Fin n, x.val < i → x'.val < i → ∀ y, adj x y → adj x' y → x ≠ x' →
        c x y ≠ c x' y) ∧
      (∀ y k, k ∈ S y ↔ ∃ x : Fin n, x.val < i ∧ adj x y ∧ c x y = k) ∧
      20 ^ i * potential S ≤ 27 ^ i * Fintype.card β ^ 2 := by
  induction i with
  | zero =>
    refine ⟨fun _ _ => Classical.arbitrary K, fun _ => ∅, by simp, by simp, by simp, ?_⟩
    simp only [potential, pow_zero, one_mul, Finset.empty_inter, Finset.card_empty,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card, Finset.card_univ]
    rw [sq]
    exact Nat.sub_le _ _
  | succ i ih =>
    obtain ⟨c, S, h1, h2, h3, h4⟩ := ih (by omega)
    let x₀ : Fin n := ⟨i, hi⟩
    let X := Finset.univ.filter fun y => adj x₀ y
    have hX : ∀ y, y ∈ X ↔ adj x₀ y := fun y => by simp [X]
    have hm := hn x₀
    have hci : (Finset.univ.filter fun x : Fin n => x.val < i).card ≤ i := by
      refine (Finset.card_le_card_of_injOn (t := Finset.range i) Fin.val ?_
        (Fin.val_injective.injOn)).trans (by simp)
      intro x hx
      simpa using hx
    have s1 : ∀ y, (S y).card ≤ i := by
      intro y
      refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun x : Fin n =>
        x.val < i).image fun x => c x y) fun k hk => ?_) (Finset.card_image_le.trans hci)
      obtain ⟨x, hx, -, hk⟩ := (h3 y k).1 hk
      exact Finset.mem_image.2 ⟨x, by simpa using hx, hk⟩
    have s2 : ∀ k, (Finset.univ.filter fun y => k ∈ S y).card ≤ i := by
      intro k
      have hc : ∀ y, ∃ x : Fin n, k ∈ S y → x.val < i ∧ adj x y ∧ c x y = k := by
        intro y
        by_cases hk : k ∈ S y
        · obtain ⟨x, hx⟩ := (h3 y k).1 hk
          exact ⟨x, fun _ => hx⟩
        · exact ⟨x₀, fun h => absurd h hk⟩
      choose u hu using hc
      refine (Finset.card_le_card_of_injOn u ?_ ?_).trans hci
      · intro y hy
        simpa using (hu y (by simpa using hy)).1
      · intro y hy y' hy' e
        have k1 := hu y (by simpa using hy)
        have k2 := hu y' (by simpa using hy')
        rw [← e] at k2
        exact (h1 _ k1.1).injOn k1.2.1 k2.2.1 (k1.2.2.trans k2.2.2.symm)
    let r := (Q x₀).card / 2 - i
    have hr : 0 < r ∧ 2 * (i + r) ≤ (Q x₀).card ∧ 20 * (r + 3 * i) ≤ 27 * r := by
      simp only [r]; omega
    obtain ⟨e, e1, e2, e3⟩ := exists_disjoint_matchings X (Q x₀) (hQ x₀) S i s1 s2 r
      (by rw [show X.card = _ from hQ x₀]; omega)
    obtain ⟨t, ht⟩ := exists_small_potential X S i s1 hr.1 e (fun t => (e1 t).injOn) e3
    have hx : ∀ x : Fin n, x.val < i + 1 → x.val < i ∨ x = x₀ := fun x hx => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
    have hne : ∀ x : Fin n, x.val < i → x ≠ x₀ := fun x hx h => by
      rw [h] at hx; exact lt_irrefl _ hx
    refine ⟨update c x₀ (e t), extend X S (e t), ?_, ?_, ?_, ?_⟩
    · intro x hx'
      rcases hx x hx' with h | rfl
      · rw [update_of_ne (hne x h)]; exact h1 x h
      · rw [update_self]
        have := e1 t
        rwa [show (X : Set β) = {y | adj x₀ y} from Set.ext fun y => hX y] at this
    · intro x x' h h' y ha ha' hxx
      rcases hx x h with h | rfl <;> rcases hx x' h' with h' | rfl
      · rw [update_of_ne (hne x h), update_of_ne (hne x' h')]
        exact h2 x x' h h' y ha ha' hxx
      · rw [update_of_ne (hne x h), update_self]
        intro he
        exact e2 t y ((hX y).2 ha') ((h3 y _).2 ⟨x, h, ha, he⟩)
      · rw [update_of_ne (hne x' h'), update_self]
        intro he
        exact e2 t y ((hX y).2 ha) ((h3 y _).2 ⟨x', h', ha', he.symm⟩)
      · exact absurd rfl hxx
    · intro y k
      have hk : k ∈ extend X S (e t) y ↔ k ∈ S y ∨ adj x₀ y ∧ e t y = k := by
        unfold extend
        split_ifs with h
        · rw [Finset.mem_insert, or_comm, eq_comm (a := k)]
          simp [(hX y).1 h]
        · exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' => h ((hX y).2 h''.1)⟩
      rw [hk, h3]
      constructor
      · rintro (⟨x, hx, ha, hk⟩ | ⟨ha, hk⟩)
        · exact ⟨x, by omega, ha, by rwa [update_of_ne (hne x hx)]⟩
        · exact ⟨x₀, Nat.lt_succ_self i, ha, by rwa [update_self]⟩
      · rintro ⟨x, h, ha, hk⟩
        rcases hx x h with h | rfl
        · exact Or.inl ⟨x, h, ha, by rwa [update_of_ne (hne x h)] at hk⟩
        · exact Or.inr ⟨ha, by rwa [update_self] at hk⟩
    · refine Nat.le_of_mul_le_mul_left (c := r) ?_ hr.1
      calc r * (20 ^ (i + 1) * potential (extend X S (e t)))
          = 20 ^ (i + 1) * (r * potential (extend X S (e t))) := by ring
        _ ≤ 20 ^ (i + 1) * ((r + 3 * i) * potential S) := Nat.mul_le_mul_left _ ht
        _ = 20 * (r + 3 * i) * (20 ^ i * potential S) := by ring
        _ ≤ 27 * r * (27 ^ i * Fintype.card β ^ 2) := Nat.mul_le_mul hr.2.2 h4
        _ = r * (27 ^ (i + 1) * Fintype.card β ^ 2) := by ring

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
