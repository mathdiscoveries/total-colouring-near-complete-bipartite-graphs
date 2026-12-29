/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System
public import Mathlib.Data.Nat.Choose.Basic

/-! # Distinguishing colourings: the counting bound

The number `k(G)` of part (7), its lower bound, its place between `D` and `D + 2`, its value when
the sides are not nearly equal, and the exchange of the two sides. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

theorem choose_two_le {m j : ℕ} (h2 : 2 ≤ j) (hj : j + 2 ≤ m) : m.choose 2 ≤ m.choose j := by
  have key : ∀ i, 2 ≤ i → i ≤ m / 2 → m.choose 2 ≤ m.choose i := by
    intro i h2
    induction i, h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ m / 2
  · exact key j h2 h
  · rw [← Nat.choose_symm (n := m) (k := j) (by omega)]
    exact key (m - j) (by omega) (by omega)

theorem four_mul_lt_choose {m n : ℕ} (h : 100 ≤ m) (hn : n ≤ 2 * m) : 4 * n < m.choose 2 := by
  rw [Nat.choose_two_right, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 100 := ⟨m - 100, by omega⟩
  have : r + 100 - 1 = r + 99 := by omega
  rw [this]
  nlinarith

variable (G : BipGraph)

/-! ## Exchange of the sides -/

/-- `G` with the names of the two sides exchanged. -/
def flip : BipGraph := ⟨G.b, G.a, G.b_pos, G.a_pos, fun y x => G.adj x y⟩

theorem deg_flip_inl (y : Fin G.b) : (flip G).deg (Sum.inl y) = G.deg (Sum.inr y) :=
  ((flip G).deg_inl y).trans (G.deg_inr y).symm

theorem deg_flip_inr (x : Fin G.a) : (flip G).deg (Sum.inr x) = G.deg (Sum.inl x) :=
  ((flip G).deg_inr x).trans (G.deg_inl x).symm

theorem nearComplete_flip (h : G.NearComplete) : (flip G).NearComplete := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · exact (h.2 y).trans_eq (congrArg Nat.cast (deg_flip_inl G y).symm)
  · exact (h.1 x).trans_eq (congrArg Nat.cast (deg_flip_inr G x).symm)

theorem degreeCount_flip (j : ℕ) : (flip G).degreeCount j = G.degreeCount j := by
  unfold degreeCount
  refine Set.ncard_congr (fun v _ => Sum.swap v) ?_ (fun u v _ _ h => Sum.swap_leftInverse.injective h) ?_
  · rintro (y | x) h
    · exact (deg_flip_inl G y).symm.trans h
    · exact (deg_flip_inr G x).symm.trans h
  · rintro (x | y) h
    · exact ⟨Sum.inr x, (deg_flip_inr G x).trans h, rfl⟩
    · exact ⟨Sum.inl y, (deg_flip_inl G y).trans h, rfl⟩

/-- The set of the entries of a table in the row or column of a vertex. -/
def entries {C : Type} (c : Fin G.a → Fin G.b → C) : G.V → Set C
  | Sum.inl x => {k | ∃ y, G.adj x y ∧ c x y = k}
  | Sum.inr y => {k | ∃ x, G.adj x y ∧ c x y = k}

variable {G}

theorem distinguishing_of_table {k : ℕ} (c : Fin G.a → Fin G.b → Fin k)
    (hA : ∀ x y y', G.adj x y → G.adj x y' → y ≠ y' → c x y ≠ c x y')
    (hB : ∀ x x' y, G.adj x y → G.adj x' y → x ≠ x' → c x y ≠ c x' y)
    (hd : Injective (entries G c)) : HasDistinguishingColouring G.graph k := by
  refine ⟨G.edgeColouring c, isProper_edgeColouring hA hB, fun u v huv h => huv (hd ?_)⟩
  have : ∀ v, seen G.graph (G.edgeColouring c) v = entries G c v := by
    rintro (x | y)
    · exact seen_inl x
    · exact seen_inr y
  rwa [this, this] at h

theorem distinguishing_of_realises {k : ℕ} {P : G.V → Finset (Fin k)}
    (h : G.RealisesAbsences k P) (hd : Injective P) : HasDistinguishingColouring G.graph k := by
  obtain ⟨g, hg, hP⟩ := h
  refine ⟨g, hg, fun u v huv e => huv (hd ?_)⟩
  ext c
  rw [hP, hP, e]

theorem exists_realisation {k : ℕ} (h : HasDistinguishingColouring G.graph k) :
    ∃ P : G.V → Finset (Fin k), G.RealisesAbsences k P ∧ Injective P := by
  classical
  obtain ⟨g, hg, hd⟩ := h
  have hP : ∀ v c, c ∈ (Finset.univ.filter fun c => c ∉ seen G.graph g v) ↔ c ∉ seen G.graph g v :=
    fun v c => by simp
  refine ⟨fun v => Finset.univ.filter fun c => c ∉ seen G.graph g v, ⟨g, hg, hP⟩, fun u v e => ?_⟩
  by_contra huv
  refine hd u v huv (Set.ext fun c => not_iff_not.1 ?_)
  rw [← hP, ← hP]
  exact iff_of_eq (congrArg (c ∈ ·) e)

theorem card_compl_of_realises {q : ℕ} {P : G.V → Finset (Fin q)} (h : G.RealisesAbsences q P)
    (hq : 0 < q) (v : G.V) : ((P v)ᶜ).card = G.deg v := by
  classical
  obtain ⟨t, hA, hB, h1, h2⟩ := h.table hq
  rcases v with x | y
  · rw [deg_inl']
    symm
    refine Finset.card_bij (fun y _ => t x y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_compl, h1]
      exact fun hn => hn y (Finset.mem_filter.1 hy).2 rfl
    · intro y hy y' hy' e
      by_contra hne
      exact hA x y y' (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2 hne e
    · intro c hc
      rw [Finset.mem_compl, h1] at hc
      push Not at hc
      obtain ⟨y, hy, e⟩ := hc
      exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, e⟩
  · rw [deg_inr']
    symm
    refine Finset.card_bij (fun x _ => t x y) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_compl, h2]
      exact fun hn => hn x (Finset.mem_filter.1 hx).2 rfl
    · intro x hx x' hx' e
      by_contra hne
      exact hB x x' y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 hne e
    · intro c hc
      rw [Finset.mem_compl, h2] at hc
      push Not at hc
      obtain ⟨x, hx, e⟩ := hc
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, e⟩

theorem distinguishing_flip {k : ℕ} (h : HasDistinguishingColouring (flip G).graph k) :
    HasDistinguishingColouring G.graph k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨g, -, hd⟩ := h
    have := hd (Sum.inl ⟨0, G.b_pos⟩) (Sum.inr ⟨0, G.a_pos⟩) (by simp)
    exact absurd (Set.ext fun c => c.elim0) this
  obtain ⟨P, hP, hd⟩ := exists_realisation h
  obtain ⟨t, hA, hB, h1, h2⟩ := hP.table hk
  refine distinguishing_of_realises (P := fun v => P (Sum.swap v))
    (realises_of_table (fun x y => t y x) (fun x y y' h h' hne => hB y y' x h h' hne)
      (fun x x' y h h' hne => hA y x x' h h' hne) (fun x k => h2 x k) fun y k => h1 y k) ?_
  exact hd.comp Sum.swap_leftInverse.injective

/-! ## The counting bound -/

open Classical in
theorem degreeCount_eq (j : ℕ) :
    G.degreeCount j = (Finset.univ.filter fun v => G.deg v = j).card := by
  unfold degreeCount
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- The lower bound: the sets seen at the vertices of degree `j` are different `j`-sets. -/
theorem le_choose_of_distinguishing {k : ℕ} (h : HasDistinguishingColouring G.graph k) (j : ℕ) :
    G.degreeCount j ≤ k.choose j := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨g, -, hd⟩ := h
    have := hd (Sum.inl ⟨0, G.a_pos⟩) (Sum.inr ⟨0, G.b_pos⟩) (by simp)
    exact absurd (Set.ext fun c => c.elim0) this
  obtain ⟨P, hP, hd⟩ := exists_realisation h
  rw [degreeCount_eq]
  have h1 : (Finset.powersetCard j (Finset.univ : Finset (Fin k))).card = k.choose j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_le_card_of_injOn (fun v => (P v)ᶜ) ?_ fun u _ v _ e => hd (compl_injective e)
  intro v hv
  rw [Finset.mem_coe, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, (card_compl_of_realises hP hk v).trans (by simpa using hv)⟩

theorem deg_inl_le (x : Fin G.a) : G.deg (Sum.inl x) ≤ G.b := by
  have := G.compl_deg_inl x; omega

theorem deg_inr_le (y : Fin G.b) : G.deg (Sum.inr y) ≤ G.a := by
  have := G.compl_deg_inr y; omega

theorem two_le_deg (hG : G.NearComplete) (ha : 2 ≤ G.a) (hb : 2 ≤ G.b) (v : G.V) :
    2 ≤ G.deg v := by
  rcases v with x | y
  · have := G.compl_deg_inl x
    have := hG.inl x
    omega
  · have := G.compl_deg_inr y
    have := hG.inr y
    omega

theorem maxDeg_le (hab : G.a ≤ G.b) : G.maxDeg ≤ G.b := by
  obtain ⟨x | y, h⟩ := G.exists_deg_eq_maxDeg
  · exact h ▸ deg_inl_le x
  · exact h ▸ (deg_inr_le y).trans hab

theorem le_maxDeg (hG : G.NearComplete) : 99999 * G.b ≤ 100000 * G.maxDeg := by
  have h1 := G.compl_deg_inl ⟨0, G.a_pos⟩
  have h2 := hG.inl ⟨0, G.a_pos⟩
  have h3 := G.deg_le_maxDeg (Sum.inl ⟨0, G.a_pos⟩)
  omega

theorem degreeCount_le (j : ℕ) : G.degreeCount j ≤ G.a + G.b := by
  classical
  rw [degreeCount_eq]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem degreeCount_eq_zero {j : ℕ} (h : ∀ v, G.deg v ≠ j) : G.degreeCount j = 0 := by
  classical
  rw [degreeCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ => h v

/-- The counts of the degrees `2 ≤ j ≤ m - 2` never matter for `m ≥ D`. -/
theorem count_le (hG : G.NearComplete) (ha : 2 ≤ G.a) (hab : G.a ≤ G.b) (hN : 1000 ≤ G.b) {m : ℕ}
    (hm : G.maxDeg ≤ m) {j : ℕ} (hj : j + 2 ≤ m) : G.degreeCount j ≤ m.choose j := by
  by_cases h2 : 2 ≤ j
  · refine (degreeCount_le j).trans (le_trans ?_ (choose_two_le h2 hj))
    have h1 := le_maxDeg hG
    have := four_mul_lt_choose (m := m) (n := G.b) (by omega) (by omega)
    omega
  · rw [degreeCount_eq_zero fun v => ?_]
    · exact Nat.zero_le _
    · have := two_le_deg hG ha (by omega) v
      omega

theorem count_le_of_lt {m j : ℕ} (hm : G.maxDeg ≤ m) (hj : m < j) :
    G.degreeCount j ≤ m.choose j := by
  rw [degreeCount_eq_zero fun v => ?_]
  · exact Nat.zero_le _
  · have := G.deg_le_maxDeg v
    omega

theorem one_le_degreeCount : 1 ≤ G.degreeCount G.maxDeg := by
  classical
  obtain ⟨v, hv⟩ := G.exists_deg_eq_maxDeg
  rw [degreeCount_eq, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)

theorem maxDeg_le_of_counts {m : ℕ} (h : ∀ j, G.degreeCount j ≤ m.choose j) : G.maxDeg ≤ m := by
  by_contra hlt
  have h1 := h G.maxDeg
  rw [Nat.choose_eq_zero_of_lt (by omega)] at h1
  have := one_le_degreeCount (G := G)
  omega

/-- `k(G)` exists and `D ≤ k(G) ≤ D + 2`. -/
theorem exists_countingBound (hG : G.NearComplete) (ha : 2 ≤ G.a) (hab : G.a ≤ G.b)
    (hN : 1000 ≤ G.b) : ∃ k, G.IsCountingBound k ∧ G.maxDeg ≤ k ∧ k ≤ G.maxDeg + 2 := by
  classical
  have h : ∀ j, G.degreeCount j ≤ (G.maxDeg + 2).choose j := by
    intro j
    by_cases hj : j ≤ G.maxDeg
    · exact count_le hG ha hab hN (by omega) (by omega)
    · rw [degreeCount_eq_zero fun v => ?_]
      · exact Nat.zero_le _
      · have := G.deg_le_maxDeg v
        omega
  have hex : ∃ k : ℕ, ∀ j, G.degreeCount j ≤ k.choose j := ⟨_, h⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩,
    maxDeg_le_of_counts (Nat.find_spec hex), Nat.find_min' hex h⟩

/-- The value of `k(G)` when `|A| < 0.995 |B|`. -/
theorem countingBound_eq (hG : G.NearComplete) (ha : 2 ≤ G.a) (hab : 1000 * G.a < 995 * G.b)
    (hN : 1000 ≤ G.b) {k : ℕ} (hk : G.IsCountingBound k) :
    (G.degreeCount G.maxDeg = 1 → k = G.maxDeg) ∧
      (G.degreeCount G.maxDeg ≠ 1 → k = G.maxDeg + 1) := by
  classical
  have h1 := le_maxDeg hG
  have hle := maxDeg_le_of_counts hk.1
  -- the degrees `D` and `D - 1` occur only on `A`
  have key : ∀ j, G.maxDeg ≤ j + 1 → G.degreeCount j ≤ G.a := by
    intro j hj
    rw [degreeCount_eq]
    calc _ ≤ (Finset.univ.map (Embedding.inl : Fin G.a ↪ G.V)).card := by
          refine Finset.card_le_card fun v hv => ?_
          rcases v with x | y
          · simp
          · have h2 := (Finset.mem_filter.1 hv).2
            have h3 := deg_inr_le y
            omega
      _ = G.a := by simp
  have e1 : ∀ m, 1 ≤ m → m.choose (m - 1) = m := fun m hm => by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp
  constructor
  · intro h
    refine le_antisymm (hk.2 fun j => ?_) hle
    by_cases hj : j + 2 ≤ G.maxDeg
    · exact count_le hG ha (by omega) hN le_rfl hj
    by_cases hj1 : j = G.maxDeg
    · subst hj1
      rw [h, Nat.choose_self]
    by_cases hj2 : j + 1 = G.maxDeg
    · have h3 := key j (by omega)
      have h4 := e1 G.maxDeg (by omega)
      rw [show G.maxDeg - 1 = j by omega] at h4
      omega
    · exact count_le_of_lt le_rfl (by omega)
  · intro h
    refine le_antisymm (hk.2 fun j => ?_) ?_
    · by_cases hj : j + 2 ≤ G.maxDeg + 1
      · exact count_le hG ha (by omega) hN (by omega) hj
      by_cases hj1 : j = G.maxDeg
      · subst hj1
        have h3 := key G.maxDeg (by omega)
        have h4 := e1 (G.maxDeg + 1) (by omega)
        rw [Nat.add_sub_cancel] at h4
        omega
      · rw [degreeCount_eq_zero fun v => ?_]
        · exact Nat.zero_le _
        · have := G.deg_le_maxDeg v
          omega
    · rcases Nat.lt_or_ge G.maxDeg k with h2 | h2
      · exact h2
      · have h3 := hk.1 G.maxDeg
        rw [show k = G.maxDeg by omega, Nat.choose_self] at h3
        have := one_le_degreeCount (G := G)
        omega

/-- The case `|A| = 1`, in which `G` is a star. -/
theorem star (hG : G.NearComplete) (ha : G.a = 1) (hb : 2 ≤ G.b) :
    G.IsCountingBound G.b ∧ HasDistinguishingColouring G.graph G.b := by
  classical
  have h0 : ∀ x y, G.adj x y := by
    intro x y
    by_contra h
    have h1 := hG.inr y
    have h2 := G.compl_deg_inr' y
    have h3 : 0 < (Finset.univ.filter fun x => ¬ G.adj x y).card :=
      Finset.card_pos.2 ⟨x, by simpa using h⟩
    omega
  have hx : ∀ x x' : Fin G.a, x = x' := fun x x' => Fin.ext (by omega)
  have hd : HasDistinguishingColouring G.graph G.b := by
    refine distinguishing_of_table (fun _ y => y) (fun _ _ _ _ _ h => h)
      (fun x x' _ _ _ h => absurd (hx x x') h) ?_
    have hA : ∀ x, entries G (fun _ y => y) (Sum.inl x) = Set.univ := fun x =>
      Set.eq_univ_of_forall fun y => ⟨y, h0 x y, rfl⟩
    have hB : ∀ y, entries G (fun _ y => y) (Sum.inr y) = {y} := fun y => by
      ext k
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨0, G.a_pos⟩, h0 _ _, rfl⟩
    have hne : ∀ y : Fin G.b, (Set.univ : Set (Fin G.b)) ≠ {y} := by
      intro y h
      have h1 : (⟨0, by omega⟩ : Fin G.b) ∈ ({y} : Set _) := h ▸ Set.mem_univ _
      have h2 : (⟨1, by omega⟩ : Fin G.b) ∈ ({y} : Set _) := h ▸ Set.mem_univ _
      have := congrArg Fin.val (h1.trans (Eq.symm h2))
      simp at this
    rintro (x | y) (x' | y') h
    · rw [hx x x']
    · rw [hA, hB] at h; exact absurd h (hne _)
    · rw [hA, hB] at h; exact absurd h.symm (hne _)
    · rw [hB, hB] at h; rw [Set.singleton_injective h]
  refine ⟨⟨le_choose_of_distinguishing hd, fun m hm => ?_⟩, hd⟩
  have h1 := maxDeg_le_of_counts hm
  have h2 := G.deg_le_maxDeg (Sum.inl ⟨0, G.a_pos⟩)
  have h3 := G.compl_deg_inl ⟨0, G.a_pos⟩
  have h4 := G.compl_deg_inl' ⟨0, G.a_pos⟩
  rw [Finset.filter_false_of_mem fun y _ h => h (h0 _ y), Finset.card_empty] at h4
  omega

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
