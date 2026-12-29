/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingCount
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingDeal
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingSwap

/-! # Distinguishing colourings: nearly equal sides

The case `0.995 |B| ≤ |A| ≤ |B|` of part (7). Pairwise different sets of absent colours of the right
sizes are found with the swap lemma, and the palette theorem realises them. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

section Sizes
variable {n : ℕ} (p : Fin n → ℕ)

/-- The rows of size one. -/
def ones : Finset (Fin n) := Finset.univ.filter fun i => p i = 1

/-- The rows of size at least two. -/
def big : Finset (Fin n) := Finset.univ.filter fun i => 2 ≤ p i

/-- The size of a large row, and `0` for the other rows. -/
def bigSize (i : Fin n) : ℕ := if 2 ≤ p i then p i else 0

theorem sum_sizes : ∑ i, p i = (∑ i, bigSize p i) + (ones p).card := by
  unfold ones
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bigSize
  split_ifs <;> omega

theorem card_le_sizes : 2 * n ≤ (∑ i, bigSize p i) + 2 * (ones p).card +
    2 * (Finset.univ.filter fun i => p i = 0).card := by
  unfold ones
  have : 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
  rw [this, Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold bigSize
  split_ifs <;> omega

theorem sum_big (f : Fin n → ℕ) (hf : ∀ i, f i = bigSize p i) :
    ∑ i ∈ big p, f i = ∑ i, bigSize p i := by
  rw [Finset.sum_congr rfl fun i _ => hf i]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  unfold bigSize
  exact ite_eq_right fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem sum_bigSize_le {M : ℕ} (hM : ∀ i, p i ≤ M) : ∑ i, bigSize p i ≤ n * M := by
  have := Finset.sum_le_card_nsmul Finset.univ (bigSize p) M fun i _ => by
    unfold bigSize; split_ifs; exacts [hM i, Nat.zero_le _]
  simpa using this

end Sizes

/-- The size estimate for applying the swap lemma to the large rows on `B`. -/
theorem swap_bound {S M T T₀ t k : ℕ} (ht : t * k ≤ S) (hT₀ : T₀ ≤ 2 * t + 7)
    (hT : T ≤ t + 3) (hM : t ≤ 2 * M) (hS : 40 * k ≤ 100 * S) (hMk : 100000 ≤ k)
    (hMk' : 190 * M ≤ k) : 2 * M * T + 2 * T₀ * T < S := by
  have h1 : 2 * M * T + 2 * T₀ * T ≤ (10 * M + 14) * (t + 3) := by
    calc 2 * M * T + 2 * T₀ * T = (2 * M + 2 * T₀) * T := by ring
      _ ≤ (10 * M + 14) * (t + 3) := Nat.mul_le_mul (by omega) hT
  have h2 : 19 * (10 * M + 14) ≤ k + 266 := by omega
  have h3 : 19 * ((10 * M + 14) * (t + 3)) ≤ (k + 266) * (t + 3) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have h4 : (k + 266) * (t + 3) = t * k + 3 * k + 266 * t + 798 := by ring
  have h5 : 100000 * t ≤ t * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hMk
  omega

variable {G : BipGraph}

/-- The case `0.995 |B| ≤ |A| ≤ |B|`. -/
theorem near {n₀ : ℕ} (hP : PaletteBound n₀) (hN₀ : n₀ ≤ G.N) (hG : G.NearComplete)
    (hab : G.a ≤ G.b) (hab' : 995 * G.b ≤ 1000 * G.a) (hN : 10 ^ 12 ≤ G.b)
    {k : ℕ} (hk : G.IsCountingBound k) (hk2 : k ≤ G.maxDeg + 2) :
    HasDistinguishingColouring G.graph k := by
  classical
  have hD := maxDeg_le_of_counts hk.1
  have hD1 := le_maxDeg hG
  have hD2 := maxDeg_le (G := G) hab
  have hk0 : 0 < k := by omega
  have hdeg := fun v => (G.deg_le_maxDeg v).trans hD
  -- the sizes of the absent sets
  let pA : Fin G.a → ℕ := fun x => k - G.deg (Sum.inl x)
  let pB : Fin G.b → ℕ := fun y => k - G.deg (Sum.inr y)
  let MA := G.b / 100000 + 2
  let MB := G.b / 199
  have hpA : ∀ x, pA x ≤ MA := fun x => by
    have := G.compl_deg_inl x
    have := hG.inl x
    simp only [pA, MA]; omega
  have hpB : ∀ y, pB y ≤ MB := fun y => by
    have := G.compl_deg_inr y
    have := hG.inr y
    simp only [pB, MB]; omega
  -- few vertices have at most one absent colour
  have hsplit : ∀ j, G.degreeCount j = (Finset.univ.filter fun x => G.deg (Sum.inl x) = j).card +
      (Finset.univ.filter fun y => G.deg (Sum.inr y) = j).card := fun j => by
    rw [degreeCount_eq, Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter,
      ← Finset.card_filter]
  have hone : (ones pA).card + (ones pB).card ≤ k := by
    have h1 := hk.1 (k - 1)
    rw [show k.choose (k - 1) = k by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      simp, hsplit] at h1
    refine le_trans (Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)) h1
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [pA] at this; omega
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [pB] at this; omega
  have hzero0 := hk.1 k
  rw [Nat.choose_self, degreeCount_eq] at hzero0
  have hzero : (Finset.univ.filter fun x => pA x = 0).card +
      (Finset.univ.filter fun x => pB x = 0).card ≤ 1 := by
    rw [← degreeCount_eq, hsplit] at hzero0
    refine le_trans (Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)) hzero0
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      have := hdeg (Sum.inl x)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [pA] at *; omega
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      have := hdeg (Sum.inr x)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [pB] at *; omega
  -- the totals
  set SA := ∑ x, bigSize pA x with hSA
  set SB := ∑ y, bigSize pB y with hSB
  set xA := (ones pA).card with hxA
  set xB := (ones pB).card with hxB
  obtain ⟨w, hw⟩ : ∃ w, G.b = G.a + w := ⟨G.b - G.a, by omega⟩
  have htot : SB + xB = SA + xA + k * w := by
    have h1 : ∑ x, pA x + G.edgeCount = G.a * k := by
      rw [G.edgeCount_eq_sum_A, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hdeg (Sum.inl x))]
      simp
    have h2 : ∑ y, pB y + G.edgeCount = G.b * k := by
      rw [G.edgeCount_eq_sum_B, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hdeg (Sum.inr x))]
      simp
    rw [sum_sizes] at h1 h2
    have h3 : G.b * k = G.a * k + k * w := by rw [hw, add_mul, mul_comm w]
    omega
  have hzA := card_le_sizes pA
  have hzB := card_le_sizes pB
  rw [← hSA, ← hxA] at hzA
  rw [← hSB, ← hxB] at hzB
  have hkw : w = 0 ∨ k * 1 ≤ k * w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.mul_le_mul_left _ h)
  have hSBl : 90 * G.b ≤ 100 * SB := by omega
  have hSAl : w = 0 → xB ≤ SA := fun h => by subst h; omega
  have hSAu : SA ≤ G.a * MA := sum_bigSize_le pA hpA
  have hSBu : SB ≤ G.b * MB := sum_bigSize_le pB hpB
  -- the large rows on `A`
  have hbA : ∀ x, bigSize pA x ≤ k := fun x => by
    have := hpA x
    unfold bigSize; simp only [MA] at this; split_ifs <;> omega
  obtain ⟨R₀, h01, h02⟩ := exists_offset_deal hk0 0 (bigSize pA) hbA
  simp only [dealt_zero, ← hSA] at h02
  have h2A : ∀ x ∈ big pA, (R₀ x).card = pA x ∧ 2 ≤ pA x := fun x hx => by
    have h := (Finset.mem_filter.1 hx).2
    exact ⟨(h01 x).trans (ite_eq_left h), h⟩
  obtain ⟨RA, hA1, hA2, hA3⟩ : ∃ RA : Fin G.a → Finset (Fin k), (∀ x, (RA x).card = bigSize pA x) ∧
      (∀ c, (Finset.univ.filter fun x => c ∈ RA x).card = SA / k + if c.val < SA % k then 1 else 0) ∧
      ∀ x ∈ big pA, ∀ x' ∈ big pA, RA x = RA x' → x = x' := by
    by_cases hS : k ≤ SA
    · obtain ⟨R, r1, r2, r3, r4⟩ := exists_swapped R₀ (big pA) (big pA) (T := SA / k + 1)
        (T₀ := SA / k + 1) (M := MA)
        (fun c => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (by rw [h02]; split_ifs <;> omega))
        (fun c => by rw [h02]; split_ifs <;> omega)
        (fun x hx => (h2A x hx).1.trans_le (hpA x)) (fun x hx _ => by rw [(h2A x hx).1]; exact (h2A x hx).2)
        (by
          rw [sum_big pA _ h01, ← hSA]
          have h1 : SA / k * k ≤ SA := Nat.div_mul_le_self _ _
          have h2 : SA / k ≤ 2 * MA := by
            refine Nat.div_le_of_le_mul (hSAu.trans ?_)
            calc G.a * MA ≤ (2 * k) * MA := Nat.mul_le_mul_right _ (by omega)
              _ = _ := by ring
          have h3 : 1 ≤ SA / k := (Nat.one_le_div_iff hk0).2 hS
          set t := SA / k
          calc 2 * MA * (t + 1) + 2 * (t + 1) * (t + 1) = (2 * MA + 2 * (t + 1)) * (t + 1) := by ring
            _ ≤ (6 * MA + 2) * (2 * t) := Nat.mul_le_mul (by omega) (by omega)
            _ = (12 * MA + 4) * t := by ring
            _ < k * t := Nat.mul_lt_mul_of_pos_right (by simp only [MA]; omega) h3
            _ ≤ SA := by rw [mul_comm]; exact h1)
      refine ⟨R, fun x => (r2 x).trans (h01 x), fun c => (r3 _ (Finset.subset_univ _) c).trans (h02 c),
        fun x hx x' hx' h => ?_⟩
      by_contra hne
      exact r4 x hx hx x' hx' hne h
    · refine ⟨R₀, h01, h02, fun x hx x' hx' h => ?_⟩
      by_contra hne
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by have := h2A x hx; omega : 0 < (R₀ x).card)
      have h3 := h02 c
      rw [Nat.div_eq_of_lt (by omega)] at h3
      have h4 : 1 < (Finset.univ.filter fun x => c ∈ R₀ x).card :=
        Finset.one_lt_card.2 ⟨x, by simpa using hc, x', by simpa using h ▸ hc, hne⟩
      split_ifs at h3 <;> omega
  -- the singletons
  obtain ⟨sB, sB1, sB2, sB3, sB4⟩ := exists_singletons (ones pB) (m := k) (o := 0) (by omega)
  obtain ⟨sA, sA1, sA2, sA3, sA4⟩ := exists_singletons (ones pA) (m := k) (o := xB) (by omega)
  simp only [← hxA, ← hxB, zero_add] at sA3 sA4 sB3 sB4
  -- the large rows on `B`
  have hSBdiv : SA / k + w ≤ SB / k + 1 := by
    have h1 : SA + k * w ≤ SB + k * 1 := by omega
    have h2 := Nat.div_le_div_right (c := k) h1
    rwa [Nat.add_mul_div_left _ _ hk0, Nat.add_mul_div_left _ _ hk0] at h2
  let β : Fin k → ℕ := fun c => (SA / k + if c.val < SA % k then 1 else 0) + w +
    (if xB ≤ c.val ∧ c.val < xB + xA then 1 else 0) - if 0 ≤ c.val ∧ c.val < xB then 1 else 0
  have hβ : ∀ c, β c + (if 0 ≤ c.val ∧ c.val < xB then 1 else 0) =
      (SA / k + if c.val < SA % k then 1 else 0) + w +
        if xB ≤ c.val ∧ c.val < xB + xA then 1 else 0 := by
    intro c
    refine Nat.sub_add_cancel ?_
    by_cases hc : 0 ≤ c.val ∧ c.val < xB
    · rw [ite_eq_left hc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      rcases Nat.eq_zero_or_pos w with h3 | h3
      · have h4 := hSAl h3
        rcases Nat.eq_zero_or_pos (SA / k) with h5 | h5
        · have h6 := Nat.div_add_mod SA k
          rw [h5, mul_zero, zero_add] at h6
          rw [h6, ite_eq_left (by omega)]
          exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
        · exact (show 1 ≤ SA / k from h5).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · exact Nat.le_trans h3 (Nat.le_add_left _ _)
    · rw [ite_eq_right hc]
      exact Nat.zero_le _
  have hsumβ : ∑ y, bigSize pB y = ∑ c, β c := by
    have h1 := Finset.sum_congr rfl fun c (_ : c ∈ (Finset.univ : Finset (Fin k))) => hβ c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    rw [← Finset.sum_congr rfl fun c _ => sB4 c, ← Finset.sum_congr rfl fun c _ => sA4 c,
      ← Finset.sum_congr rfl fun c _ => hA2 c, ← sum_card_eq_sum_count, ← sum_card_eq_sum_count,
      ← sum_card_eq_sum_count] at h1
    simp only [sA1, sB1, hA1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    rw [← hSA, ← hxA, ← hxB] at h1
    rw [← hSB]
    omega
  have hβT : ∀ c, β c ≤ SB / k + 3 := fun c => by
    have := hβ c
    split_ifs at this <;> omega
  have htk : SB / k * k ≤ SB := Nat.div_mul_le_self _ _
  have htM : SB / k ≤ 2 * MB := by
    refine Nat.div_le_of_le_mul (hSBu.trans ?_)
    calc G.b * MB ≤ (2 * k) * MB := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hMBk : 190 * MB ≤ k := by simp only [MB]; omega
  obtain ⟨RB, hB1, hB2⟩ := exists_matrix_dense (bigSize pB) β (M := MB) (T := SB / k + 3)
    (fun y => by unfold bigSize; split_ifs; exacts [hpB y, Nat.zero_le _]) hβT hsumβ (by
      rw [← hSB]
      have h1 : 190 * (MB * (SB / k + 3)) ≤ k * (SB / k + 3) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hMBk
      have h2 : k * (SB / k + 3) = SB / k * k + 3 * k := by ring
      omega)
  -- all rows together
  let R₁ : G.V → Finset (Fin k) := Sum.elim (fun x => RA x ∪ sA x) fun y => RB y ∪ sB y
  have hdisA : ∀ x, RA x = ∅ ∨ sA x = ∅ := fun x => by
    by_cases h : 2 ≤ pA x
    · refine Or.inr (Finset.card_eq_zero.1 ((sA1 x).trans (ite_eq_right fun h' => ?_)))
      have := (Finset.mem_filter.1 h').2
      omega
    · exact Or.inl (Finset.card_eq_zero.1 ((hA1 x).trans (ite_eq_right h)))
  have hdisB : ∀ x, RB x = ∅ ∨ sB x = ∅ := fun x => by
    by_cases h : 2 ≤ pB x
    · refine Or.inr (Finset.card_eq_zero.1 ((sB1 x).trans (ite_eq_right fun h' => ?_)))
      have := (Finset.mem_filter.1 h').2
      omega
    · exact Or.inl (Finset.card_eq_zero.1 ((hB1 x).trans (ite_eq_right h)))
  have hcard : ∀ v, (R₁ v).card = k - G.deg v := by
    have key : ∀ {n : ℕ} (p : Fin n → ℕ) (R s : Fin n → Finset (Fin k))
        (_ : ∀ x, (R x).card = bigSize p x) (_ : ∀ x, (s x).card = if x ∈ ones p then 1 else 0)
        (_ : ∀ x, R x = ∅ ∨ s x = ∅) (x), (R x ∪ s x).card = p x := by
      intro n p R s h1 h2 h3 x
      rw [Finset.card_union_of_disjoint, h1, h2]
      · unfold bigSize ones
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      · rcases h3 x with h | h <;> simp [h]
    rintro (x | y)
    · exact key pA RA sA hA1 sA1 hdisA x
    · exact key pB RB sB hB1 sB1 hdisB y
  have hcolA : ∀ c, (Finset.univ.filter fun x => c ∈ R₁ (Sum.inl x)).card =
      (SA / k + if c.val < SA % k then 1 else 0) +
        if xB ≤ c.val ∧ c.val < xB + xA then 1 else 0 := fun c => by
    rw [← hA2, ← sA4]; exact card_count_union RA sA hdisA c
  have hcolB : ∀ c, (Finset.univ.filter fun y => c ∈ R₁ (Sum.inr y)).card =
      β c + if 0 ≤ c.val ∧ c.val < xB then 1 else 0 := fun c => by
    rw [← hB2, ← sB4]; exact card_count_union RB sB hdisB c
  have hrel : ∀ c, (Finset.univ.filter fun y => c ∈ R₁ (Sum.inr y)).card =
      (Finset.univ.filter fun x => c ∈ R₁ (Sum.inl x)).card + w := fun c => by
    rw [hcolA, hcolB, hβ]; omega
  have hsum2 : ∀ (R : G.V → Finset (Fin k)) (c), (Finset.univ.filter fun v => c ∈ R v).card =
      (Finset.univ.filter fun x => c ∈ R (Sum.inl x)).card +
        (Finset.univ.filter fun y => c ∈ R (Sum.inr y)).card := fun R c => by
    rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  -- the pool of the large rows on `B`
  let pool : Finset G.V := (big pB).map Embedding.inr
  have hmem : ∀ y, (Sum.inr y : G.V) ∈ pool ↔ 2 ≤ pB y := fun y => by
    simp [pool, big]
  have hmemA : ∀ x, (Sum.inl x : G.V) ∉ pool := fun x => by simp [pool]
  have hpoolB : pool ⊆ (Finset.univ : Finset (Fin G.b)).map Embedding.inr :=
    Finset.map_subset_map.2 (Finset.subset_univ _)
  have hBf : ∀ (R : G.V → Finset (Fin k)) (c),
      (((Finset.univ : Finset (Fin G.b)).map Embedding.inr).filter fun v : G.V => c ∈ R v).card =
        (Finset.univ.filter fun y => c ∈ R (Sum.inr y)).card := fun R c => by
    rw [Finset.filter_map, Finset.card_map]; rfl
  obtain ⟨R, r1, r2, r3, r4⟩ := exists_swapped R₁ pool Finset.univ (T := SB / k + 3)
    (T₀ := 2 * (SB / k) + 7) (M := MB)
    (fun c => by
      have hsub : pool.filter (fun v => c ∈ R₁ v) ⊆
          (Finset.univ.filter fun y => c ∈ RB y).map Embedding.inr := by
        intro v hv
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
        rcases v with x | y
        · exact absurd h1 (hmemA x)
        · have h3 := (hmem y).1 h1
          have h4 : sB y = ∅ := Finset.card_eq_zero.1 ((sB1 y).trans (ite_eq_right fun h' => by
            have := (Finset.mem_filter.1 h').2
            omega))
          have h2 : c ∈ RB y ∪ sB y := h2
          rw [h4, Finset.union_empty] at h2
          exact Finset.mem_map.2 ⟨y, by simpa using h2, rfl⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, hB2]
      exact hβT c)
    (fun c => by
      rw [hsum2, hrel, hcolA]
      split_ifs <;> omega)
    (fun v hv => by
      rcases v with x | y
      · exact absurd hv (hmemA x)
      · exact (hcard _).trans_le (hpB y))
    (fun v hv _ => by
      rcases v with x | y
      · exact absurd hv (hmemA x)
      · exact ((hmem y).1 hv).trans_eq (hcard _).symm)
    (by
      have h1 : ∑ v ∈ pool, (R₁ v).card = SB := by
        simp only [pool, Finset.sum_map]
        rw [hSB, ← sum_big pB (bigSize pB) fun _ => rfl]
        refine Finset.sum_congr rfl fun y hy => ?_
        have h3 := (Finset.mem_filter.1 hy).2
        exact (hcard _).trans (ite_eq_left h3).symm
      rw [h1]
      exact swap_bound htk le_rfl le_rfl htM (by omega) (by omega) hMBk)
  have hRA : ∀ x, R (Sum.inl x) = RA x ∪ sA x := fun x => r1 _ (hmemA x)
  have hcA : ∀ c, G.absentA R c = (SA / k + if c.val < SA % k then 1 else 0) +
        if xB ≤ c.val ∧ c.val < xB + xA then 1 else 0 := fun c => by
    rw [← hcolA]
    unfold absentA
    congr 1
    exact Finset.filter_congr fun x _ => by rw [r1 _ (hmemA x)]
  have hcB : ∀ c, G.absentB R c = G.absentA R c + w := fun c => by
    rw [hcA, ← hcolA, ← hrel, ← hBf R₁ c, ← r3 _ hpoolB c, hBf]
    rfl
  refine distinguishing_of_realises (P := R) (hP G hN₀ k R ?_) ?_
  · have hNb : G.N = G.b := max_eq_right hab
    have hcBs : ∀ c, 70 * G.absentB R c ≤ G.b := fun c => by
      have h1 : G.absentB R c ≤ SB / k + 4 := by
        rw [hcB, hcA]; split_ifs <;> omega
      have h2 : 100 * (SB / k) ≤ 101 * MB := by
        refine Nat.le_of_mul_le_mul_right (c := k) ?_ hk0
        calc 100 * (SB / k) * k = 100 * (SB / k * k) := by ring
          _ ≤ 100 * (G.b * MB) := Nat.mul_le_mul_left _ (htk.trans hSBu)
          _ = 100 * G.b * MB := by ring
          _ ≤ 101 * k * MB := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      simp only [MB] at h2
      omega
    refine ⟨fun v => ?_, hD, ?_, fun v => (r2 v).trans (hcard v), fun c => ?_, ∅, ?_, ?_, ?_⟩
    · rw [hNb]
      have h1 : 99 * G.b ≤ 100 * G.deg v := by
        rcases v with x | y
        · have := G.compl_deg_inl x
          have := hG.inl x
          omega
        · have := G.compl_deg_inr y
          have := hG.inr y
          omega
      have h2 : (99 * G.b : ℚ) ≤ 100 * G.deg v := by exact_mod_cast h1
      linarith
    · rw [hNb]
      have h1 : 100 * k ≤ 101 * G.b := by omega
      have h2 : (100 * k : ℚ) ≤ 101 * G.b := by exact_mod_cast h1
      linarith
    · have := hcB c
      omega
    · simp; positivity
    · intro c _
      rw [hNb]
      have h1 := hcBs c
      have h2 : 70 * G.absentA R c ≤ G.b := by have := hcB c; omega
      have h3 : (70 * G.absentB R c : ℚ) ≤ G.b := by exact_mod_cast h1
      have h4 : (70 * G.absentA R c : ℚ) ≤ G.b := by exact_mod_cast h2
      constructor <;> linarith
    · simp
  · -- the rows are pairwise different
    intro u v huv
    by_contra hne
    by_cases hu : u ∈ pool
    · exact r4 u hu (Finset.mem_univ _) v (Finset.mem_univ _) hne huv
    by_cases hv : v ∈ pool
    · exact r4 v hv (Finset.mem_univ _) u (Finset.mem_univ _) (Ne.symm hne) huv.symm
    have hc := congrArg Finset.card huv
    rw [r2, r2, hcard, hcard] at hc
    rw [r1 u hu, r1 v hv] at huv
    -- the sizes are equal, and large rows on `B` are excluded
    have hcu := hdeg u
    have hcv := hdeg v
    by_cases h0 : k - G.deg u = 0
    · have h1 : 1 < (Finset.univ.filter fun v => G.deg v = k).card :=
        Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, v,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, hne⟩
      omega
    have eA : ∀ x, pA x = 1 → R₁ (Sum.inl x) = sA x := fun x hx => by
      have : RA x = ∅ := Finset.card_eq_zero.1 ((hA1 x).trans (ite_eq_right (by omega)))
      simp [R₁, this]
    have eB : ∀ x, pB x = 1 → R₁ (Sum.inr x) = sB x := fun x hx => by
      have : RB x = ∅ := Finset.card_eq_zero.1 ((hB1 x).trans (ite_eq_right (by omega)))
      simp [R₁, this]
    have oA : ∀ x, pA x = 1 → x ∈ ones pA := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    have oB : ∀ x, pB x = 1 → x ∈ ones pB := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    have hmix : ∀ x y, pA x = 1 → pB y = 1 → sA x ≠ sB y := by
      intro x y hx hy h
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by rw [sA1, ite_eq_left (oA x hx)]; omega :
        0 < (sA x).card)
      have := sA3 x c hc
      have := sB3 y c (h ▸ hc)
      omega
    rcases u with x | y <;> rcases v with x' | y'
    · by_cases h1 : pA x = 1
      · have h2 : pA x' = 1 := by simp only [pA] at h1 ⊢; omega
        rw [eA x h1, eA x' h2] at huv
        exact hne (congrArg _ (sA2 x (oA x h1) x' (oA x' h2) huv))
      · have h2 : 2 ≤ pA x := by simp only [pA] at h1 ⊢; omega
        have h3 : 2 ≤ pA x' := by simp only [pA] at h2 ⊢; omega
        have h4 : ∀ x, 2 ≤ pA x → R₁ (Sum.inl x) = RA x := fun x hx => by
          rcases hdisA x with h | h
          · have := hA1 x
            unfold bigSize at this
            rw [h, ite_eq_left hx, Finset.card_empty] at this
            omega
          · simp [R₁, h]
        rw [h4 x h2, h4 x' h3] at huv
        exact hne (congrArg _ (hA3 x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩) x'
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩) huv))
    · rw [hmem] at hv
      have h2 : pB y' = 1 := by simp only [pB] at hv ⊢; omega
      have h1 : pA x = 1 := by simp only [pA, pB] at h2 ⊢; omega
      rw [eA x h1, eB y' h2] at huv
      exact hmix x y' h1 h2 huv
    · rw [hmem] at hu
      have h2 : pB y = 1 := by simp only [pB] at hu ⊢; omega
      have h1 : pA x' = 1 := by simp only [pA, pB] at h2 ⊢; omega
      rw [eA x' h1, eB y h2] at huv
      exact hmix x' y h1 h2 huv.symm
    · rw [hmem] at hu hv
      have h1 : pB y = 1 := by simp only [pB] at hu ⊢; omega
      have h2 : pB y' = 1 := by simp only [pB] at hv ⊢; omega
      rw [eB y h1, eB y' h2] at huv
      exact hne (congrArg _ (sB2 y (oB y h1) y' (oB y' h2) huv))

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
