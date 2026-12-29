/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingMiddle
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingNear
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingSmall

/-! # Distinguishing colourings: part (7)

The absent sets for intermediate sizes, and the theorem that for near-complete graphs with a large
side the number `k(G)` is the least number of colours of a distinguishing colouring. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Distinguishing
open Function BipGraph

variable {G : BipGraph}

/-- The case `|B| / 20 ≤ |A| < 0.995 |B|`. -/
theorem middle {n₀ : ℕ} (hP : PaletteBound n₀) (hN₀ : n₀ ≤ G.N) (hG : G.NearComplete)
    (hab : 1000 * G.a < 995 * G.b) (hab' : G.b ≤ 20 * G.a) (hN : 10 ^ 12 ≤ G.b)
    {k : ℕ} (hk : G.IsCountingBound k) (hk1 : k ≤ G.maxDeg + 1) :
    HasDistinguishingColouring G.graph k := by
  classical
  have hD := maxDeg_le_of_counts hk.1
  have hD1 := le_maxDeg hG
  have hD2 := maxDeg_le (G := G) (by omega)
  have hdeg := fun v => (G.deg_le_maxDeg v).trans hD
  obtain ⟨w, hw⟩ : ∃ w, G.b = G.a + w := ⟨G.b - G.a, by omega⟩
  have hw200 : G.b < 200 * w := by omega
  have hw0 : 0 < w := by omega
  -- the reserved colours
  obtain ⟨m, W, hm, hW, hsep⟩ := exists_separating (b := G.b) (w := w) hN (by omega) (by omega)
    (by omega)
  obtain ⟨k', rfl⟩ : ∃ k', k = m + k' := ⟨k - m, by omega⟩
  have hk' : 0 < k' := by omega
  let Z : Fin G.b → Finset (Fin m) := fun y => Finset.univ.filter fun c => y ∈ W c
  have hZ : ∀ y c, c ∈ Z y ↔ y ∈ W c := fun y c => by simp [Z]
  have hZm : ∀ y, (Z y).card ≤ m := fun y => by simpa using Finset.card_le_univ (Z y)
  have hZs : ∑ y, (Z y).card = m * w := by
    rw [sum_card_eq_sum_count]
    simp only [hZ, Finset.filter_mem_eq_inter, Finset.univ_inter, hW]
    simp
  -- the missing edges at the new vertices
  let Δ := G.b - (m + k')
  have hΔ : 100000 * Δ ≤ G.b := by simp only [Δ]; omega
  obtain ⟨M, hM1, hM2⟩ := exists_offset_deal hw0 0 (fun y => (Z y).card + Δ) fun y => by
    have := hZm y; omega
  have hJ : ∑ y, ((Z y).card + Δ) = m * w + G.b * Δ := by
    rw [Finset.sum_add_distrib, hZs]; simp
  simp only [dealt_zero, hJ] at hM2
  let cnt : Fin w → ℕ := fun z => (Finset.univ.filter fun y => z ∈ M y).card
  have hcnt1 : ∀ z, m + Δ ≤ cnt z := fun z => by
    have h1 : m + Δ ≤ (m * w + G.b * Δ) / w := by
      rw [Nat.le_div_iff_mul_le hw0, add_mul]
      refine Nat.add_le_add_left ?_ _
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact h1.trans ((Nat.le_add_right _ _).trans_eq (hM2 z).symm)
  have hcnt2 : ∀ z, cnt z ≤ m + 200 * Δ + 1 := fun z => by
    have h1 : (m * w + G.b * Δ) / w ≤ m + 200 * Δ := by
      refine Nat.div_le_of_le_mul ?_
      calc m * w + G.b * Δ ≤ m * w + 200 * w * Δ := Nat.add_le_add_left
            (Nat.mul_le_mul_right _ hw200.le) _
        _ = _ := by ring
    have h2 : cnt z = _ := hM2 z
    rw [h2]
    split_ifs <;> omega
  have hcnts : ∑ z, cnt z = m * w + G.b * Δ := by
    rw [← hJ, ← Finset.sum_congr rfl fun y _ => hM1 y, sum_card_eq_sum_count M]
  -- the numbers of the ordinary absent colours
  let rL : Fin (G.a + w) → ℕ := fun i =>
    Fin.addCases (motive := fun _ => ℕ) (fun x => m + k' - G.deg (Sum.inl x))
      (fun z => cnt z + k' - G.b) i
  have rL1 : ∀ x, rL (Fin.castAdd w x) = m + k' - G.deg (Sum.inl x) := fun x => by simp [rL]
  have rL2 : ∀ z, rL (Fin.natAdd G.a z) = cnt z + k' - G.b := fun z => by simp [rL]
  let rR : Fin G.b → ℕ := fun y => G.a - G.deg (Sum.inr y) + (m + k' + Δ - G.b)
  have hsum : ∑ i, rL i = ∑ y, rR y := by
    have e1 : ∑ x : Fin G.a, rL (Fin.castAdd w x) + G.edgeCount = G.a * (m + k') := by
      rw [G.edgeCount_eq_sum_A, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => by
        rw [rL1, Nat.sub_add_cancel (hdeg (Sum.inl x))]]
      simp
    have e2 : ∑ z : Fin w, rL (Fin.natAdd G.a z) + w * G.b = m * w + G.b * Δ + w * k' := by
      have : ∀ z : Fin w, rL (Fin.natAdd G.a z) + G.b = cnt z + k' := fun z => by
        rw [rL2]
        have := hcnt1 z
        have : G.b ≤ m + k' + Δ := by simp only [Δ]; omega
        omega
      have h2 := Finset.sum_congr rfl fun z (_ : z ∈ (Finset.univ : Finset (Fin w))) => this z
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcnts] at h2
      simpa using h2
    have e3 : ∑ y, rR y + (G.edgeCount + G.b * G.b) = G.b * (G.a + (m + k' + Δ)) := by
      have : ∀ y, rR y + (G.deg (Sum.inr y) + G.b) = G.a + (m + k' + Δ) := fun y => by
        have := deg_inr_le y
        have : G.b ≤ m + k' + Δ := by simp only [Δ]; omega
        simp only [rR]; omega
      have h2 : ∑ y, rR y + (∑ y, G.deg (Sum.inr y) + ∑ _y : Fin G.b, G.b) =
          ∑ _y : Fin G.b, (G.a + (m + k' + Δ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => this y
      rw [← G.edgeCount_eq_sum_B] at h2
      simpa using h2
    rw [Fin.sum_univ_add]
    have hw' : (G.b : ℤ) = G.a + w := by exact_mod_cast hw
    zify at e1 e2 e3 ⊢
    linear_combination e1 + e2 - e3 + ((G.b : ℤ) - m - k') * hw'
  have hrR : ∀ y, rR y ≤ G.b / 100000 + 1 := fun y => by
    have := G.compl_deg_inr y
    have := hG.inr y
    simp only [rR, Δ]; omega
  have hS : ∑ i, rL i ≤ k' * (G.b / 50000 + 2) := by
    rw [hsum]
    calc ∑ y, rR y ≤ G.b * (G.b / 100000 + 1) := by
          simpa using Finset.sum_le_card_nsmul Finset.univ rR _ fun y _ => hrR y
      _ ≤ (2 * k') * (G.b / 100000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = k' * (2 * (G.b / 100000 + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hS' : (∑ i, rL i) / k' ≤ G.b / 50000 + 2 := Nat.div_le_of_le_mul hS
  -- the ordinary absent colours
  let X : Finset (Fin (G.a + w)) := (Finset.univ.filter fun x : Fin G.a =>
    m + k' - G.deg (Sum.inl x) = 1).map (Fin.castAddEmb w)
  let K : Finset (Fin (G.a + w)) := (Finset.univ.filter fun x : Fin G.a =>
    2 ≤ m + k' - G.deg (Sum.inl x)).map (Fin.castAddEmb w)
  obtain ⟨RL, L1, L2, L3, L4⟩ := exists_dealt_rows (M := G.b / 450) hk' rL X K
    (fun i => by
      refine Fin.addCases (fun x => ?_) (fun z => ?_) i
      · rw [rL1]
        have := G.compl_deg_inl x
        have := hG.inl x
        omega
      · rw [rL2]
        have := hcnt2 z
        omega)
    (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hi
      exact (rL1 x).trans (Finset.mem_filter.1 hx).2)
    (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hi
      exact (Finset.mem_filter.1 hx).2.trans_eq (rL1 x).symm)
    (by
      rw [Finset.card_map]
      have : (Finset.univ.filter fun x : Fin G.a => m + k' - G.deg (Sum.inl x) = 1).card ≤ G.a := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin G.a))
          fun x => m + k' - G.deg (Sum.inl x) = 1
      omega)
    (by omega)
  obtain ⟨RR, R1, R2⟩ := exists_offset_deal hk' 0 rR fun y => (hrR y).trans (by omega)
  rw [← hsum] at R2
  -- the prescribed absences on the enlarged graph
  let U : Fin (G.a + w) → Finset (Fin m) := fun i =>
    Fin.addCases (motive := fun _ => Finset (Fin m)) (fun _ => ∅) (fun _ => Finset.univ) i
  have U1 : ∀ x, U (Fin.castAdd w x) = ∅ := fun x => by simp [U]
  have U2 : ∀ z, U (Fin.natAdd G.a z) = Finset.univ := fun z => by simp [U]
  let P : (enlarge G w M).V → Finset (Fin (m + k')) :=
    Sum.elim (fun i => glue (U i) (RL i)) fun y => glue (Z y) (RR y)
  have dO : ∀ x, (enlarge G w M).deg (Sum.inl (Fin.castAdd w x)) = G.deg (Sum.inl x) :=
    deg_enlarge_old
  have dN : ∀ z, (enlarge G w M).deg (Sum.inl (Fin.natAdd G.a z)) + cnt z = G.b := deg_enlarge_new
  have dR : ∀ y, (enlarge G w M).deg (Sum.inr y) + ((Z y).card + Δ) = G.deg (Sum.inr y) + w :=
    fun y => by rw [← hM1]; exact deg_enlarge_right (G := G) (M := M) y
  have hNb : (enlarge G w M).N = G.b := by
    change max (G.a + w) G.b = G.b
    omega
  have hNb' : G.N = G.b := max_eq_right (by omega)
  have hrow : ∀ v, 99 * G.b ≤ 100 * (enlarge G w M).deg v ∧ (enlarge G w M).deg v ≤ m + k' ∧
      (P v).card = m + k' - (enlarge G w M).deg v := by
    rintro (i | y)
    · refine Fin.addCases (fun x => ?_) (fun z => ?_) i
      · have h1 := dO x
        have h2 : (P (Sum.inl (Fin.castAdd w x))).card = m + k' - G.deg (Sum.inl x) :=
          (card_glue _ _).trans (by rw [U1, L1, rL1, Finset.card_empty, zero_add])
        have h3 := G.compl_deg_inl x
        have h4 := hG.inl x
        have h5 := hdeg (Sum.inl x)
        omega
      · have h1 := dN z
        have h2 : (P (Sum.inl (Fin.natAdd G.a z))).card = m + (cnt z + k' - G.b) :=
          (card_glue _ _).trans (by rw [U2, L1, rL2, Finset.card_univ, Fintype.card_fin])
        have h3 := hcnt1 z
        have h4 := hcnt2 z
        simp only [Δ] at h3
        omega
    · have h1 := dR y
      have h2 : (P (Sum.inr y)).card = (Z y).card + rR y :=
        (card_glue _ _).trans (by rw [R1])
      have h3 := G.compl_deg_inr y
      have h4 := hG.inr y
      have h5 := hZm y
      simp only [rR] at h2
      simp only [Δ] at h1 h2 hΔ
      omega
  -- the columns
  have cA1 : ∀ c : Fin m, (enlarge G w M).absentA P (Fin.castAdd k' c) = w := fun c => by
    have h1 : (enlarge G w M).absentA P (Fin.castAdd k' c) =
        (Finset.univ.filter fun i : Fin (G.a + w) => c ∈ U i).card :=
      congrArg Finset.card (Finset.filter_congr fun i _ => mem_glue_left)
    rw [h1, Finset.card_filter, Fin.sum_univ_add]
    simp [U1, U2]
  have cB1 : ∀ c : Fin m, (enlarge G w M).absentB P (Fin.castAdd k' c) = w := fun c => by
    have h1 : (enlarge G w M).absentB P (Fin.castAdd k' c) =
        (Finset.univ.filter fun y : Fin G.b => c ∈ Z y).card :=
      congrArg Finset.card (Finset.filter_congr fun i _ => mem_glue_left)
    rw [h1]
    simp only [hZ, Finset.filter_mem_eq_inter, Finset.univ_inter, hW]
  have cA2 : ∀ c : Fin k', (enlarge G w M).absentA P (Fin.natAdd m c) =
      dealt k' 0 (∑ i, rL i) c := fun c => by
    rw [← L2]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => mem_glue_right)
  have cB2 : ∀ c : Fin k', (enlarge G w M).absentB P (Fin.natAdd m c) =
      dealt k' 0 (∑ i, rL i) c := fun c => by
    rw [← R2]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => mem_glue_right)
  have hpal : (enlarge G w M).PaletteHypotheses (m + k') P := by
    refine ⟨fun v => ?_, ?_, ?_, fun v => (hrow v).2.2, fun c => ?_,
      Finset.univ.map (Fin.castAddEmb k'), ?_, ?_, ?_⟩
    · rw [hNb]
      have h2 : (99 * G.b : ℚ) ≤ 100 * (enlarge G w M).deg v := by exact_mod_cast (hrow v).1
      linarith
    · obtain ⟨v, hv⟩ := (enlarge G w M).exists_deg_eq_maxDeg
      exact hv ▸ (hrow v).2.1
    · rw [hNb]
      have h1 : 100 * (m + k') ≤ 101 * G.b := by omega
      have h2 : (100 * (m + k' : ℕ) : ℚ) ≤ 101 * G.b := by exact_mod_cast h1
      linarith
    · have hab : (enlarge G w M).a = (enlarge G w M).b := hw.symm
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · rw [cA1, cB1, hab]
      · rw [cA2, cB2, hab]
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hNb]
      have h2 : (100000 * m : ℚ) ≤ G.b := by exact_mod_cast hm
      linarith
    · intro c
      refine Fin.addCases (fun c hc => ?_) (fun c _ => ?_) c
      · exact absurd (Finset.mem_map.2 ⟨c, Finset.mem_univ _, rfl⟩) hc
      · rw [cA2, cB2, hNb]
        have h1 := dealt_le k' 0 (∑ i, rL i) c
        have h2 : 70 * dealt k' 0 (∑ i, rL i) c ≤ G.b := by omega
        have h3 : (70 * dealt k' 0 (∑ i, rL i) c : ℚ) ≤ G.b := by exact_mod_cast h2
        constructor <;> linarith
    · intro c hc
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hc
      right
      have h1 : (enlarge G w M).a - (enlarge G w M).absentA P (Fin.castAddEmb k' c) = G.a := by
        rw [show (enlarge G w M).absentA P (Fin.castAddEmb k' c) = w from cA1 c]
        exact Nat.add_sub_cancel _ _
      rw [h1, hNb]
      have h3 : (G.b : ℚ) ≤ 20 * G.a := by exact_mod_cast hab'
      linarith
  refine distinguishing_of_enlarged (by omega) (hP _ (by rw [hNb, ← hNb']; exact hN₀) _ P hpal)
    ?_ (fun z c => mem_glue_left.2 (by rw [U2]; exact Finset.mem_univ _)) ?_ ?_
  · intro x x' h
    have h1 : RL (Fin.castAdd w x) = RL (Fin.castAdd w x') := by
      ext c
      exact mem_glue_right.symm.trans
        ((iff_of_eq (congrArg (Fin.natAdd m c ∈ ·) h)).trans mem_glue_right)
    have h2 := congrArg Finset.card h1
    rw [L1, L1, rL1, rL1] at h2
    have h3 := hdeg (Sum.inl x)
    have h4 := hdeg (Sum.inl x')
    rcases Nat.lt_trichotomy (m + k' - G.deg (Sum.inl x)) 1 with h5 | h5 | h5
    · have h6 := hk.1 (m + k')
      rw [Nat.choose_self, degreeCount_eq] at h6
      by_contra hne
      have h7 : 1 < (Finset.univ.filter fun v => G.deg v = m + k').card :=
        Finset.one_lt_card.2 ⟨Sum.inl x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩,
          Sum.inl x', Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩,
          fun h => hne (Sum.inl_injective h)⟩
      omega
    · refine Fin.castAdd_injective _ _ (L3 _ ?_ _ ?_ h1)
      · exact Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, rfl⟩
      · exact Finset.mem_map.2 ⟨x', Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · refine Fin.castAdd_injective _ _ (L4 _ ?_ _ ?_ h1)
      · exact Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, rfl⟩
      · exact Finset.mem_map.2 ⟨x', Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  · intro y y' h
    refine hsep y y' fun c => ?_
    rw [← hZ, ← hZ]
    exact mem_glue_left.symm.trans ((h c).trans mem_glue_left)
  · intro x y
    have := deg_inr_le y
    have := G.compl_deg_inl x
    have := hG.inl x
    omega

/-- Part (7) when `B` is the larger side. -/
theorem ordered {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.a ≤ G.b) :
    ∃ k : ℕ, G.IsCountingBound k ∧ HasDistinguishingColouring G.graph k := by
  have hNb : G.N = G.b := max_eq_right hab
  have hb : 10 ^ 12 ≤ G.b := by omega
  rcases Nat.lt_or_ge G.a 2 with ha | ha
  · exact ⟨G.b, star hG (by have := G.a_pos; omega) (by omega)⟩
  obtain ⟨k, hk, -, hk2⟩ := exists_countingBound hG ha hab (by omega)
  refine ⟨k, hk, ?_⟩
  by_cases h1 : 995 * G.b ≤ 1000 * G.a
  · exact near hP hN hG hab h1 hb hk hk2
  by_cases h2 : 20 * G.a ≤ G.b
  · exact small hG ha h2 hb hk
  · refine middle hP hN hG (by omega) (by omega) hb hk ?_
    have h3 := countingBound_eq hG ha (by omega) (by omega) hk
    by_cases h4 : G.degreeCount G.maxDeg = 1
    · rw [h3.1 h4]; omega
    · rw [h3.2 h4]

end Distinguishing

/-- Part (7): for near-complete graphs with a large side, `k(G)` is the least number of colours of a
proper edge colouring in which all vertices see different sets of colours. If `A` has at least two
vertices and less than `0.995` times the size of `B`, then `k(G)` is `D` or `D + 1`, and it is `D`
exactly when only one vertex has degree `D`. -/
theorem BipGraph.distinguishing {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph)
    (hN : n₀ ≤ G.N) (hG : G.NearComplete) :
    ∃ k : ℕ, G.IsCountingBound k ∧ IsLeast {k : ℕ | HasDistinguishingColouring G.graph k} k ∧
      (2 ≤ G.a → (G.a : ℚ) < 995 / 1000 * G.b →
        (G.degreeCount G.maxDeg = 1 → k = G.maxDeg) ∧
        (G.degreeCount G.maxDeg ≠ 1 → k = G.maxDeg + 1)) := by
  obtain ⟨k, hk, hd⟩ : ∃ k : ℕ, G.IsCountingBound k ∧ HasDistinguishingColouring G.graph k := by
    rcases Nat.le_total G.a G.b with hab | hab
    · exact Distinguishing.ordered hP hn hN hG hab
    · obtain ⟨k, hk, hd⟩ := Distinguishing.ordered (G := Distinguishing.flip G) hP hn
        (hN.trans_eq (max_comm _ _)) (Distinguishing.nearComplete_flip G hG) hab
      refine ⟨k, ?_, Distinguishing.distinguishing_flip hd⟩
      unfold IsCountingBound at hk ⊢
      simpa only [Distinguishing.degreeCount_flip] using hk
  refine ⟨k, hk, ⟨hd, fun m hm => hk.2 (Distinguishing.le_choose_of_distinguishing hm)⟩,
    fun ha hab => ?_⟩
  have h1 : 1000 * G.a < 995 * G.b := by
    have : (1000 * G.a : ℚ) < 995 * G.b := by linarith
    exact_mod_cast this
  have h2 : 1000 ≤ G.b := by
    have : G.N = G.b := max_eq_right (by omega)
    omega
  exact Distinguishing.countingBound_eq hG ha h1 h2 hk

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
