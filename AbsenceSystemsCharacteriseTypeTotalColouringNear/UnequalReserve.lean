/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalExchange

/-! # Few units: the total colouring

The palette theorem is applied with the large columns as exceptional colours. If one colour has a
small support that is not empty, a perfect matching is reserved for it first. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {n₀ : ℕ} {G : BipGraph}

/-- The palette theorem with its hypotheses written in natural numbers. -/
theorem realises_of_nat (hP : PaletteBound n₀) (hN : n₀ ≤ G.N) {q : ℕ}
    {P : G.V → Finset (Fin q)} (hdeg : ∀ v, 99 * G.N ≤ 100 * G.deg v) (hD : G.maxDeg ≤ q)
    (hq : 100 * q ≤ 101 * G.N) (hcard : ∀ v, (P v).card = q - G.deg v) (hb : G.Balanced P)
    (X : Finset (Fin q)) (hX : 1000 * X.card ≤ G.N)
    (h1 : ∀ c, c ∉ X → 70 * G.absentA P c ≤ G.N ∧ 70 * G.absentB P c ≤ G.N)
    (h2 : ∀ c ∈ X, G.a - G.absentA P c = 0 ∨ G.N ≤ 20 * (G.a - G.absentA P c)) :
    G.RealisesAbsences q P := by
  refine hP G hN _ P ⟨fun v => ?_, hD, ?_, hcard, hb, X, ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have : (99 * G.N : ℚ) ≤ 100 * G.deg v := by exact_mod_cast hdeg v
    linarith
  · have : (100 * q : ℚ) ≤ 101 * G.N := by exact_mod_cast hq
    linarith
  · have : (1000 * X.card : ℚ) ≤ G.N := by exact_mod_cast hX
    linarith
  · have h3 : (70 * G.absentA P c : ℚ) ≤ G.N := by exact_mod_cast (h1 c hc).1
    have h4 : (70 * G.absentB P c : ℚ) ≤ G.N := by exact_mod_cast (h1 c hc).2
    constructor <;> linarith
  · refine (h2 c hc).imp id fun h => ?_
    have h3 : (G.N : ℚ) ≤ 20 * ((G.a - G.absentA P c : ℕ) : ℚ) := by exact_mod_cast h
    linarith

/-- At most `100` colours have more than `|B| / 70` absences on `B`. -/
theorem card_large_le {P : G.V → Finset (Fin (G.maxDeg + 1))} (hb : 10 ^ 12 ≤ G.b)
    (hab : G.b = G.a + 1) (hd : 1000 * ∑ x, G.deficiency (Sum.inl x) < G.a)
    (hcard : ∀ v, (P v).card = G.maxDeg + 1 - G.deg v)
    (hcol : ∀ k, G.absentB P k = G.absentA P k + 1) :
    (Finset.univ.filter fun k => G.b < 70 * G.absentB P k).card ≤ 100 := by
  set X := Finset.univ.filter fun k => G.b < 70 * G.absentB P k with hX
  have h1 : X.card • (G.b / 70) ≤ ∑ k ∈ X, (G.absentA P k + 1) := by
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
    have := (Finset.mem_filter.1 hk).2
    rw [hcol] at this
    omega
  have h2 : ∑ k ∈ X, G.absentA P k ≤ ∑ k, G.absentA P k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_absentA hcard] at h2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at h1
  by_contra hn
  have h3 : X.card * (G.b / 70) = X.card * (G.b / 70 - 1) + X.card := by
    obtain ⟨m, hm⟩ : ∃ m, G.b / 70 = m + 1 := ⟨G.b / 70 - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring
  have h4 : 101 * (G.b / 70 - 1) ≤ X.card * (G.b / 70 - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The reserved matching: if all vertices of `A` and of `B` that lack `c` are adjacent, a perfect
matching between them gets the colour `c`. -/
theorem ExchangeSetup.realises (hP : PaletteBound n₀) (hN : n₀ ≤ G.N)
    {f : G.V → Fin (G.maxDeg + 1)} {c : Fin (G.maxDeg + 1)}
    {P : G.V → Finset (Fin (G.maxDeg + 1))} (h : ExchangeSetup G f c P)
    (hc : ∀ x y, c ∉ P (Sum.inl x) → c ∉ P (Sum.inr y) → G.adj x y) :
    G.RealisesAbsences (G.maxDeg + 1) P := by
  classical
  have hb := h.size
  have hab := h.hab
  have hD := h.hD
  have hNb : G.N = G.b := max_eq_right (by omega)
  obtain ⟨μ⟩ : Nonempty ({x // c ∉ P (Sum.inl x)} ≃ {y // c ∉ P (Sum.inr y)}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, card_not_mem_A, card_not_mem_B, h.col]
    omega
  let M : Fin G.a → Fin G.b → Prop := fun x y => ∃ hx hy, μ ⟨x, hx⟩ = ⟨y, hy⟩
  have M1 : ∀ x y y', M x y → M x y' → y = y' := by
    rintro x y y' ⟨hx, hy, e⟩ ⟨hx', hy', e'⟩
    exact congrArg Subtype.val (e.symm.trans e')
  have M2 : ∀ x x' y, M x y → M x' y → x = x' := by
    rintro x x' y ⟨hx, hy, e⟩ ⟨hx', hy', e'⟩
    exact congrArg Subtype.val (μ.injective (e.trans e'.symm))
  have M3 : ∀ x, c ∉ P (Sum.inl x) → ∃ y, M x y := fun x hx =>
    ⟨(μ ⟨x, hx⟩).1, hx, (μ ⟨x, hx⟩).2, rfl⟩
  have M4 : ∀ y, c ∉ P (Sum.inr y) → ∃ x, M x y := fun y hy =>
    ⟨(μ.symm ⟨y, hy⟩).1, (μ.symm ⟨y, hy⟩).2, hy, μ.apply_symm_apply _⟩
  have M5 : ∀ x y, M x y → G.adj x y := fun x y ⟨hx, hy, _⟩ => hc x y hx hy
  let H : BipGraph := ⟨G.a, G.b, G.a_pos, G.b_pos, fun x y => G.adj x y ∧ ¬ M x y⟩
  have hHl : ∀ x : Fin G.a, H.deg (Sum.inl x) =
      (Finset.univ.filter fun y : Fin G.b => G.adj x y ∧ ¬ M x y).card := fun x =>
    (H.deg_inl' x).trans (congrArg Finset.card (Finset.ext fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
  have hHr : ∀ y : Fin G.b, H.deg (Sum.inr y) =
      (Finset.univ.filter fun x : Fin G.a => G.adj x y ∧ ¬ M x y).card := fun y =>
    (H.deg_inr' y).trans (congrArg Finset.card (Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
  have hdeg : ∀ v : G.V, H.deg v + (if c ∈ P v then 0 else 1) = G.deg v := by
    rintro (x | y)
    · rw [hHl, deg_inl']
      split_ifs with hx
      · rw [add_zero]
        refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
        exact and_iff_left fun ⟨hx', _⟩ => hx' hx
      · obtain ⟨y, hy⟩ := M3 x hx
        rw [← Finset.card_insert_of_notMem (a := y)
          (s := Finset.univ.filter fun y => G.adj x y ∧ ¬ M x y) (by simp [hy])]
        congr 1
        ext z
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hz)
          · exact M5 _ _ hy
          · exact hz.1
        · intro hz
          by_cases hz' : M x z
          · exact Or.inl (M1 _ _ _ hz' hy)
          · exact Or.inr ⟨hz, hz'⟩
    · rw [hHr, deg_inr']
      split_ifs with hx
      · rw [add_zero]
        refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
        exact and_iff_left fun ⟨_, hy', _⟩ => hy' hx
      · obtain ⟨x, hy⟩ := M4 y hx
        rw [← Finset.card_insert_of_notMem (a := x)
          (s := Finset.univ.filter fun x => G.adj x y ∧ ¬ M x y) (by simp [hy])]
        congr 1
        ext z
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hz)
          · exact M5 _ _ hy
          · exact hz.1
        · intro hz
          by_cases hz' : M z y
          · exact Or.inl (M2 _ _ _ hz' hy)
          · exact Or.inr ⟨hz, hz'⟩
  let Q : H.V → Finset (Fin G.maxDeg) := fun v => Finset.univ.filter fun k => c.succAbove k ∈ P v
  have hQ : ∀ v : G.V, (Q v).card + (if c ∈ P v then 1 else 0) = (P v).card := by
    intro v
    have h1 : (P v).erase c = (Q v).map ⟨c.succAbove, Fin.succAbove_right_injective⟩ := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove c k with rfl | ⟨k, rfl⟩
      · simp [Fin.succAbove_ne]
      · simp [Q, Fin.succAbove_ne]
    have h2 := congrArg Finset.card h1
    rw [Finset.card_map] at h2
    rw [← h2]
    split_ifs with hcv
    · exact Finset.card_erase_add_one hcv
    · rw [Finset.erase_eq_of_notMem hcv, add_zero]
  have hQA : ∀ k, H.absentA Q k = G.absentA P (c.succAbove k) := fun k => by
    simp [absentA, Q, H]
  have hQB : ∀ k, H.absentB Q k = G.absentB P (c.succAbove k) := fun k => by
    simp [absentB, Q, H]
  have hHN : H.N = G.b := hNb
  have hlarge := card_large_le hb hab h.units h.card h.col
  have hr : H.RealisesAbsences G.maxDeg Q := by
    refine realises_of_nat hP (hN.trans_eq (hNb.trans hHN.symm)) (fun v => ?_) ?_ ?_ (fun v => ?_)
      (fun k => ?_) (Finset.univ.filter fun k => G.b < 70 * H.absentB Q k) ?_ (fun k hk => ?_)
      fun k _ => Or.inr ?_
    · have h1 := hdeg v
      rw [hHN]
      rcases v with x | y
      · have := h.near.inl x
        have := G.compl_deg_inl x
        split_ifs at h1 <;> omega
      · have := h.near.inr y
        have := G.compl_deg_inr y
        split_ifs at h1 <;> omega
    · refine Finset.sup_le fun v _ => ?_
      have h1 := hdeg v
      have := G.deg_le_maxDeg v
      omega
    · rw [hHN]; omega
    · have h1 := hdeg v
      have h2 := hQ v
      rw [h.card] at h2
      have := G.deg_le_maxDeg v
      split_ifs at h1 h2 <;> omega
    · rw [hQA, hQB, h.col]
      change G.a - _ = G.b - _
      omega
    · have h1 : (Finset.univ.filter fun k => G.b < 70 * H.absentB Q k).card ≤
          (Finset.univ.filter fun k => G.b < 70 * G.absentB P k).card :=
        Finset.card_le_card_of_injOn c.succAbove (fun k hk => by simpa [hQB] using hk)
          Fin.succAbove_right_injective.injOn
      rw [hHN]
      omega
    · have h1 : ¬ G.b < 70 * H.absentB Q k := by simpa using hk
      have h2 := h.col (c.succAbove k)
      rw [hHN, hQA]
      rw [hQB] at h1 ⊢
      omega
    · have h1 := two_absentA_le h.card (Fin.succAbove_ne c k)
      have := h.small
      have := h.units
      rw [hHN, hQA]
      change G.b ≤ 20 * (G.a - _)
      omega
  obtain ⟨t, tA, tB, t1, t2⟩ := hr.table (by have := G.a_pos; omega)
  let s : Fin G.a → Fin G.b → Fin (G.maxDeg + 1) := fun x y =>
    if M x y then c else c.succAbove (t x y)
  have s1 : ∀ x y, M x y → s x y = c := fun x y hM => ite_eq_left hM
  have s2 : ∀ x y, ¬ M x y → s x y = c.succAbove (t x y) := fun x y hM => ite_eq_right hM
  refine realises_of_table s (fun x y y' hy hy' hne => ?_) (fun x x' y hy hy' hne => ?_)
    (fun x k => ?_) fun y k => ?_
  · by_cases e : M x y <;> by_cases e' : M x y'
    · exact absurd (M1 _ _ _ e e') hne
    · rw [s1 _ _ e, s2 _ _ e']; exact (Fin.succAbove_ne _ _).symm
    · rw [s2 _ _ e, s1 _ _ e']; exact Fin.succAbove_ne _ _
    · rw [s2 _ _ e, s2 _ _ e']
      exact Fin.succAbove_right_injective.ne (tA x y y' ⟨hy, e⟩ ⟨hy', e'⟩ hne)
  · by_cases e : M x y <;> by_cases e' : M x' y
    · exact absurd (M2 _ _ _ e e') hne
    · rw [s1 _ _ e, s2 _ _ e']; exact (Fin.succAbove_ne _ _).symm
    · rw [s2 _ _ e, s1 _ _ e']; exact Fin.succAbove_ne _ _
    · rw [s2 _ _ e, s2 _ _ e']
      exact Fin.succAbove_right_injective.ne (tB x x' y ⟨hy, e⟩ ⟨hy', e'⟩ hne)
  · rcases Fin.eq_self_or_eq_succAbove c k with rfl | ⟨k, rfl⟩
    · constructor
      · intro hk y _
        rw [s2 _ _ fun ⟨hx, _⟩ => hx hk]
        exact Fin.succAbove_ne _ _
      · intro hk
        by_contra hx
        obtain ⟨y, hy⟩ := M3 x hx
        exact hk y (M5 _ _ hy) (s1 _ _ hy)
    · have h1 : c.succAbove k ∈ P (Sum.inl x) ↔ k ∈ Q (Sum.inl x) := by simp [Q]
      rw [h1, t1]
      constructor
      · intro hk y hy
        by_cases e : M x y
        · rw [s1 _ _ e]; exact (Fin.succAbove_ne _ _).symm
        · rw [s2 _ _ e]; exact Fin.succAbove_right_injective.ne (hk y ⟨hy, e⟩)
      · intro hk y hy e
        exact hk y hy.1 ((s2 _ _ hy.2).trans (congrArg _ e))
  · rcases Fin.eq_self_or_eq_succAbove c k with rfl | ⟨k, rfl⟩
    · constructor
      · intro hk x _
        rw [s2 _ _ fun ⟨_, hy, _⟩ => hy hk]
        exact Fin.succAbove_ne _ _
      · intro hk
        by_contra hy
        obtain ⟨x, hx⟩ := M4 y hy
        exact hk x (M5 _ _ hx) (s1 _ _ hx)
    · have h1 : c.succAbove k ∈ P (Sum.inr y) ↔ k ∈ Q (Sum.inr y) := by simp [Q]
      rw [h1, t2]
      constructor
      · intro hk x hx
        by_cases e : M x y
        · rw [s1 _ _ e]; exact (Fin.succAbove_ne _ _).symm
        · rw [s2 _ _ e]; exact Fin.succAbove_right_injective.ne (hk x ⟨hx, e⟩)
      · intro hk x hx e
        exact hk x hx.1 ((s2 _ _ hx.2).trans (congrArg _ e))

/-- The case `|B| = |A| + 1`, `D = |A|`, with fewer than `|A| / 1000` units on `A`: an absence system
gives a total colouring with `D + 1` colours. -/
theorem type_one_of_few_units (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hd : 1000 * ∑ x, G.deficiency (Sum.inl x) < G.a) (h : G.HasAbsenceSystem) :
    G.chi = G.maxDeg + 1 := by
  have hNb : G.N = G.b := max_eq_right (by omega)
  have hb : 10 ^ 12 ≤ G.b := by rw [← hNb]; exact hn.trans hN
  obtain ⟨P, f, hcard, hf, hfP, hbal⟩ := h
  have hcol : ∀ k, G.absentB P k = G.absentA P k + 1 := fun k => by
    have h1 := hbal k
    have h2 := absentA_le P k
    have h3 : G.absentB P k ≤ G.b := (Finset.card_filter_le _ _).trans (by simp)
    omega
  by_cases hc : ∃ c, G.a - G.absentA P c ≠ 0 ∧ 20 * (G.a - G.absentA P c) < G.b
  · obtain ⟨c, -, hc⟩ := hc
    have h1 : ExchangeSetup G f c P :=
      ⟨hG, hb, hab, hD, hd, hcard, proper_iff.1 hf, hfP, hcol, hc⟩
    obtain ⟨P', h2, -, h3⟩ := h1.exists_clear
    exact type_one_of_realised hf h2.own (h2.realises hP hN h3)
  · push Not at hc
    refine type_one_of_realised hf hfP (realises_of_nat hP hN ?_ (Nat.le_succ _) ?_ hcard hbal
      (Finset.univ.filter fun k => G.b < 70 * G.absentB P k) ?_ (fun k hk => ?_) fun k _ => ?_)
    · rw [hNb]; exact (unequal_bounds hG (by omega) hD.le).2.2
    · omega
    · have := card_large_le hb hab hd hcard hcol
      omega
    · have h1 : ¬ G.b < 70 * G.absentB P k := by simpa using hk
      have h2 := hcol k
      omega
    · rw [hNb]
      by_cases h0 : G.a - G.absentA P k = 0
      · exact Or.inl h0
      · exact Or.inr (hc k h0)

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
