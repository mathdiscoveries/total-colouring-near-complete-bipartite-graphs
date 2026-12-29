/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GapBase
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GapRegroup
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GapSupply

/-! # The shortfall for `h ≥ 2`

Part (4a), as a statement on class systems. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {G : BipGraph}

/-- (4a): near-complete graphs with equal sides of size `n`, `D ≤ n - 2` and
`d ≥ n - D - 1` have a class system. -/
theorem hasClassSystem_of_shortfall (hab : G.a = G.b) (hG : G.NearComplete)
    (h2 : G.maxDeg + 2 ≤ G.a) (h : G.a - G.maxDeg - 1 ≤ G.shortfall) : G.HasClassSystem := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, G.maxDeg + k = G.a := ⟨G.a - G.maxDeg, by omega⟩
  obtain ⟨dA, dB⟩ := G.shortfall_eq hab
  let J : Fin G.a → Fin G.b → Prop := fun x y => ¬ G.adj x y
  let δA : Fin G.a → ℕ := fun x => G.deficiency (Sum.inl x)
  let δB : Fin G.b → ℕ := fun y => G.deficiency (Sum.inr y)
  have dA : G.shortfall = ∑ x, δA x := dA
  have dB : G.shortfall = ∑ y, δB y := dB
  have jA : ∀ x : Fin G.a, G.compl.deg (Sum.inl x) = k + δA x := fun x => by
    have h1 := G.compl_deg_add_maxDeg_inl x
    change G.compl.deg (Sum.inl x) = k + G.deficiency (Sum.inl x)
    omega
  have jB : ∀ y : Fin G.b, G.compl.deg (Sum.inr y) = k + δB y := fun y => by
    have h1 := G.compl_deg_add_maxDeg_inr y
    change G.compl.deg (Sum.inr y) = k + G.deficiency (Sum.inr y)
    omega
  have hX : ∀ x, (Finset.univ.filter fun y => J x y).card = k + δA x := fun x => by
    refine Eq.trans ?_ ((G.compl_deg_inl' x).symm.trans (jA x))
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hY : ∀ y, (Finset.univ.filter fun x => J x y).card = k + δB y := fun y => by
    refine Eq.trans ?_ ((G.compl_deg_inr' y).symm.trans (jB y))
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hΔX : ∀ x, 100000 * (k + δA x) ≤ G.a := fun x => by
    exact (Nat.mul_le_mul_left _ (jA x).ge).trans ((hG.inl x).trans hab.ge)
  have hΔY : ∀ y, 100000 * (k + δB y) ≤ G.a := fun y =>
    (Nat.mul_le_mul_left _ (jB y).ge).trans (hG.inr y)
  have hkn : 100000 * k ≤ G.a := le_trans (by omega) (hΔX ⟨0, G.a_pos⟩)
  obtain ⟨u, α, β, M, f, g, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    exists_base J (h := k) (by omega) (by simpa using hab) δA δB hX hY (by rw [← dA]; omega)
      (by rw [← dB]; omega)
  rw [Fintype.card_fin] at p3
  rw [← dB] at p2 p6
  rw [← dA] at p6
  have hud : u ≤ G.shortfall := le_trans (by nlinarith) p2
  by_cases hu : k ≤ u + 1
  · -- the first partition has few enough classes
    let L : Finset ((Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ)) := M.disjSum
      ((Finset.range ((α + 1) / 2)).disjSum (Finset.range ((β + 1) / 2)))
    let F : G.V → (Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ) := Sum.elim f g
    have oA : ∀ c, G.ownA F c = (Finset.univ.filter fun x => f x = c).card := fun _ => rfl
    have oB : ∀ c, G.ownB F c = (Finset.univ.filter fun x => g x = c).card := fun _ => rfl
    have zA : ∀ i, G.ownA F (Sum.inr (Sum.inr i)) = 0 := fun i => by
      rw [oA, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      rcases p7 x with ⟨c, -, e⟩ | ⟨c, -, e⟩ <;> rw [e] at hx <;> cases hx
    have zB : ∀ i, G.ownB F (Sum.inr (Sum.inl i)) = 0 := fun i => by
      rw [oB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      rcases p8 x with ⟨c, -, e⟩ | ⟨c, -, e⟩ <;> rw [e] at hx <;> cases hx
    have zM : ∀ c ∉ M, G.ownA F (Sum.inl c) = 0 ∧ G.ownB F (Sum.inl c) = 0 := fun c hc => by
      rw [oA, oB, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      constructor
      · intro x _ hx
        rcases p7 x with ⟨c', h', e⟩ | ⟨c', -, e⟩ <;> rw [e] at hx <;> cases hx
        exact hc h'
      · intro x _ hx
        rcases p8 x with ⟨c', h', e⟩ | ⟨c', -, e⟩ <;> rw [e] at hx <;> cases hx
        exact hc h'
    -- the possible shapes
    have shape : ∀ c, (0 < G.ownA F c ∧ 0 < G.ownB F c ∧ G.ownA F c + G.ownB F c ≤ 3) ∨
        (G.ownA F c ≤ 2 ∧ G.ownB F c = 0) ∨ (G.ownA F c = 0 ∧ G.ownB F c ≤ 2) := by
      rintro (c | (i | i))
      · by_cases hc : c ∈ M
        · obtain ⟨q1, q2, q3, -⟩ := p6 c hc
          exact Or.inl ⟨q1, q2, q3⟩
        · obtain ⟨q1, q2⟩ := zM c hc
          exact Or.inr (Or.inl ⟨by omega, q2⟩)
      · exact Or.inr (Or.inl ⟨p9 i, zB i⟩)
      · exact Or.inr (Or.inr ⟨zA i, p10 i⟩)
    have twoA : ∀ c, G.ownA F c = G.ownB F c + 2 → ∃ i, c = Sum.inr (Sum.inl i) := by
      rintro (c | (i | i)) hc
      · by_cases hcM : c ∈ M
        · obtain ⟨q1, q2, q3, -⟩ := p6 c hcM
          change 0 < G.ownB F _ at q2
          change G.ownA F _ + G.ownB F _ ≤ 3 at q3
          omega
        · obtain ⟨q1, q2⟩ := zM c hcM
          omega
      · exact ⟨i, rfl⟩
      · rw [zA] at hc; omega
    have twoB : ∀ c, G.ownB F c = G.ownA F c + 2 → ∃ i, c = Sum.inr (Sum.inr i) := by
      rintro (c | (i | i)) hc
      · by_cases hcM : c ∈ M
        · obtain ⟨q1, q2, q3, -⟩ := p6 c hcM
          change 0 < G.ownA F _ at q1
          change G.ownA F _ + G.ownB F _ ≤ 3 at q3
          omega
        · obtain ⟨q1, q2⟩ := zM c hcM
          omega
      · rw [zB] at hc; omega
      · exact ⟨i, rfl⟩
    refine hasClassSystem_of_shapes hab L ?_ F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_range, Finset.card_range]
      rcases Nat.eq_zero_or_pos α with h0 | h0 <;> rcases Nat.eq_zero_or_pos β with h0' | h0'
      · omega
      · have := (p5 h0').1; omega
      · have := (p4 h0).1; omega
      · have := (p4 h0).1; have := (p5 h0').1; omega
    · rintro (x | y)
      · change f x ∈ L
        rcases p7 x with ⟨c, hc, e⟩ | ⟨c, hc, e⟩ <;> rw [e]
        · exact Finset.inl_mem_disjSum.2 hc
        · exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 hc))
      · change g y ∈ L
        rcases p8 y with ⟨c, hc, e⟩ | ⟨c, hc, e⟩ <;> rw [e]
        · exact Finset.inl_mem_disjSum.2 hc
        · exact Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 hc))
    · exact fun x y hxy he => p1 x y he hxy
    · have : M.card ≤ (L.filter fun c => 0 < G.ownA F c ∧ 0 < G.ownB F c).card := by
        rw [← Finset.card_map Embedding.inl]
        refine Finset.card_le_card fun c hc => ?_
        obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hc
        exact Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 hc', (p6 c hc').1, (p6 c hc').2.1⟩
      omega
    · intro c; have := shape c; omega
    · intro c; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro y hy
      rcases p8 y with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · have e' : F (Sum.inr y) = Sum.inl c := e
        rw [e'] at hy
        obtain ⟨q1, q2, q3, q4, -⟩ := p6 c hc
        refine q4 ?_ y e
        change G.ownA F _ = 2
        change 0 < G.ownB F _ at q2
        change G.ownA F _ + G.ownB F _ ≤ 3 at q3
        omega
      · have e' : F (Sum.inr y) = Sum.inr (Sum.inr c) := e
        rw [e', zA] at hy
        omega
    · intro x hx
      rcases p7 x with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · have e' : F (Sum.inl x) = Sum.inl c := e
        rw [e'] at hx
        obtain ⟨q1, q2, q3, -, q4⟩ := p6 c hc
        refine q4 ?_ x e
        change G.ownB F _ = 2
        change 0 < G.ownA F _ at q1
        change G.ownA F _ + G.ownB F _ ≤ 3 at q3
        omega
      · have e' : F (Sum.inl x) = Sum.inr (Sum.inl c) := e
        rw [e', zB] at hx
        omega
    · intro y₀ c hc
      obtain ⟨i, rfl⟩ := twoA c hc
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < G.ownA F (Sum.inr (Sum.inl i)) by omega)
      have hx : f x = _ := (Finset.mem_filter.1 hx).2
      have hα : 0 < α := by
        rcases p7 x with ⟨c, -, e⟩ | ⟨c, hc, -⟩
        · rw [e] at hx; cases hx
        · omega
      refine le_trans (Nat.add_le_add_right ?_ 1) ((p4 hα).2 y₀)
      have : (L.filter fun c => G.ownA F c = G.ownB F c + 2) ⊆
          (Finset.range ((α + 1) / 2)).image fun i => Sum.inr (Sum.inl i) := by
        intro c hc
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
        obtain ⟨j, rfl⟩ := twoA c h4
        exact Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h3))
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    · intro x₀ c hc
      obtain ⟨i, rfl⟩ := twoB c hc
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < G.ownB F (Sum.inr (Sum.inr i)) by omega)
      have hy : g y = _ := (Finset.mem_filter.1 hy).2
      have hβ : 0 < β := by
        rcases p8 y with ⟨c, -, e⟩ | ⟨c, hc, -⟩
        · rw [e] at hy; cases hy
        · omega
      refine le_trans (Nat.add_le_add_right ?_ 1) ((p5 hβ).2 x₀)
      have : (L.filter fun c => G.ownB F c = G.ownA F c + 2) ⊆
          (Finset.range ((β + 1) / 2)).image fun i => Sum.inr (Sum.inr i) := by
        intro c hc
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
        obtain ⟨j, rfl⟩ := twoB c h4
        exact Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h3))
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
  · -- all classes are stars, and single edges are dissolved
    have hα : α = 0 := by
      by_contra h0
      have := (p4 (Nat.pos_of_ne_zero h0)).1
      omega
    have hβ : β = 0 := by
      by_contra h0
      have := (p5 (Nat.pos_of_ne_zero h0)).1
      omega
    subst hα hβ
    have m1 : ∀ x, ∃ c ∈ M, f x = Sum.inl c := fun x => (p7 x).resolve_right fun ⟨i, hi, _⟩ => by
      omega
    have m2 : ∀ x, ∃ c ∈ M, g x = Sum.inl c := fun x => (p8 x).resolve_right fun ⟨i, hi, _⟩ => by
      omega
    let M₁ : Finset ((Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ)) := M.map Embedding.inl
    have n1 : ∀ x, f x ∈ M₁ := fun x => by
      obtain ⟨c, hc, e⟩ := m1 x
      rw [e]; exact Finset.mem_map_of_mem _ hc
    have n2 : ∀ x, g x ∈ M₁ := fun x => by
      obtain ⟨c, hc, e⟩ := m2 x
      rw [e]; exact Finset.mem_map_of_mem _ hc
    let s : (Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ) → ℕ := fun c => (Finset.univ.filter fun x => f x = c).card
    let t : (Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ) → ℕ := fun c => (Finset.univ.filter fun x => g x = c).card
    have hs : ∀ c ∈ M₁, 0 < s c ∧ 0 < t c ∧ s c + t c ≤ 3 ∧
        (s c = 2 → ∀ y, g y = c → δB y < G.shortfall) ∧
        (t c = 2 → ∀ x, f x = c → δA x < G.shortfall) := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hc
      exact p6 c' hc'
    have z : ∀ c ∉ M₁, s c = 0 ∧ t c = 0 := fun c hc => by
      constructor
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x _ rfl
        exact hc (n1 x)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x _ rfl
        exact hc (n2 x)
    have hM₁ : M₁.card = M.card := Finset.card_map _
    have q1 : (M₁.filter fun c => s c = 2).card = u := by
      have e1 : G.a = ∑ c ∈ M₁, s c := by
        have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := M₁)
          fun x _ => n1 x
        rwa [Finset.card_univ, Fintype.card_fin] at this
      have e2 : ∑ c ∈ M₁, s c = M₁.card + (M₁.filter fun c => s c = 2).card := by
        rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have := hs c hc
        split_ifs <;> omega
      omega
    have q2 : (M₁.filter fun c => t c = 2).card = u := by
      have e1 : G.b = ∑ c ∈ M₁, t c := by
        have := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := M₁)
          fun x _ => n2 x
        rwa [Finset.card_univ, Fintype.card_fin] at this
      have e2 : ∑ c ∈ M₁, t c = M₁.card + (M₁.filter fun c => t c = 2).card := by
        rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have := hs c hc
        split_ifs <;> omega
      omega
    have one : ∀ {n : ℕ} (δ : Fin n → ℕ), G.shortfall = ∑ i, δ i →
        (Finset.univ.filter fun i => ¬ δ i < G.shortfall).card ≤ 1 := by
      intro n δ hδ
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      by_contra hne
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      have := Finset.add_le_sum (f := δ) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ j) hne
      omega
    let U : Finset ((Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ)) :=
      ((M₁.filter fun c => s c = 2) ∪ (M₁.filter fun c => t c = 2)) ∪
        ((Finset.univ.filter fun i => ¬ δB i < G.shortfall).image g ∪
          (Finset.univ.filter fun i => ¬ δA i < G.shortfall).image f)
    have hU : U.card ≤ 2 * (u + 1) := by
      have k1 := Finset.card_union_le ((M₁.filter fun c => s c = 2) ∪ (M₁.filter fun c => t c = 2))
        ((Finset.univ.filter fun i => ¬ δB i < G.shortfall).image g ∪
          (Finset.univ.filter fun i => ¬ δA i < G.shortfall).image f)
      have k2 := Finset.card_union_le (M₁.filter fun c => s c = 2) (M₁.filter fun c => t c = 2)
      have k3 := Finset.card_union_le ((Finset.univ.filter fun i => ¬ δB i < G.shortfall).image g)
        ((Finset.univ.filter fun i => ¬ δA i < G.shortfall).image f)
      have k4 := (Finset.card_image_le (f := g)).trans (one δB dB)
      have k5 := (Finset.card_image_le (f := f)).trans (one δA dA)
      refine k1.trans ?_
      omega
    have H : Grouping J δA δB M₁ U f g := by
      constructor
      · exact p1
      · exact n1
      · exact n2
      · exact fun c hc => (hs c hc).1
      · exact fun c hc => (hs c hc).2.1
      · intro c
        change s c ≤ 2
        by_cases hc : c ∈ M₁
        · have := hs c hc; omega
        · have := z c hc; omega
      · intro c
        change t c ≤ 2
        by_cases hc : c ∈ M₁
        · have := hs c hc; omega
        · have := z c hc; omega
      · intro c h1 _ y hy
        rw [← dB]
        exact (hs c (hy ▸ n2 y)).2.2.2.1 h1 y hy
      · intro c h1 _ y hy
        rw [← dA]
        exact (hs c (hy ▸ n1 y)).2.2.2.2 h1 y hy
      · intro c hc hcU
        simp only [U, Finset.mem_union, not_or] at hcU
        obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hcU
        have v1 : s c ≠ 2 := fun h => u1 (Finset.mem_filter.2 ⟨hc, h⟩)
        have v2 : t c ≠ 2 := fun h => u2 (Finset.mem_filter.2 ⟨hc, h⟩)
        have := hs c hc
        refine ⟨show s c = 1 by omega, show t c = 1 by omega, fun y hy => ?_, fun x hx => ?_⟩
        · rw [← dB]
          by_contra h0
          exact u3 (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩, hy⟩)
        · rw [← dA]
          by_contra h0
          exact u4 (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩, hx⟩)
    obtain ⟨L, U', f', g', H', hL⟩ := H.iterate (n := G.a) (by omega) hX hY hΔX hΔY G.a_pos hkn
      (k - 1 - u) hU (by omega) (by omega)
    let F : G.V → (Fin G.b ⊕ Fin G.a) ⊕ (ℕ ⊕ ℕ) := Sum.elim f' g'
    have oA : ∀ c, G.ownA F c = (Finset.univ.filter fun x => f' x = c).card := fun _ => rfl
    have oB : ∀ c, G.ownB F c = (Finset.univ.filter fun x => g' x = c).card := fun _ => rfl
    have shape : ∀ c, (0 < G.ownA F c ∧ 0 < G.ownB F c ∧ G.ownA F c ≤ 2 ∧ G.ownB F c ≤ 2) ∨
        (G.ownA F c = 0 ∧ G.ownB F c = 0) := by
      intro c
      by_cases hc : c ∈ L
      · exact Or.inl ⟨H'.posX c hc, H'.posY c hc, H'.leX c, H'.leY c⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rw [oA, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro x _ rfl
          exact hc (H'.memX x)
        · rw [oB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro x _ rfl
          exact hc (H'.memY x)
    refine hasClassSystem_of_shapes hab L (by omega) F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (x | y)
      exacts [H'.memX x, H'.memY y]
    · exact fun x y hxy he => H'.adj x y he hxy
    · rw [Finset.filter_true_of_mem fun c hc => ⟨H'.posX c hc, H'.posY c hc⟩]
      omega
    · intro c; have := shape c; omega
    · intro c; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro c _; have := shape c; omega
    · intro y hy
      have hy : G.ownB F (g' y) < G.ownA F (g' y) := hy
      have := shape (g' y)
      rw [dB]
      exact H'.freeY (g' y) (show G.ownA F (g' y) = 2 by omega)
        (show G.ownB F (g' y) = 1 by omega) y rfl
    · intro y hy
      have hy : G.ownA F (f' y) < G.ownB F (f' y) := hy
      have := shape (f' y)
      rw [dA]
      exact H'.freeX (f' y) (show G.ownB F (f' y) = 2 by omega)
        (show G.ownA F (f' y) = 1 by omega) y rfl
    · intro _ c hc; have := shape c; omega
    · intro _ c hc; have := shape c; omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
