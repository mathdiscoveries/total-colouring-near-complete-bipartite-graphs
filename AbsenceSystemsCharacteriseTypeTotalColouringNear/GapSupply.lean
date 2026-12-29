/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes

/-! # The supplies in the proof of (4a)

The check of the condition (F) for classes with excess at most two, and the class system that
results from a colouring with such classes. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

/-- A supply for the demands `t c ≤ 2`. The element `i` lies in the class `g i` and serves at most
`δ i` classes, but not its own one. -/
theorem exists_supply {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (g : I → K) (δ : I → ℕ) (t : K → ℕ) (h1 : ∑ c, t c ≤ ∑ i, δ i) (h2 : ∀ c, t c ≤ 2)
    (h3 : ∀ i, t (g i) ≤ 1) (h4 : ∀ i i', g i = g i' → t (g i) = 1 → i = i')
    (h5 : ∀ i, t (g i) = 1 → δ i < ∑ i, δ i)
    (h6 : ∀ i₀ c, t c = 2 → (Finset.univ.filter fun c => t c = 2).card + 1 ≤
      ∑ i ∈ Finset.univ.erase i₀, δ i) :
    ∃ S : I → Finset K, (∀ i, g i ∉ S i) ∧ (∀ i, (S i).card ≤ δ i) ∧
      ∀ c, (Finset.univ.filter fun i => c ∈ S i).card = t c := by
  classical
  suffices h : ∀ W : Finset K, ∑ c ∈ W, t c ≤
      ∑ i, min (δ i) (W.filter fun c => g i ≠ c).card by
    obtain ⟨S, hS1, hS2, hS3⟩ := exists_matrix (fun i c => g i ≠ c) δ t h
    exact ⟨S, fun i hi => hS2 i _ hi rfl, hS1, hS3⟩
  intro W
  -- only the classes with positive demand matter
  let W' := W.filter fun c => 0 < t c
  let m : I → ℕ := fun i => (W'.filter fun c => g i ≠ c).card
  have hm : ∀ i, m i ≤ (W.filter fun c => g i ≠ c).card := fun i =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hW : ∑ c ∈ W, t c = ∑ c ∈ W', t c := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hc' => ?_).symm
    by_contra h0
    exact hc' (Finset.mem_filter.2 ⟨hc, Nat.pos_of_ne_zero h0⟩)
  rw [hW]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => min_le_min_left (δ i) (hm i))
  let Z := W'.filter fun c => t c = 2
  have hdem : ∑ c ∈ W', t c = W'.card + Z.card := by
    rw [Finset.card_eq_sum_ones W', show Z.card = ∑ c ∈ W', if t c = 2 then 1 else 0 from
      Finset.card_filter _ _, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have := (Finset.mem_filter.1 hc).2
    have := h2 c
    split_ifs <;> omega
  have hZW : Z.card ≤ W'.card := Finset.card_filter_le _ _
  have hZ : Z.card ≤ (Finset.univ.filter fun c => t c = 2).card :=
    Finset.card_le_card fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hc).2⟩
  have hm1 : ∀ i, m i = if g i ∈ W' then W'.card - 1 else W'.card := by
    intro i
    change (W'.filter fun c => g i ≠ c).card = _
    rw [Finset.filter_ne]
    split_ifs with h
    · exact Finset.card_erase_of_mem h
    · rw [Finset.erase_eq_of_notMem h]
  have hdem' : ∑ c ∈ W', t c ≤ ∑ i, δ i :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans h1
  by_cases ha : ∃ i₀, m i₀ < δ i₀
  · obtain ⟨i₀, ha⟩ := ha
    have e0 : ∑ i, min (δ i) (m i) = m i₀ + ∑ i ∈ Finset.univ.erase i₀, min (δ i) (m i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), min_eq_right ha.le]
    have hown : ∀ i, g i ∈ W' → t (g i) = 1 := fun i hi => by
      have := (Finset.mem_filter.1 hi).2
      have := h3 i
      omega
    by_cases hb : ∃ i₁ ∈ Finset.univ.erase i₀, m i₁ < δ i₁
    · obtain ⟨i₁, hi₁, hb⟩ := hb
      have hne := Finset.ne_of_mem_erase hi₁
      have e1 : m i₁ ≤ ∑ i ∈ Finset.univ.erase i₀, min (δ i) (m i) := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₁)
        exact le_min hb.le le_rfl
      have k0 := hm1 i₀
      have k1 := hm1 i₁
      have k2 : g i₀ ∈ W' → Z.card + 1 ≤ W'.card := by
        intro h
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => ?_⟩
        have := (Finset.mem_filter.1 (hs h)).2
        have := hown _ h
        omega
      have k3 : g i₁ ∈ W' → Z.card + 1 ≤ W'.card := by
        intro h
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => ?_⟩
        have := (Finset.mem_filter.1 (hs h)).2
        have := hown _ h
        omega
      have k4 : g i₀ ∈ W' → g i₁ ∈ W' → Z.card + 2 ≤ W'.card := by
        intro h h'
        have h7 : g i₀ ≠ g i₁ := fun e => hne (h4 _ _ e (hown _ h)).symm
        rw [← Finset.card_pair h7, add_comm, ← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
          intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact h
          · exact Finset.mem_singleton.1 hc ▸ h'
        · rw [Finset.disjoint_left]
          intro c hc hz
          have hz := (Finset.mem_filter.1 hz).2
          rcases Finset.mem_insert.1 hc with rfl | hc
          · have := hown _ h; omega
          · rw [Finset.mem_singleton.1 hc] at hz
            have := hown _ h'; omega
      rw [hdem, e0]
      by_cases p0 : g i₀ ∈ W' <;> by_cases p1 : g i₁ ∈ W' <;>
        simp only [p0, p1, ite_true, ite_false, true_imp_iff] at k0 k1 k2 k3 k4 <;> omega
    · push Not at hb
      have e1 : ∑ i ∈ Finset.univ.erase i₀, min (δ i) (m i) = ∑ i ∈ Finset.univ.erase i₀, δ i :=
        Finset.sum_congr rfl fun i hi => min_eq_left (hb i hi)
      have e2 := Finset.add_sum_erase Finset.univ δ (Finset.mem_univ i₀)
      have k0 := hm1 i₀
      rw [hdem, e0, e1]
      rcases Nat.eq_zero_or_pos Z.card with hz | hz
      · by_cases p0 : g i₀ ∈ W'
        · have := h5 i₀ (hown _ p0)
          rw [ite_eq_left p0] at k0
          omega
        · rw [ite_eq_right p0] at k0
          omega
      · obtain ⟨c, hc⟩ := Finset.card_pos.1 hz
        have := h6 i₀ c (Finset.mem_filter.1 hc).2
        split_ifs at k0 <;> omega
  · push Not at ha
    rw [Finset.sum_congr rfl fun i _ => min_eq_left (ha i)]
    exact hdem'

namespace BipGraph
variable {G : BipGraph}

/-- The last step of (4a). The hypotheses `a1` to `b3` describe the forms of the classes in that proof:
balanced, or an excess of one with a single vertex or none on the smaller side, or a pair on one side.
The hypotheses `hd` and `a4` to `b5` are what the two supplies need. -/
theorem hasClassSystem_of_shapes (hab : G.a = G.b) {K : Type*} [DecidableEq K] (L : Finset K)
    (hL : L.card ≤ G.maxDeg + 1) (f : G.V → K) (hfL : ∀ v, f v ∈ L)
    (hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y))
    (hd : G.a ≤ (L.filter fun c => 0 < G.ownA f c ∧ 0 < G.ownB f c).card + G.shortfall)
    (a1 : ∀ c, G.ownA f c ≤ G.ownB f c + 2) (b1 : ∀ c, G.ownB f c ≤ G.ownA f c + 2)
    (a2 : ∀ c, G.ownA f c = G.ownB f c + 2 → G.ownB f c = 0)
    (b2 : ∀ c, G.ownB f c = G.ownA f c + 2 → G.ownA f c = 0)
    (a3 : ∀ c, G.ownA f c = G.ownB f c + 1 → G.ownB f c ≤ 1)
    (b3 : ∀ c, G.ownB f c = G.ownA f c + 1 → G.ownA f c ≤ 1)
    (a4 : ∀ y, G.ownB f (f (Sum.inr y)) < G.ownA f (f (Sum.inr y)) →
      G.deficiency (Sum.inr y) < G.shortfall)
    (b4 : ∀ x, G.ownA f (f (Sum.inl x)) < G.ownB f (f (Sum.inl x)) →
      G.deficiency (Sum.inl x) < G.shortfall)
    (a5 : ∀ y₀ c, G.ownA f c = G.ownB f c + 2 →
      (L.filter fun c => G.ownA f c = G.ownB f c + 2).card + 1 ≤
        ∑ y ∈ Finset.univ.erase y₀, G.deficiency (Sum.inr y))
    (b5 : ∀ x₀ c, G.ownB f c = G.ownA f c + 2 →
      (L.filter fun c => G.ownB f c = G.ownA f c + 2).card + 1 ≤
        ∑ x ∈ Finset.univ.erase x₀, G.deficiency (Sum.inl x)) : G.HasClassSystem := by
  classical
  let f' : G.V → L := fun v => ⟨f v, hfL v⟩
  have oA : ∀ c : L, G.ownA f' c = G.ownA f c.1 := fun c => by simp [ownA, f', Subtype.ext_iff]
  have oB : ∀ c : L, G.ownB f' c = G.ownB f c.1 := fun c => by simp [ownB, f', Subtype.ext_iff]
  have hs := G.shortfall_eq hab
  have eA : ∑ c : L, G.ownA f' c = G.a := G.sum_ownA f'
  have eB : ∑ c : L, G.ownB f' c = G.b := G.sum_ownB f'
  have hmin : (L.filter fun c => 0 < G.ownA f c ∧ 0 < G.ownB f c).card ≤
      ∑ c : L, min (G.ownA f' c) (G.ownB f' c) := by
    rw [Finset.card_filter, ← Finset.sum_coe_sort L]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [oA, oB]
    split_ifs <;> omega
  have tA : ∑ c : L, (G.ownA f' c - G.ownB f' c) ≤ G.shortfall := by
    have : ∑ c : L, min (G.ownA f' c) (G.ownB f' c) + ∑ c : L, (G.ownA f' c - G.ownB f' c) =
        G.a := by
      rw [← eA, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by omega
    omega
  have tB : ∑ c : L, (G.ownB f' c - G.ownA f' c) ≤ G.shortfall := by
    have : ∑ c : L, min (G.ownA f' c) (G.ownB f' c) + ∑ c : L, (G.ownB f' c - G.ownA f' c) =
        G.b := by
      rw [← eB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by omega
    omega
  have cA : ∀ p : ℕ → ℕ → Prop, ∀ [∀ m n, Decidable (p m n)],
      (Finset.univ.filter fun c : L => p (G.ownA f' c) (G.ownB f' c)).card =
        (L.filter fun c => p (G.ownA f c) (G.ownB f c)).card := by
    intro p _
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort L]
    exact Finset.sum_congr rfl fun c _ => by rw [oA, oB]
  obtain ⟨SB, hB1, hB2, hB3⟩ := exists_supply (fun y : Fin G.b => f' (Sum.inr y))
    (fun y => G.deficiency (Sum.inr y)) (fun c => G.ownA f' c - G.ownB f' c)
    (tA.trans hs.2.le) (fun c => by rw [oA, oB]; have := a1 c.1; omega) (fun y => by
      rw [oA, oB]
      have h1 : 0 < G.ownB f (f (Sum.inr y)) :=
        Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      have h2 := a1 (f (Sum.inr y))
      have h3 := a2 (f (Sum.inr y))
      change G.ownA f (f (Sum.inr y)) - G.ownB f (f (Sum.inr y)) ≤ 1
      omega) (fun y y' he ht => by
      rw [oA, oB] at ht
      change G.ownA f (f (Sum.inr y)) - G.ownB f (f (Sum.inr y)) = 1 at ht
      have := a3 (f (Sum.inr y)) (by omega)
      exact Finset.card_le_one.1 this y (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) y'
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg Subtype.val he).symm⟩)) (fun y ht => by
      rw [oA, oB] at ht
      change G.ownA f (f (Sum.inr y)) - G.ownB f (f (Sum.inr y)) = 1 at ht
      rw [← hs.2]
      exact a4 y (by omega)) (fun y₀ c ht => by
      rw [oA, oB] at ht
      refine le_trans (le_of_eq ?_) (a5 y₀ c.1 (by omega))
      rw [← cA fun m n => m = n + 2]
      congr 2
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)
  obtain ⟨SA, hA1, hA2, hA3⟩ := exists_supply (fun x : Fin G.a => f' (Sum.inl x))
    (fun x => G.deficiency (Sum.inl x)) (fun c => G.ownB f' c - G.ownA f' c)
    (tB.trans hs.1.le) (fun c => by rw [oA, oB]; have := b1 c.1; omega) (fun y => by
      rw [oA, oB]
      have h1 : 0 < G.ownA f (f (Sum.inl y)) :=
        Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      have h2 := b1 (f (Sum.inl y))
      have h3 := b2 (f (Sum.inl y))
      change G.ownB f (f (Sum.inl y)) - G.ownA f (f (Sum.inl y)) ≤ 1
      omega) (fun y y' he ht => by
      rw [oA, oB] at ht
      change G.ownB f (f (Sum.inl y)) - G.ownA f (f (Sum.inl y)) = 1 at ht
      have := b3 (f (Sum.inl y)) (by omega)
      exact Finset.card_le_one.1 this y (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) y'
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg Subtype.val he).symm⟩)) (fun y ht => by
      rw [oA, oB] at ht
      change G.ownB f (f (Sum.inl y)) - G.ownA f (f (Sum.inl y)) = 1 at ht
      rw [← hs.1]
      exact b4 y (by omega)) (fun y₀ c ht => by
      rw [oA, oB] at ht
      refine le_trans (le_of_eq ?_) (b5 y₀ c.1 (by omega))
      rw [← cA fun m n => n = m + 2]
      congr 2
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)
  refine hasClassSystem_of_supplies (by rwa [Fintype.card_coe]) f' (Sum.elim SA SB)
    (fun x y h he => hf x y h (congrArg Subtype.val he)) ?_ ?_ ?_ ?_
  · rintro (x | y)
    exacts [hA1 x, hB1 y]
  · rintro (x | y)
    exacts [hA2 x, hB2 y]
  · intro c
    have : G.holdB (Sum.elim SA SB) c = _ := hB3 c
    omega
  · intro c
    have : G.holdA (Sum.elim SA SB) c = _ := hA3 c
    omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
