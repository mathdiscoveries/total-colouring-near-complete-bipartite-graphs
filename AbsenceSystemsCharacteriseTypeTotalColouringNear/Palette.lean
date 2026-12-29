/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Triangles

/-! # The palette theorem

Part (1), from the cited theorem on triangle decompositions. The three parts are `A`, `B` and the
colours. A vertex `v` is joined to the colours outside `P v`. A triangle decomposition of this graph
is an edge colouring with exactly the prescribed absences. -/
@[expose] public section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Triangles

variable {G : BipGraph} {q : ℕ} {P : G.V → Finset (Fin q)}

/-- Adjacency in the graph on `A`, `B` and the colours. -/
def Link (G : BipGraph) {q : ℕ} (P : G.V → Finset (Fin q)) : G.V ⊕ Fin q → G.V ⊕ Fin q → Prop
  | .inl (.inl x), .inl (.inr y) => G.adj x y
  | .inl (.inr y), .inl (.inl x) => G.adj x y
  | .inl v, .inr c => c ∉ P v
  | .inr c, .inl v => c ∉ P v
  | _, _ => False

/-- The graph on `A`, `B` and the colours. -/
def link (G : BipGraph) {q : ℕ} (P : G.V → Finset (Fin q)) : SimpleGraph (G.V ⊕ Fin q) where
  Adj := Link G P
  symm := ⟨by rintro ((x | y) | c) ((x' | y') | c') h <;> exact h⟩
  loopless := ⟨by rintro ((x | y) | c) h <;> exact h⟩

/-- The three parts. -/
def part (G : BipGraph) (q : ℕ) : G.V ⊕ Fin q → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

theorem part_ne (u v : G.V ⊕ Fin q) (h : (link G P).Adj u v) : part G q u ≠ part G q v := by
  rcases u with (x | y) | c <;> rcases v with (x' | y') | c' <;>
    first | exact h.elim | (simp [part])

theorem card_filter_link (r : G.V ⊕ Fin q → Prop) [DecidablePred r] :
    (Finset.univ.filter r).card = (Finset.univ.filter fun x => r (.inl (.inl x))).card +
      (Finset.univ.filter fun y => r (.inl (.inr y))).card +
        (Finset.univ.filter fun c => r (.inr c)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- A vertex in a triangle of the decomposition, opposite to an edge. -/
theorem exists_third {W : Type} [DecidableEq W] {H : SimpleGraph W} {t : Finset W}
    (ht : H.IsNClique 3 t) {u v : W} (hu : u ∈ t) (hv : v ∈ t) :
    ∃ w ∈ t, H.Adj u w ∧ H.Adj v w := by
  obtain ⟨h1, h2⟩ := (SimpleGraph.isNClique_iff _).1 ht
  obtain ⟨w, hw⟩ : ((t.erase u).erase v).Nonempty := by
    rw [← Finset.card_pos]
    have a1 := Finset.pred_card_le_card_erase (s := t) (a := u)
    have a2 := Finset.pred_card_le_card_erase (s := t.erase u) (a := v)
    omega
  simp only [Finset.mem_erase] at hw
  exact ⟨w, hw.2.2, h1 hu hw.2.2 (Ne.symm hw.2.1), h1 hv hw.2.2 (Ne.symm hw.1)⟩

/-- A triangle decomposition of `link G P` is an edge colouring that realises `P`. -/
theorem realises_of_dec (hq : 0 < q) (h : Dec (link G P)) : G.RealisesAbsences q P := by
  classical
  obtain ⟨T, hT1, hT2⟩ := h
  have hcl : ∀ t ∈ T, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → (link G P).Adj u v := fun t ht u hu v hv huv =>
    ((SimpleGraph.isNClique_iff _).1 (hT1 t ht)).1 hu hv huv
  have hun : ∀ t ∈ T, ∀ t' ∈ T, ∀ u v, u ≠ v → u ∈ t → v ∈ t → u ∈ t' → v ∈ t' → t = t' :=
    fun t ht t' ht' u v huv h1 h2 h3 h4 =>
      (hT2 u v (hcl t ht u h1 v h2 huv)).unique ⟨ht, h1, h2⟩ ⟨ht', h3, h4⟩
  have hcol : ∀ x y, G.adj x y → ∃ c, ∃ t ∈ T, .inl (.inl x) ∈ t ∧ .inl (.inr y) ∈ t ∧
      (.inr c : G.V ⊕ Fin q) ∈ t := by
    intro x y hxy
    obtain ⟨t, ⟨ht, h1, h2⟩, -⟩ := hT2 (.inl (.inl x)) (.inl (.inr y)) hxy
    obtain ⟨w, hw, h3, h4⟩ := exists_third (hT1 t ht) h1 h2
    rcases w with (x' | y') | c
    · exact h3.elim
    · exact h4.elim
    · exact ⟨c, t, ht, h1, h2, hw⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  choose! col t ht h1 h2 h3 using hcol
  refine BipGraph.realises_of_table col ?_ ?_ ?_ ?_
  · intro x y y' hy hy' hne he
    have h4 := h3 x y hy
    rw [he] at h4
    have := hun _ (ht x y hy) _ (ht x y' hy') _ _ (by simp) (h1 x y hy) h4 (h1 x y' hy')
      (h3 x y' hy')
    exact hcl _ (ht x y hy) _ (h2 x y hy) _ (this ▸ h2 x y' hy') (by simpa using hne)
  · intro x x' y hx hx' hne he
    have h4 := h3 x y hx
    rw [he] at h4
    have := hun _ (ht x y hx) _ (ht x' y hx') _ _ (by simp) (h2 x y hx) h4 (h2 x' y hx')
      (h3 x' y hx')
    exact hcl _ (ht x y hx) _ (h1 x y hx) _ (this ▸ h1 x' y hx') (by simpa using hne)
  · intro x k
    constructor
    · rintro hk y hy rfl
      exact hcl _ (ht x y hy) _ (h1 x y hy) _ (h3 x y hy) (by simp) hk
    · intro h
      by_contra hk
      obtain ⟨s, ⟨hs, k1, k2⟩, -⟩ := hT2 (.inl (.inl x)) (.inr k) hk
      obtain ⟨w, hw, k3, k4⟩ := exists_third (hT1 s hs) k1 k2
      rcases w with (x' | y) | c
      · exact k3.elim
      · have hy : G.adj x y := k3
        have := hun _ (ht x y hy) _ hs _ _ (by simp) (h1 x y hy) (h2 x y hy) k1 hw
        refine hcl _ hs _ (this ▸ h3 x y hy) _ k2 ?_
        simpa using h y hy
      · exact k4.elim
  · intro y k
    constructor
    · rintro hk x hy rfl
      exact hcl _ (ht x y hy) _ (h2 x y hy) _ (h3 x y hy) (by simp) hk
    · intro h
      by_contra hk
      obtain ⟨s, ⟨hs, k1, k2⟩, -⟩ := hT2 (.inl (.inr y)) (.inr k) hk
      obtain ⟨w, hw, k3, k4⟩ := exists_third (hT1 s hs) k1 k2
      rcases w with (x | y') | c
      · have hy : G.adj x y := k3
        have := hun _ (ht x y hy) _ hs _ _ (by simp) (h1 x y hy) (h2 x y hy) hw k1
        refine hcl _ hs _ (this ▸ h3 x y hy) _ k2 ?_
        simpa using h x hy
      · exact k3.elim
      · exact k4.elim

theorem gone_eq {W : Type} [Fintype W] [DecidableEq W] (p : W → Fin 3) (S : Finset W) (v : W)
    (j k : Fin 3) (hj : j ≠ p v) (hkj : k ≠ j) (hkv : k ≠ p v) :
    gone p S v j + (S.filter fun w => p w = k).card =
      (Finset.univ.filter fun w => p w = k).card := by
  have h3 : ∀ i l j k : Fin 3, j ≠ i → k ≠ j → k ≠ i → (l ≠ j ∧ l ≠ i ↔ l = k) := by decide
  unfold gone
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    have := h3 (p v) (p w) j k hj hkj hkv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, this]
    tauto
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).1

/-! ## Degrees in the graph on `A`, `B` and the colours -/

section degrees
variable (G P)

theorem card_part (k : Fin 3) : (Finset.univ.filter fun w => part G q w = k).card =
    if k = 0 then G.a else if k = 1 then G.b else q := by
  rw [card_filter_link]
  fin_cases k <;> simp [part]

theorem nb_A_B (x : Fin G.a) :
    (nb (link G P) (part G q) (.inl (.inl x)) 1).card = G.deg (Sum.inl x) := by
  classical
  rw [nb, card_filter_link, BipGraph.deg_inl']
  simp [part, link, Link]

theorem nb_B_A (y : Fin G.b) :
    (nb (link G P) (part G q) (.inl (.inr y)) 0).card = G.deg (Sum.inr y) := by
  classical
  rw [nb, card_filter_link, BipGraph.deg_inr']
  simp [part, link, Link]

theorem nb_V_C (v : G.V) :
    (nb (link G P) (part G q) (.inl v) 2).card = q - (P v).card := by
  classical
  have : (nb (link G P) (part G q) (.inl v) 2).card = ((P v)ᶜ).card := by
    rw [nb, card_filter_link]
    rcases v with x | y
    · simp only [part, link, Link]
      simp [Finset.compl_eq_univ_sdiff, Finset.filter_notMem_eq_sdiff]
    · simp only [part, link, Link]
      simp [Finset.compl_eq_univ_sdiff, Finset.filter_notMem_eq_sdiff]
  rw [this, Finset.card_compl, Fintype.card_fin]

theorem nb_C_A (c : Fin q) :
    (nb (link G P) (part G q) (.inr c) 0).card = G.a - G.absentA P c := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
    (fun x => c ∈ P (Sum.inl x))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have : (nb (link G P) (part G q) (.inr c) 0).card =
      (Finset.univ.filter fun x : Fin G.a => c ∉ P (Sum.inl x)).card := by
    rw [nb, card_filter_link]
    simp [part, link, Link]
  rw [this, BipGraph.absentA]
  omega

theorem nb_C_B (c : Fin q) :
    (nb (link G P) (part G q) (.inr c) 1).card = G.b - G.absentB P c := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.b)))
    (fun x => c ∈ P (Sum.inr x))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have : (nb (link G P) (part G q) (.inr c) 1).card =
      (Finset.univ.filter fun x : Fin G.b => c ∉ P (Sum.inr x)).card := by
    rw [nb, card_filter_link]
    simp [part, link, Link]
  rw [this, BipGraph.absentB]
  omega

end degrees

theorem even3_link (hP : ∀ v, (P v).card = q - G.deg v) (hq : G.maxDeg ≤ q) (hb : G.Balanced P) :
    Even3 (link G P) (part G q) := by
  have hd : ∀ v, q - (P v).card = G.deg v := fun v => by
    have := G.deg_le_maxDeg v
    have := hP v
    omega
  have e0 : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide
  have e1 : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2 := by decide
  have e2 : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide
  rintro ((x | y) | c) j j' hj hj'
  · have a1 := nb_A_B G P x
    have a2 := (nb_V_C G P (Sum.inl x)).trans (hd _)
    rcases e0 j hj with rfl | rfl <;> rcases e0 j' hj' with rfl | rfl <;> omega
  · have a1 := nb_B_A G P y
    have a2 := (nb_V_C G P (Sum.inr y)).trans (hd _)
    rcases e1 j hj with rfl | rfl <;> rcases e1 j' hj' with rfl | rfl <;> omega
  · have a1 := nb_C_A G P c
    have a2 := nb_C_B G P c
    have a3 := hb c
    rcases e2 j hj with rfl | rfl <;> rcases e2 j' hj' with rfl | rfl <;> omega

end Triangles

open Triangles in
/-- Part (1) with the `n₀` of the written proof. -/
theorem paletteBound_of_threshold {m₀ : ℕ} (hm₀ : TriangleThreshold 0.008 m₀) :
    PaletteBound (max (10 ^ 12) (2 * m₀)) := by
  classical
  intro G hN q P h
  obtain ⟨hN1, hN2⟩ := max_le_iff.1 hN
  obtain ⟨h1, h2, h3, h4, h5, X, hX1, hX2, hX3⟩ := h
  -- the hypotheses as inequalities between natural numbers
  have d1 : ∀ v, 99 * G.N ≤ 100 * G.deg v := fun v => by
    have := h1 v
    have : (99 * G.N : ℚ) ≤ 100 * G.deg v := by linarith
    exact_mod_cast this
  have d2 : 100 * q ≤ 101 * G.N := by
    have : (100 * q : ℚ) ≤ 101 * G.N := by linarith
    exact_mod_cast this
  have d3 : 1000 * X.card ≤ G.N := by
    have : (1000 * X.card : ℚ) ≤ G.N := by linarith
    exact_mod_cast this
  have d4 : ∀ c, c ∉ X → 70 * G.absentA P c ≤ G.N ∧ 70 * G.absentB P c ≤ G.N := fun c hc => by
    obtain ⟨k1, k2⟩ := hX2 c hc
    have k3 : (70 * G.absentA P c : ℚ) ≤ G.N := by linarith
    have k4 : (70 * G.absentB P c : ℚ) ≤ G.N := by linarith
    exact ⟨by exact_mod_cast k3, by exact_mod_cast k4⟩
  have d5 : ∀ c ∈ X, G.a - G.absentA P c = 0 ∨ G.N ≤ 20 * (G.a - G.absentA P c) := fun c hc => by
    rcases hX3 c hc with k | k
    · exact Or.inl k
    · right
      have : (G.N : ℚ) ≤ 20 * ((G.a - G.absentA P c : ℕ) : ℚ) := by linarith
      exact_mod_cast this
  have d6 : G.a ≤ G.N := le_max_left _ _
  have d7 : G.b ≤ G.N := le_max_right _ _
  have d8 : ∀ x, G.deg (Sum.inl x) ≤ G.b := fun x => by have := G.compl_deg_inl x; omega
  have d9 : ∀ y, G.deg (Sum.inr y) ≤ G.a := fun y => by have := G.compl_deg_inr y; omega
  have d10 := (d1 (Sum.inr ⟨0, G.b_pos⟩)).trans (Nat.mul_le_mul_left _ (d9 _))
  have d11 := (d1 (Sum.inl ⟨0, G.a_pos⟩)).trans (Nat.mul_le_mul_left _ (d8 _))
  have d12 := (d1 (Sum.inr ⟨0, G.b_pos⟩)).trans (Nat.mul_le_mul_left _ (G.deg_le_maxDeg _))
  have hd : ∀ v, G.deg v ≤ q := fun v => (G.deg_le_maxDeg v).trans h2
  -- the numbers of non-neighbours in the graph on `A`, `B` and the colours
  have hev := even3_link h4 h2 h5
  have hinit := St.init hev
  have sz0 : (Finset.univ.filter fun w => part G q w = 0).card = G.a := card_part G 0
  have sz1 : (Finset.univ.filter fun w => part G q w = 1).card = G.b := card_part G 1
  have sz2 : (Finset.univ.filter fun w => part G q w = 2).card = q := card_part G 2
  have mAB : ∀ x, G.deg (Sum.inl x) + miss (link G P) (part G q) Finset.univ (.inl (.inl x)) 1 =
      G.b := fun x => by
    have := card_nb_add_miss hinit (.inl (.inl x)) 1
    rw [nb_A_B, sz1] at this
    exact this
  have mBA : ∀ y, G.deg (Sum.inr y) + miss (link G P) (part G q) Finset.univ (.inl (.inr y)) 0 =
      G.a := fun y => by
    have := card_nb_add_miss hinit (.inl (.inr y)) 0
    rw [nb_B_A, sz0] at this
    exact this
  have mVC : ∀ v, G.deg v + miss (link G P) (part G q) Finset.univ (.inl v) 2 = q := fun v => by
    have := card_nb_add_miss hinit (.inl v) 2
    rw [nb_V_C, sz2, h4] at this
    have := hd v
    omega
  have aA : ∀ c, G.absentA P c ≤ G.a := fun c => (Finset.card_filter_le _ _).trans (by simp)
  have aB : ∀ c, G.absentB P c ≤ G.b := fun c => (Finset.card_filter_le _ _).trans (by simp)
  have mCA : ∀ c, miss (link G P) (part G q) Finset.univ (.inr c) 0 = G.absentA P c := fun c => by
    have := card_nb_add_miss hinit (.inr c) 0
    rw [nb_C_A, sz0] at this
    have := aA c
    omega
  have mCB : ∀ c, miss (link G P) (part G q) Finset.univ (.inr c) 1 = G.absentB P c := fun c => by
    have := card_nb_add_miss hinit (.inr c) 1
    rw [nb_C_B, sz1] at this
    have := aB c
    omega
  -- first the exceptional colours are removed
  let F₁ : Finset (G.V ⊕ Fin q) := Finset.univ.filter fun w => ∀ c ∈ X, w ≠ .inr c
  have f0 : F₁.filter (fun w => part G q w = 0) = Finset.univ.filter fun w => part G q w = 0 := by
    ext w
    simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro hw c - rfl
    simp [part] at hw
  have f1 : F₁.filter (fun w => part G q w = 1) = Finset.univ.filter fun w => part G q w = 1 := by
    ext w
    simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro hw c - rfl
    simp [part] at hw
  have f2 : (F₁.filter fun w => part G q w = 2).card + X.card = q := by
    have e : F₁.filter (fun w => part G q w = 2) = (Finset.univ \ X).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sdiff, Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        rcases w with (x | y) | c
        · simp [part] at h2
        · simp [part] at h2
        · exact ⟨c, fun hc => h1 c hc rfl, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨fun d hd e => hc (Sum.inr_injective e ▸ hd), rfl⟩
    rw [e, Finset.card_map, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hF₁ : ∀ w, w ∈ Finset.univ \ F₁ → ∃ c ∈ X, w = .inr c := by
    intro w hw
    simp only [F₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hw
    push Not at hw
    exact hw
  obtain ⟨H₁, hS₁⟩ := St.removeAll part_ne F₁ _ Finset.univ (link G P) rfl (Finset.subset_univ _)
    hinit (by
      intro w hw
      obtain ⟨c, hc, rfl⟩ := hF₁ w hw
      refine ⟨G.N / 100 + G.N / 1000, ?_, ?_⟩
      · rintro ((x | y) | c') - j hadj hj hj'
        · have : j = 1 := by revert hj hj'; simp only [part]; revert j; decide
          subst this
          have g := gone_eq (part G q) F₁ (.inl (.inl x)) 1 2 (by simp [part]) (by decide)
            (by simp [part])
          rw [sz2] at g
          have := mAB x
          have := d1 (Sum.inl x)
          omega
        · have : j = 0 := by revert hj hj'; simp only [part]; revert j; decide
          subst this
          have g := gone_eq (part G q) F₁ (.inl (.inr y)) 0 2 (by simp [part]) (by decide)
            (by simp [part])
          rw [sz2] at g
          have := mBA y
          have := d1 (Sum.inr y)
          omega
        · exact hadj.elim
      · intro j hj
        have hj : j = 0 ∨ j = 1 := by revert hj; simp only [part]; revert j; decide
        have k1 := nb_C_A G P c
        have k2 := nb_C_B G P c
        have k3 := h5 c
        have k4 := aA c
        have k5 := aB c
        rcases d5 c hc with k | k
        · left
          rw [← Finset.card_eq_zero]
          rcases hj with rfl | rfl <;> omega
        · right
          rcases hj with rfl | rfl
          · have g := gone_eq (part G q) F₁ (.inr c) 0 1 (by simp [part]) (by decide)
              (by simp [part])
            rw [f1] at g
            rw [f0, sz0, mCA]
            omega
          · have g := gone_eq (part G q) F₁ (.inr c) 1 0 (by simp [part]) (by decide)
              (by simp [part])
            rw [f0] at g
            rw [f1, sz1, mCB]
            omega)
  -- then the three parts are cut down to the same size `m`
  let m := min (min G.a G.b) (q - X.card)
  have hm1 : m ≤ G.a := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ G.b := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ q - X.card := min_le_right _ _
  have hm4 : m = G.a ∨ m = G.b ∨ m = q - X.card := by
    rcases min_choice (min G.a G.b) (q - X.card) with e | e
    · rcases min_choice G.a G.b with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr (Or.inl (e.trans e'))
    · exact Or.inr (Or.inr e)
  have hsz : ∀ k, m ≤ (F₁.filter fun w => part G q w = k).card := by
    intro k
    have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases this k with rfl | rfl | rfl
    · rw [f0, sz0]; exact hm1
    · rw [f1, sz1]; exact hm2
    · omega
  choose U hU1 hU2 using fun k => Finset.exists_subset_card_eq (hsz k)
  let F : Finset (G.V ⊕ Fin q) := U 0 ∪ U 1 ∪ U 2
  have hUp : ∀ k, ∀ w ∈ U k, w ∈ F₁ ∧ part G q w = k := fun k w hw =>
    Finset.mem_filter.1 (hU1 k hw)
  have hFF : F ⊆ F₁ := by
    intro w hw
    simp only [F, Finset.mem_union] at hw
    rcases hw with (hw | hw) | hw
    · exact (hUp _ w hw).1
    · exact (hUp _ w hw).1
    · exact (hUp _ w hw).1
  have hFU : ∀ k, F.filter (fun w => part G q w = k) = U k := by
    intro k
    ext w
    simp only [Finset.mem_filter, F, Finset.mem_union]
    constructor
    · rintro ⟨(hw | hw) | hw, rfl⟩
      · rw [(hUp _ w hw).2]; exact hw
      · rw [(hUp _ w hw).2]; exact hw
      · rw [(hUp _ w hw).2]; exact hw
    · intro hw
      refine ⟨?_, (hUp _ w hw).2⟩
      have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases this k with rfl | rfl | rfl
      · exact Or.inl (Or.inl hw)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw
  have hFm : ∀ k, (F.filter fun w => part G q w = k).card = m := fun k => by rw [hFU, hU2]
  -- the bound on the numbers of non-neighbours, at most `0.031 N`
  have key : ∀ u ∈ F₁, ∀ j, j ≠ part G q u →
      miss (link G P) (part G q) Finset.univ u j + gone (part G q) F u j ≤ 31 * G.N / 1000 := by
    rintro ((x | y) | c) hu j hj
    · have hj : j = 1 ∨ j = 2 := by revert hj; simp only [part]; revert j; decide
      have := d1 (Sum.inl x)
      rcases hj with rfl | rfl
      · have g := gone_eq (part G q) F (.inl (.inl x)) 1 2 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz2, hFm] at g
        have := mAB x
        omega
      · have g := gone_eq (part G q) F (.inl (.inl x)) 2 1 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz1, hFm] at g
        have := mVC (Sum.inl x)
        omega
    · have hj : j = 0 ∨ j = 2 := by revert hj; simp only [part]; revert j; decide
      have := d1 (Sum.inr y)
      rcases hj with rfl | rfl
      · have g := gone_eq (part G q) F (.inl (.inr y)) 0 2 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz2, hFm] at g
        have := mBA y
        omega
      · have g := gone_eq (part G q) F (.inl (.inr y)) 2 0 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz0, hFm] at g
        have := mVC (Sum.inr y)
        omega
    · have hj : j = 0 ∨ j = 1 := by revert hj; simp only [part]; revert j; decide
      have hc : c ∉ X := fun hc => (Finset.mem_filter.1 hu).2 c hc rfl
      have := d4 c hc
      rcases hj with rfl | rfl
      · have g := gone_eq (part G q) F (.inr c) 0 1 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz1, hFm] at g
        have := mCA c
        omega
      · have g := gone_eq (part G q) F (.inr c) 1 0 (by simp [part]) (by decide)
          (by simp [part])
        rw [sz0, hFm] at g
        have := mCB c
        omega
  have hmN : 989 * G.N ≤ 1000 * m := by omega
  obtain ⟨H₂, hS₂⟩ := St.removeAll part_ne F _ F₁ H₁ rfl hFF hS₁ (by
    intro w hw
    refine ⟨31 * G.N / 1000, fun u hu j _ hj _ => key u hu j hj, fun j hj => Or.inr ?_⟩
    have := key w (Finset.mem_sdiff.1 hw).1 j hj
    rw [hFm]
    omega)
  refine realises_of_dec (by omega) (hS₂.finish part_ne hFm (hm₀ m (by omega)) fun v hv j hj => ?_)
  have k1 := card_nb_add_miss hS₂ v j
  have k2 := hS₂.miss_le v hv j hj
  have k3 := key v (hFF hv) j hj
  rw [hFm] at k1
  have k4 : 968 * m ≤ 1000 * (nb H₂ (part G q) v j).card := by omega
  have k5 : (968 * m : ℝ) ≤ 1000 * (nb H₂ (part G q) v j).card := by exact_mod_cast k4
  linarith

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
