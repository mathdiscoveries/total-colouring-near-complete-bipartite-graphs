/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.FullDegree
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The threshold for `h = 1`

Part (5a): for equal sides, `D = n - 1` and all deficiencies at most `d / 2` there is a class
system. Its classes are the edges of a largest matching of `J`, pairs of unmatched vertices, and
for an odd number of unmatched vertices one matching edge on each side is enlarged by a vertex. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace FullDegree

/-- The demands: two for a pair, one for an enlarged matching edge. -/
def demand (u : ℕ) : Fin (u / 2) ⊕ Fin (u % 2) → ℕ := Sum.elim (fun _ => 2) fun _ => 1

theorem sum_demand (u : ℕ) : ∑ j, demand u j = u := by
  simp only [demand, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem fin_mod_two {u : ℕ} (o o' : Fin (u % 2)) : o = o' := Fin.ext (by omega)

/-- The supply for pairs and enlarged edges, where the vertex `b o` lies in the enlarged edge `o`
and must not serve it. -/
theorem exists_half_supply {Y : Type*} [Fintype Y] [DecidableEq Y] (δ : Y → ℕ) (u : ℕ)
    (hd : u ≤ ∑ y, δ y) (hh : ∀ y, 2 * δ y ≤ ∑ y, δ y) (b : Fin (u % 2) → Y) :
    ∃ R : Y → Finset (Fin (u / 2) ⊕ Fin (u % 2)), (∀ y, (R y).card ≤ δ y) ∧
      (∀ o, .inr o ∉ R (b o)) ∧ ∀ j, (Finset.univ.filter fun y => j ∈ R y).card = demand u j := by
  classical
  obtain ⟨R, h1, h2, h3⟩ := exists_matrix (fun y j => ∀ o, j = Sum.inr o → y ≠ b o) δ (demand u)
    (by
      intro W
      set cnt : Y → ℕ := fun y =>
        (W.filter fun j => ∀ o : Fin (u % 2), j = Sum.inr o → y ≠ b o).card with hcnt
      change _ ≤ ∑ y, min (δ y) (cnt y)
      have w1 : W.card ≤ u / 2 + u % 2 := by simpa using Finset.card_le_univ W
      have w2 : (W.filter fun j => j.isRight).card ≤ 1 := by
        refine Finset.card_le_one.2 fun j hj j' hj' => ?_
        rcases j with j | j
        · simp at hj
        rcases j' with j' | j'
        · simp at hj'
        rw [fin_mod_two j j']
      have w3 : ∑ j ∈ W, demand u j + (W.filter fun j => j.isRight).card = 2 * W.card := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul,
          ← Finset.sum_const]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases j with j | j <;> simp [demand]
      have w4 : ∀ y, W.card ≤ cnt y + (W.filter fun j => j.isRight).card := by
        intro y
        rw [← Finset.card_filter_add_card_filter_not (s := W)
          (fun j => ∀ o : Fin (u % 2), j = Sum.inr o → y ≠ b o)]
        refine Nat.add_le_add_left (Finset.card_le_card fun j hj => ?_) _
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
        push Not at hj'
        obtain ⟨o, rfl, -⟩ := hj'
        exact Finset.mem_filter.2 ⟨hj, rfl⟩
      have w5 : ∀ y y', y ≠ y' → W.card ≤ cnt y ∨ W.card ≤ cnt y' := by
        intro y y' hne
        by_contra hn
        push Not at hn
        have key : ∀ y, cnt y < W.card → ∃ o, y = b o := by
          intro y hy
          by_contra hno
          push Not at hno
          have : W.filter (fun j => ∀ o : Fin (u % 2), j = Sum.inr o → y ≠ b o) = W :=
            Finset.filter_true_of_mem fun j _ o _ => hno o
          rw [hcnt] at hy
          simp only [this, lt_irrefl] at hy
        obtain ⟨o, ho⟩ := key y hn.1
        obtain ⟨o', ho'⟩ := key y' hn.2
        exact hne (by rw [ho, ho', fin_mod_two o o'])
      have w6 : ∑ j ∈ W, demand u j ≤ u :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ W)).trans (sum_demand u).le
      by_cases c1 : ∀ y, δ y < W.card
      · refine w6.trans (hd.trans (Finset.sum_le_sum fun y _ => ?_))
        have := c1 y
        have := w4 y
        omega
      push Not at c1
      obtain ⟨y1, hy1⟩ := c1
      by_cases c2 : ∃ y2, y2 ≠ y1 ∧ W.card ≤ δ y2
      · obtain ⟨y2, hne, hy2⟩ := c2
        have k1 : ∑ y ∈ {y1, y2}, min (δ y) (cnt y) ≤ ∑ y, min (δ y) (cnt y) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair hne.symm] at k1
        have k2 := w4 y1
        have k3 := w4 y2
        have k4 := w5 y1 y2 hne.symm
        omega
      · push Not at c2
        have k1 := Finset.add_sum_erase Finset.univ (fun y => min (δ y) (cnt y))
          (Finset.mem_univ y1)
        have k2 := Finset.add_sum_erase Finset.univ δ (Finset.mem_univ y1)
        have k3 : ∑ y ∈ Finset.univ.erase y1, δ y ≤
            ∑ y ∈ Finset.univ.erase y1, min (δ y) (cnt y) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have := c2 y (Finset.ne_of_mem_erase hy)
          have := w4 y
          omega
        have k4 := hh y1
        have k5 := w4 y1
        omega)
  exact ⟨R, h1, fun o ho => h2 _ _ ho o rfl rfl, h3⟩

end FullDegree

namespace BipGraph
variable {G : BipGraph}
open FullDegree

/-- Part (5a): `D = n - 1` and every deficiency is at most half of the shortfall. -/
theorem hasClassSystem_of_half (hab : G.a = G.b) (hD : G.maxDeg + 1 = G.a)
    (hhalf : ∀ v, (G.deficiency v : ℚ) ≤ G.shortfall / 2) : G.HasClassSystem := by
  classical
  obtain ⟨hd1, hd2⟩ := G.shortfall_eq hab
  have hh : ∀ v, 2 * G.deficiency v ≤ G.shortfall := fun v => by
    have : (2 * G.deficiency v : ℚ) ≤ G.shortfall := by have := hhalf v; linarith
    exact_mod_cast this
  have hJA : ∀ x, ∃ y, ¬ G.adj x y := by
    intro x
    have h1 := G.compl_deg_add_maxDeg_inl x
    rw [compl_deg_inl'] at h1
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega :
      0 < (Finset.univ.filter fun y => ¬ G.adj x y).card)
    exact ⟨y, (Finset.mem_filter.1 hy).2⟩
  have hJB : ∀ y, ∃ x, ¬ G.adj x y := by
    intro y
    have h1 := G.compl_deg_add_maxDeg_inr y
    rw [compl_deg_inr'] at h1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega :
      0 < (Finset.univ.filter fun x => ¬ G.adj x y).card)
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  obtain ⟨φ, S, m1, m2, -, m4, m5, -⟩ := exists_max_assignment (E := fun x y => ¬ G.adj x y)
    (fun _ => 1) (fun _ => none) (fun _ _ h => (nomatch h)) (fun y => by simp [load])
  have hφ : Inj φ := inj_of_load m2
  have c1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
    (fun x => (φ x).isSome)
  have c2 := card_missed hφ
  rw [Finset.card_univ, Fintype.card_fin] at c1
  rw [Fintype.card_fin] at c2
  let UA : Finset (Fin G.a) := Finset.univ.filter fun x => ¬ (φ x).isSome
  have eA : UA.card + size φ = G.a := (add_comm _ _).trans c1
  -- the number of unmatched vertices is at most the shortfall
  have hH : UA.card ≤ G.shortfall := by
    let S' : Finset (Fin G.a) := Finset.univ.filter fun x => x ∈ S
    let W : Finset (Fin G.b) := Finset.univ.filter fun y => ∃ x ∈ S, ¬ G.adj x y
    have hW : ∀ y, y ∈ W ↔ ∃ x ∈ S, ¬ G.adj x y := fun y => by simp [W]
    have hS : ∀ x, x ∈ S' ↔ x ∈ S := fun x => by simp [S']
    have h1 := card_closed φ S' W (fun x hx => (hS x).2 (m4 x hx))
      (fun x hx y hy => (hW y).2 ⟨x, (hS x).1 hx, m1 x y hy⟩) fun y hy x hx => by
        obtain ⟨x', hx', ha⟩ := (hW y).1 hy
        exact (hS x).2 ((m5 x' hx' y ha).2 x hx)
    have h2 : ∑ y ∈ W, load φ y = W.card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨x', hx', ha⟩ := (hW y).1 hy
      exact (m5 x' hx' y ha).1
    have h3 : (Finset.univ.filter fun x => φ x = none).card = UA.card :=
      congrArg Finset.card (Finset.filter_congr fun x _ => by simp)
    have h4 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S') (t := W)
      fun x y => ¬ G.adj x y
    have h5 : S'.card ≤ ∑ x ∈ S', (W.bipartiteAbove (fun x y => ¬ G.adj x y) x).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨y, hy⟩ := hJA x
      exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨(hW y).2 ⟨x, (hS x).1 hx, hy⟩, hy⟩⟩
    have h6 : ∑ y ∈ W, (S'.bipartiteBelow (fun x y => ¬ G.adj x y) y).card ≤
        ∑ y ∈ W, (1 + G.deficiency (Sum.inr y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have k1 := G.compl_deg_add_maxDeg_inr y
      rw [compl_deg_inr'] at k1
      have k2 : (S'.bipartiteBelow (fun x y => ¬ G.adj x y) y).card ≤
          (Finset.univ.filter fun x => ¬ G.adj x y).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      omega
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at h6
    have h7 : ∑ y ∈ W, G.deficiency (Sum.inr y) ≤ G.shortfall := by
      rw [hd2]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = UA.card := ⟨_, rfl⟩
  have eB : (missed φ).card = u := by omega
  rw [← hu] at hH eA
  obtain ⟨gA, k4, k5⟩ := exists_classes UA (demand u) ((sum_demand u).trans hu)
  obtain ⟨gB, l4, l5⟩ := exists_classes (missed φ) (demand u) ((sum_demand u).trans eB.symm)
  have nA : ∀ x j, gA x = some j → φ x = none := by
    intro x j hj
    by_contra hn
    have : gA x = none := (k4 x).2 (by simpa [UA] using hn)
    rw [this] at hj
    cases hj
  have nB : ∀ y j, gB y = some j → load φ y = 0 := by
    intro y j hj
    have : y ∈ missed φ := by
      by_contra hn
      rw [(l4 y).2 hn] at hj
      cases hj
    have this : ∀ x, φ x ≠ some y := by simpa [missed] using this
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => this x)
  have uA : ∀ (o : Fin (u % 2)) x x', gA x = some (.inr o) → gA x' = some (.inr o) → x = x' :=
    fun o x x' h h' => Finset.card_le_one.1 (k5 (.inr o)).le x (by simpa using h) x'
      (by simpa using h')
  have uB : ∀ (o : Fin (u % 2)) y y', gB y = some (.inr o) → gB y' = some (.inr o) → y = y' :=
    fun o y y' h h' => Finset.card_le_one.1 (l5 (.inr o)).le y (by simpa using h) y'
      (by simpa using h')
  -- the vertices that are left over for odd `u`, and the matching edges that receive them
  have hA0 : ∀ o : Fin (u % 2), ∃ (y : Fin G.b) (x' : Fin G.a), (∀ x, gA x = some (.inr o) →
      ¬ G.adj x y) ∧ φ x' = some y ∧ x' ∈ S := by
    intro o
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [← load, k5]; exact Nat.one_pos :
      0 < (Finset.univ.filter fun x => gA x = some (.inr o)).card)
    have hx := (Finset.mem_filter.1 hx).2
    obtain ⟨y, hy⟩ := hJA x
    obtain ⟨h1, h2⟩ := m5 x (m4 x (nA x _ hx)) y hy
    obtain ⟨x', hx'⟩ := Finset.card_pos.1 (h1.symm ▸ Nat.one_pos)
    have hx' := (Finset.mem_filter.1 hx').2
    exact ⟨y, x', fun z hz => uA o x z hx hz ▸ hy, hx', h2 x' hx'⟩
  have hB0 : ∀ o : Fin (u % 2), ∃ x : Fin G.a, (∀ y, gB y = some (.inr o) → ¬ G.adj x y) ∧
      x ∉ S := by
    intro o
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [← load, l5]; exact Nat.one_pos :
      0 < (Finset.univ.filter fun y => gB y = some (.inr o)).card)
    have hy := (Finset.mem_filter.1 hy).2
    obtain ⟨x, hx⟩ := hJB y
    refine ⟨x, fun z hz => uB o y z hy hz ▸ hx, fun hS => ?_⟩
    have h1 := (m5 x hS y hx).1
    rw [nB y _ hy] at h1
    cases h1
  choose bo xB q1 q2 q3 using hA0
  choose ao r1 r3 using hB0
  have r2 : ∀ o, (φ (ao o)).isSome := fun o => by
    rw [Option.isSome_iff_ne_none]
    exact fun h => r3 o (m4 _ h)
  have hne : ∀ o o', xB o ≠ ao o' := fun o o' h => r3 o' (h ▸ q3 o)
  obtain ⟨RB, s1, s2, s3⟩ := exists_half_supply (fun y => G.deficiency (Sum.inr y)) u
    (by rw [← hd2]; exact hH) (fun y => by rw [← hd2]; exact hh _) bo
  obtain ⟨RA, t1, t2, t3⟩ := exists_half_supply (fun x => G.deficiency (Sum.inl x)) u
    (by rw [← hd1]; exact hH) (fun x => by rw [← hd1]; exact hh _) ao
  let ι : Fin (u / 2) ⊕ Fin (u % 2) → Option (Fin (u / 2)) := Sum.elim some fun _ => none
  have hι : ∀ j k, ι j = some k ↔ j = .inl k := by rintro (j | j) k <;> simp [ι]
  have hι0 : ∀ j, ι j = none ↔ ∃ o, j = .inr o := by rintro (j | j) <;> simp [ι]
  obtain ⟨fA, p1, p2⟩ := exists_class_map (I := {x : Fin G.a // (φ x).isSome})
    (fun i x => i.1 = x ∨ ∃ o, gA x = some (.inr o) ∧ i.1 = xB o)
    (fun x => ((gA x).bind ι).map (Sum.inl : _ → Fin (u / 2) ⊕ Fin (u / 2)))
    (by
      rintro x i i' (h | ⟨o, h, h1⟩) (h' | ⟨o', h', h1'⟩)
      · exact Subtype.ext (h.trans h'.symm)
      · have := i.2
        rw [h, nA x _ h'] at this
        cases this
      · have := i'.2
        rw [h', nA x _ h] at this
        cases this
      · exact Subtype.ext (by rw [h1, h1', fin_mod_two o o'])) fun x => by
      rw [Option.map_eq_none_iff]
      cases hg : gA x with
      | none =>
        have h1 : (φ x).isSome := by
          have := (k4 x).1 hg
          simp only [UA, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this
        exact ⟨fun _ => ⟨⟨x, h1⟩, Or.inl rfl⟩, fun _ => rfl⟩
      | some j =>
        rw [Option.bind_some, hι0]
        constructor
        · rintro ⟨o, rfl⟩
          exact ⟨⟨xB o, by simp [q2 o]⟩, Or.inr ⟨o, rfl, rfl⟩⟩
        · rintro ⟨i, h | ⟨o, h, -⟩⟩
          · have := i.2
            rw [h, nA x _ hg] at this
            cases this
          · exact ⟨o, Option.some.inj h⟩
  obtain ⟨fB, w1, w2⟩ := exists_class_map (I := {x : Fin G.a // (φ x).isSome})
    (fun i y => φ i.1 = some y ∨ ∃ o, gB y = some (.inr o) ∧ i.1 = ao o)
    (fun y => ((gB y).bind ι).map (Sum.inr : _ → Fin (u / 2) ⊕ Fin (u / 2)))
    (by
      have key : ∀ y j x, gB y = some j → φ x ≠ some y := fun y j x h h' => by
        have := Finset.card_eq_zero.1 (nB y j h)
        exact Finset.filter_eq_empty_iff.1 this (Finset.mem_univ x) h'
      rintro y i i' (h | ⟨o, h, h1⟩) (h' | ⟨o', h', h1'⟩)
      · exact Subtype.ext (hφ _ _ _ h h')
      · exact absurd h (key _ _ _ h')
      · exact absurd h' (key _ _ _ h)
      · exact Subtype.ext (by rw [h1, h1', fin_mod_two o o'])) fun y => by
      rw [Option.map_eq_none_iff]
      cases hg : gB y with
      | none =>
        have h1 : ∃ x, φ x = some y := by
          have := (l4 y).1 hg
          simpa [missed] using this
        obtain ⟨x, hx⟩ := h1
        exact ⟨fun _ => ⟨⟨x, by simp [hx]⟩, Or.inl hx⟩, fun _ => rfl⟩
      | some j =>
        rw [Option.bind_some, hι0]
        constructor
        · rintro ⟨o, rfl⟩
          exact ⟨⟨ao o, r2 o⟩, Or.inr ⟨o, rfl, rfl⟩⟩
        · rintro ⟨i, h | ⟨o, h, -⟩⟩
          · have := Finset.card_eq_zero.1 (nB y j hg)
            exact absurd h (Finset.filter_eq_empty_iff.1 this (Finset.mem_univ _))
          · exact ⟨o, Option.some.inj h⟩
  have p2' : ∀ x k, fA x = .inr (.inl k) ↔ gA x = some (.inl k) := fun x k => by
    rw [p2]; simp [Option.bind_eq_some_iff, hι]
  have p3 : ∀ x k, fA x ≠ .inr (.inr k) := fun x k h => by
    rw [p2, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
  have w2' : ∀ y k, fB y = .inr (.inr k) ↔ gB y = some (.inl k) := fun y k => by
    rw [w2]; simp [Option.bind_eq_some_iff, hι]
  have w3 : ∀ y k, fB y ≠ .inr (.inl k) := fun y k h => by
    rw [w2, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
  let cB : Fin (u / 2) ⊕ Fin (u % 2) → {x : Fin G.a // (φ x).isSome} ⊕ (Fin (u / 2) ⊕ Fin (u / 2)) :=
    Sum.elim (fun k => .inr (.inl k)) fun o => .inl ⟨xB o, by simp [q2 o]⟩
  let cA : Fin (u / 2) ⊕ Fin (u % 2) → {x : Fin G.a // (φ x).isSome} ⊕ (Fin (u / 2) ⊕ Fin (u / 2)) :=
    Sum.elim (fun k => .inr (.inr k)) fun o => .inl ⟨ao o, r2 o⟩
  refine hasClassSystem_of_supplies ?_ (Sum.elim fA fB)
    (Sum.elim (fun x => (RA x).image cA) fun y => (RB y).image cB) ?_ ?_ ?_ ?_ ?_
  · have : Fintype.card {x : Fin G.a // (φ x).isSome} = size φ := Fintype.card_subtype _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, this]
    omega
  · intro x y ha h
    rw [Sum.elim_inl, Sum.elim_inr] at h
    rcases hc : fA x with i | k | k
    · rcases (p1 x i).1 hc with h1 | ⟨o, h1, h2⟩ <;>
        rcases (w1 y i).1 (h ▸ hc) with h3 | ⟨o', h3, h4⟩
      · exact m1 _ _ h3 (h1 ▸ ha)
      · exact r1 o' y h3 (h4 ▸ h1 ▸ ha)
      · rw [h2, q2 o] at h3
        cases h3
        exact q1 o x h1 ha
      · exact hne o o' (h2.symm.trans h4)
    · exact w3 y k (h ▸ hc)
    · exact p3 x k hc
  · rintro (x | y) h
    · rw [Sum.elim_inl, Sum.elim_inl, Finset.mem_image] at h
      obtain ⟨k | o, hk, h⟩ := h
      · exact p3 x k h.symm
      · rcases (p1 x _).1 h.symm with h1 | ⟨o', -, h2⟩
        · exact t2 o (by rw [show ao o = x from h1]; exact hk)
        · exact hne o' o h2.symm
    · rw [Sum.elim_inr, Sum.elim_inr, Finset.mem_image] at h
      obtain ⟨k | o, hk, h⟩ := h
      · exact w3 y k h.symm
      · rcases (w1 y _).1 h.symm with h1 | ⟨o', -, h2⟩
        · have h1 := (q2 o).symm.trans h1
          cases h1
          exact s2 o hk
        · exact hne o o' h2
  · rintro (x | y)
    · exact Finset.card_image_le.trans (t1 x)
    · exact Finset.card_image_le.trans (s1 y)
  · have hold : ∀ j, demand u j ≤ (Finset.univ.filter fun y => cB j ∈ (RB y).image cB).card :=
      fun j => (s3 j).ge.trans (Finset.card_le_card fun y hy => Finset.mem_filter.2
        ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).2⟩)
    rintro (i | k | k)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 i.2
      have h1 : 0 < (Finset.univ.filter fun y => fB y = .inl i).card :=
        Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (w1 y i).2 (Or.inl hy)⟩⟩
      by_cases ho : ∃ o, i.1 = xB o
      · obtain ⟨o, ho⟩ := ho
        have h2 : (Finset.univ.filter fun x => fA x = .inl i).card ≤ 2 := by
          have h3 : (Finset.univ.filter fun x => fA x = .inl i) ⊆
              insert i.1 (Finset.univ.filter fun x => gA x = some (.inr o)) := by
            intro x hx
            rcases (p1 x i).1 (Finset.mem_filter.1 hx).2 with h | ⟨o', h, -⟩
            · exact h ▸ Finset.mem_insert_self _ _
            · rw [fin_mod_two o' o] at h
              exact Finset.mem_insert_of_mem (by simpa using h)
          have h4 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
          have h5 : (Finset.univ.filter fun x => gA x = some (.inr o)).card = 1 := k5 (.inr o)
          omega
        have h3 : 1 ≤ _ := hold (.inr o)
        rw [show cB (.inr o) = .inl i from congrArg _ (Subtype.ext ho.symm)] at h3
        exact h2.trans (Nat.add_le_add h1 h3)
      · refine le_trans (Finset.card_le_one.2 fun x hx x' hx' => ?_)
          (le_trans (Nat.succ_le_of_lt h1) (Nat.le_add_right _ _))
        have h2 := (p1 x i).1 (Finset.mem_filter.1 hx).2
        have h3 := (p1 x' i).1 (Finset.mem_filter.1 hx').2
        exact (h2.resolve_right fun ⟨o, _, h⟩ => ho ⟨o, h⟩).symm.trans
          (h3.resolve_right fun ⟨o, _, h⟩ => ho ⟨o, h⟩)
    · refine le_trans (le_of_eq ?_) ((hold (.inl k)).trans (Nat.le_add_left _ _))
      exact (congrArg Finset.card (Finset.filter_congr fun x _ => p2' x k)).trans (k5 (.inl k))
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => p3 x k)
  · have hold : ∀ j, demand u j ≤ (Finset.univ.filter fun x => cA j ∈ (RA x).image cA).card :=
      fun j => (t3 j).ge.trans (Finset.card_le_card fun y hy => Finset.mem_filter.2
        ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).2⟩)
    rintro (i | k | k)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 i.2
      have h1 : 0 < (Finset.univ.filter fun x => fA x = .inl i).card :=
        Finset.card_pos.2 ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (p1 i.1 i).2 (Or.inl rfl)⟩⟩
      by_cases ho : ∃ o, i.1 = ao o
      · obtain ⟨o, ho⟩ := ho
        have h2 : (Finset.univ.filter fun y => fB y = .inl i).card ≤ 2 := by
          have h3 : (Finset.univ.filter fun y => fB y = .inl i) ⊆
              insert y (Finset.univ.filter fun y => gB y = some (.inr o)) := by
            intro z hz
            rcases (w1 z i).1 (Finset.mem_filter.1 hz).2 with h | ⟨o', h, -⟩
            · rw [hy] at h
              cases h
              exact Finset.mem_insert_self _ _
            · rw [fin_mod_two o' o] at h
              exact Finset.mem_insert_of_mem (by simpa using h)
          have h4 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
          have h5 : (Finset.univ.filter fun y => gB y = some (.inr o)).card = 1 := l5 (.inr o)
          omega
        have h3 : 1 ≤ _ := hold (.inr o)
        rw [show cA (.inr o) = .inl i from congrArg _ (Subtype.ext ho.symm)] at h3
        exact h2.trans (Nat.add_le_add h1 h3)
      · refine le_trans (Finset.card_le_one.2 fun z hz z' hz' => ?_)
          (le_trans (Nat.succ_le_of_lt h1) (Nat.le_add_right _ _))
        have h2 := (w1 z i).1 (Finset.mem_filter.1 hz).2
        have h3 := (w1 z' i).1 (Finset.mem_filter.1 hz').2
        exact Option.some.inj ((h2.resolve_right fun ⟨o, _, h⟩ => ho ⟨o, h⟩).symm.trans
          (h3.resolve_right fun ⟨o, _, h⟩ => ho ⟨o, h⟩))
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ => w3 y k)
    · refine le_trans (le_of_eq ?_) ((hold (.inl k)).trans (Nat.le_add_left _ _))
      exact (congrArg Finset.card (Finset.filter_congr fun y _ => w2' y k)).trans (l5 (.inl k))

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
