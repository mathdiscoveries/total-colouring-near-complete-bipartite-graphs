/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalRule
public import Mathlib.Tactic.Zify

/-! # From small classes to a total colouring, for unequal sides

The palette theorem is applied to the absence system that the completion rule gives. The result is a
criterion on a vertex partition alone. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {n₀ : ℕ} {G : BipGraph}

/-- The palette theorem for an absence system all of whose columns are small. -/
theorem type_one_of_small_columns (hP : PaletteBound n₀) (hN : n₀ ≤ G.N)
    (hdeg : ∀ v, 99 * G.N ≤ 100 * G.deg v) (hq : 100 * (G.maxDeg + 1) ≤ 101 * G.N)
    {P : G.V → Finset (Fin (G.maxDeg + 1))} {f : G.V → Fin (G.maxDeg + 1)}
    (hcard : ∀ v, (P v).card = G.maxDeg + 1 - G.deg v)
    (hf : ∀ u v, G.graph.Adj u v → f u ≠ f v) (hfP : ∀ v, f v ∈ P v) (hb : G.Balanced P)
    (hs : ∀ c, 70 * G.absentA P c ≤ G.N ∧ 70 * G.absentB P c ≤ G.N) :
    G.chi = G.maxDeg + 1 := by
  refine type_one_of_realised hf hfP (hP G hN _ P ⟨fun v => ?_, Nat.le_succ _, ?_, hcard, hb, ?_⟩)
  · have : (99 * G.N : ℚ) ≤ 100 * G.deg v := by exact_mod_cast hdeg v
    linarith
  · have : (100 * ((G.maxDeg + 1 : ℕ) : ℚ)) ≤ 101 * G.N := by exact_mod_cast hq
    linarith
  · refine ⟨∅, by simpa using by positivity, fun c _ => ?_, by simp⟩
    have h1 : (70 * G.absentA P c : ℚ) ≤ G.N := by exact_mod_cast (hs c).1
    have h2 : (70 * G.absentB P c : ℚ) ≤ G.N := by exact_mod_cast (hs c).2
    constructor <;> linarith

/-- The sizes in a near-complete graph with `|A| < |B|` and `D ≤ |A|`, with `M = |B| / 10⁵` rounded
down. -/
theorem unequal_bounds (hG : G.NearComplete) (hab : G.a < G.b) (hD : G.maxDeg ≤ G.a) :
    (∀ v, G.deficiency v ≤ G.b / 100000) ∧ G.b ≤ G.maxDeg + G.b / 100000 ∧
      ∀ v, 99 * G.b ≤ 100 * G.deg v := by
  have h1 : G.b ≤ G.maxDeg + G.b / 100000 := by
    have h2 := hG.inl ⟨0, G.a_pos⟩
    have h3 := G.compl_deg_add_maxDeg_inl ⟨0, G.a_pos⟩
    omega
  refine ⟨?_, h1, ?_⟩
  · rintro (x | y)
    · have h2 := hG.inl x
      have h3 := G.compl_deg_add_maxDeg_inl x
      omega
    · have h2 := hG.inr y
      have h3 := G.compl_deg_add_maxDeg_inr y
      omega
  · rintro (x | y)
    · have h2 := hG.inl x
      have h3 := G.compl_deg_inl x
      omega
    · have h2 := hG.inr y
      have h3 := G.compl_deg_inr y
      omega

/-- The two sums of deficiencies differ by `(|B| - |A|) D`. -/
theorem sum_deficiency_add (G : BipGraph) :
    ∑ y, G.deficiency (Sum.inr y) + G.a * G.maxDeg =
      ∑ x, G.deficiency (Sum.inl x) + G.b * G.maxDeg := by
  have h1 : ∑ x, (G.deg (Sum.inl x) + G.deficiency (Sum.inl x)) = G.a * G.maxDeg := by
    simp [deg_add_deficiency]
  have h2 : ∑ y, (G.deg (Sum.inr y) + G.deficiency (Sum.inr y)) = G.b * G.maxDeg := by
    simp [deg_add_deficiency]
  rw [Finset.sum_add_distrib, ← edgeCount_eq_sum_A] at h1
  rw [Finset.sum_add_distrib, ← edgeCount_eq_sum_B] at h2
  omega

theorem card_insert_filter {I K : Type*} [Fintype I] [DecidableEq K] (f : I → K) (S : I → Finset K)
    (h : ∀ i, f i ∉ S i) (c : K) :
    (Finset.univ.filter fun i => c ∈ insert (f i) (S i)).card =
      (Finset.univ.filter fun i => f i = c).card + (Finset.univ.filter fun i => c ∈ S i).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp [eq_comm]
  · rw [Finset.disjoint_filter]
    rintro i _ rfl
    exact h i

/-- The completion rule with the classes numbered by the `D + 1` colours. -/
theorem type_one_of_numbered_classes (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.a < G.b) (hD : G.maxDeg ≤ G.a)
    (f : G.V → Fin (G.maxDeg + 1)) (hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y))
    (hs : ∀ c, G.ownA f c ≤ 2000) (ht : ∀ c, G.ownB f c ≤ 2) (Z : Finset (Fin (G.maxDeg + 1)))
    (hZ : ∀ x, f (Sum.inl x) ∉ Z) (hZc : Z.card ≤ ∑ x, G.deficiency (Sum.inl x))
    (hU : ∀ c, G.ownB f c ≤ G.ownA f c + (G.b - G.a) + if c ∈ Z then 1 else 0) :
    G.chi = G.maxDeg + 1 := by
  have hNb : G.N = G.b := max_eq_right hab.le
  have hb : 10 ^ 12 ≤ G.b := by rw [← hNb]; exact hn.trans hN
  obtain ⟨hM, hbD, hdeg⟩ := unequal_bounds hG hab hD
  set M := G.b / 100000 with hMd
  have hMb : 100000 * M ≤ G.b := by omega
  obtain ⟨SA, a1, a2, a3, a4⟩ := exists_units (fun x => f (Sum.inl x))
    (fun x => G.deficiency (Sum.inl x)) Z (fun x => hM _) (by omega) hZ hZc
  set dA := ∑ x, G.deficiency (Sum.inl x) with hdA
  let X : Fin (G.maxDeg + 1) → ℕ := fun c => (Finset.univ.filter fun x => c ∈ SA x).card
  let u := dA / (G.maxDeg - M)
  have hpos : 0 < G.maxDeg - M := by omega
  have hX : ∀ c, X c ≤ 1 + u := by
    intro c
    have h1 := a4 c
    rw [show G.maxDeg + 1 - (M + 1) = G.maxDeg - M by omega] at h1
    have h2 : X c - 1 ≤ u := (Nat.le_div_iff_mul_le hpos).2 h1
    omega
  have hu : u * (G.maxDeg - M) ≤ dA := Nat.div_mul_le_self _ _
  have hu2 : u ≤ 2 * M := by
    have h1 : dA ≤ G.b * M := by
      have : dA ≤ G.a * M := by
        simpa using Finset.sum_le_card_nsmul Finset.univ _ M fun x _ => hM (Sum.inl x)
      exact this.trans (Nat.mul_le_mul_right _ hab.le)
    have h2 : G.b ≤ 2 * (G.maxDeg - M) := by omega
    have h3 : u * (G.maxDeg - M) ≤ 2 * M * (G.maxDeg - M) :=
      calc _ ≤ G.b * M := hu.trans h1
        _ ≤ 2 * (G.maxDeg - M) * M := Nat.mul_le_mul_right _ h2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h3 hpos
  obtain ⟨w, hw⟩ : ∃ w, G.b = G.a + w := ⟨G.b - G.a, by omega⟩
  have hw1 : 1 ≤ w := by omega
  have hwM : w ≤ M := by omega
  rw [show G.b - G.a = w by omega] at hU
  let t : Fin (G.maxDeg + 1) → ℕ := fun c => G.ownA f c + X c + w - G.ownB f c
  have hU' : ∀ c, G.ownB f c ≤ G.ownA f c + X c + w := by
    intro c
    have h1 := hU c
    split_ifs at h1 with hc
    · have := a3 c hc
      change 1 ≤ X c at this
      omega
    · omega
  have htc : ∀ c, t c + G.ownB f c = G.ownA f c + X c + w := fun c =>
    Nat.sub_add_cancel (hU' c)
  have hsumB := G.sum_deficiency_add
  have hbw : G.b * G.maxDeg = G.a * G.maxDeg + w * G.maxDeg := by rw [hw, Nat.add_mul]
  have hdB : ∑ y, G.deficiency (Sum.inr y) = dA + w * G.maxDeg := by omega
  have hXs : ∑ c, X c = dA := by
    rw [hdA, ← Finset.sum_congr rfl fun x _ => a1 x]
    exact (sum_card_eq_sum_count SA).symm
  have hts : ∑ y, G.deficiency (Sum.inr y) = ∑ c, t c := by
    have h1 := Finset.sum_congr rfl fun c (_ : c ∈ (Finset.univ : Finset (Fin (G.maxDeg + 1)))) =>
      htc c
    simp only [Finset.sum_add_distrib, sum_ownA, sum_ownB, hXs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (G.maxDeg + 1) * w = w * G.maxDeg + w := by ring
    omega
  obtain ⟨SB, b1, b2, b3⟩ := exists_matrix_dense (fun y => f (Sum.inr y))
    (fun y => G.deficiency (Sum.inr y)) t (M := M) (T := 2001 + u + w) (Y := 2) (fun y => hM _)
    (fun c => by have := hs c; have := hX c; have := htc c; omega) ht hts (by
      rw [hdB]
      have h1 : u * (2 * M) ≤ dA := (Nat.mul_le_mul_left u (by omega)).trans hu
      have h2 : w * (4006 * M) ≤ w * G.maxDeg := Nat.mul_le_mul_left w (by omega)
      have h3 : 1 * M ≤ w * M := Nat.mul_le_mul_right M hw1
      nlinarith)
  let S : G.V → Finset (Fin (G.maxDeg + 1)) := Sum.elim SA SB
  have hfS : ∀ v, f v ∉ S v := by rintro (x | y); exacts [a2 x, b2 y]
  have hA : ∀ c, G.absentA (fun v => insert (f v) (S v)) c = G.ownA f c + X c := fun c =>
    card_insert_filter (fun x => f (Sum.inl x)) SA a2 c
  have hB : ∀ c, G.absentB (fun v => insert (f v) (S v)) c = G.ownB f c + t c := fun c =>
    (card_insert_filter (fun y => f (Sum.inr y)) SB b2 c).trans (congrArg _ (b3 c))
  refine type_one_of_small_columns hP hN (by rw [hNb]; exact hdeg) (by omega)
    (P := fun v => insert (f v) (S v)) (f := f) (fun v => ?_) (proper_iff.2 hf)
    (fun v => Finset.mem_insert_self _ _) (fun c => ?_) (fun c => ?_)
  · rw [Finset.card_insert_of_notMem (hfS v)]
    have h1 := G.deg_add_deficiency v
    have h2 : (S v).card = G.deficiency v := by rcases v with x | y; exacts [a1 x, b1 y]
    omega
  · rw [hA, hB]
    have := htc c
    omega
  · rw [hA, hB, hNb]
    have := htc c
    have := hs c
    have := hX c
    constructor <;> omega

/-- The completion rule for large near-complete graphs with `|A| < |B|` and `D ≤ |A|`, stated for a
partition into independent classes. The set `Z` holds classes without a vertex in `A` whose colour is
prescribed to occur among the units of `A`, so it has at most as many classes as there are such units.
By `hU` a class of `Z` may have one more vertex in `B` than the other classes may. -/
theorem type_one_of_classes (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.a < G.b) (hD : G.maxDeg ≤ G.a) {K : Type*} [Fintype K]
    [DecidableEq K] (hK : Fintype.card K ≤ G.maxDeg + 1) (f : G.V → K)
    (hf : ∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y))
    (hs : ∀ c, G.ownA f c ≤ 2000) (ht : ∀ c, G.ownB f c ≤ 2) (Z : Finset K)
    (hZ : ∀ x, f (Sum.inl x) ∉ Z) (hZc : Z.card ≤ ∑ x, G.deficiency (Sum.inl x))
    (hU : ∀ c, G.ownB f c ≤ G.ownA f c + (G.b - G.a) + if c ∈ Z then 1 else 0) :
    G.chi = G.maxDeg + 1 := by
  obtain ⟨e⟩ : Nonempty (K ↪ Fin (G.maxDeg + 1)) :=
    Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hA : ∀ k, G.ownA (fun v => e (f v)) (e k) = G.ownA f k := fun k => by
    simp [ownA, e.injective.eq_iff]
  have hB : ∀ k, G.ownB (fun v => e (f v)) (e k) = G.ownB f k := fun k => by
    simp [ownB, e.injective.eq_iff]
  have h0 : ∀ c, (∀ k, e k ≠ c) → G.ownA (fun v => e (f v)) c = 0 ∧
      G.ownB (fun v => e (f v)) c = 0 := fun c hc => by simp [ownA, ownB, hc]
  refine type_one_of_numbered_classes hP hn hN hG hab hD (fun v => e (f v))
    (fun x y h he => hf x y h (e.injective he)) (fun c => ?_) (fun c => ?_) (Z.map e)
    (fun x hx => hZ x ((Finset.mem_map' e).1 hx)) (by rwa [Finset.card_map]) fun c => ?_
  all_goals
    by_cases hc : ∃ k, e k = c
    · obtain ⟨k, rfl⟩ := hc
      first
        | rw [hA]; exact hs k
        | rw [hB]; exact ht k
        | rw [hA, hB]; simpa only [Finset.mem_map'] using hU k
    · obtain ⟨h1, h2⟩ := h0 c fun k hk => hc ⟨k, hk⟩
      omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
