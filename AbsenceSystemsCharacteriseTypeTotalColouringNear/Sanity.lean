/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Main
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.SmallGraphs

/-! # Witnesses and tests

For every clause of the main theorem that has premises, graphs that meet all of them. For the other
compared theorems, instances of their hypotheses. For every definition, one statement that holds and
one that fails, on graphs with two or three vertices where possible. The names end in `_premises`
or `_nonvacuous`, `_pos` and `_neg`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Sanity
open AbsenceSystemsCharacteriseTypeTotalColouringNear SmallGraphs Function

/-! ## Witnesses: the premises of every clause can be met for arbitrarily large graphs

The only hypothesis of `near_complete_bipartite_colouring` is `ThreeDimensionalMatchingHard`,
which is left out here. For each clause of its conclusion, a theorem below gives graphs above any size `n₀`
that meet all premises of the clause. -/

/-- Part (1): `K_{n,n}` with `q = n` colours and no prescribed absences. -/
theorem palette_premises (n₀ : ℕ) : ∃ (G : BipGraph) (q : ℕ) (P : G.V → Finset (Fin q)),
    n₀ ≤ G.N ∧ G.PaletteHypotheses q P := by
  have hn : 0 < n₀ + 1 := n₀.succ_pos
  have hN : (full (n₀ + 1) (n₀ + 1) hn hn).N = n₀ + 1 := max_self _
  have hd : ∀ v, (full (n₀ + 1) (n₀ + 1) hn hn).deg v = n₀ + 1 := by
    rintro (x | y)
    · exact deg_full_inl x
    · exact deg_full_inr y
  have h0 : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
  refine ⟨full (n₀ + 1) (n₀ + 1) hn hn, n₀ + 1, fun _ => ∅, by omega, ?_⟩
  constructor
  · intro v
    rw [hd, hN]
    push_cast
    linarith
  · rw [maxDeg_full, max_self]
  · rw [hN]
    push_cast
    linarith
  · intro v
    rw [hd]
    simp
  · intro c
    simp [BipGraph.absentA, BipGraph.absentB]
  · refine ⟨∅, by simp; positivity, fun c _ => ?_, by simp⟩
    simp only [BipGraph.absentA, BipGraph.absentB, Finset.notMem_empty, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero, and_self]
    positivity

/-- Part (7) and the first clause of part (3): `K_{2,b}` with `b` large is near-complete,
has `2 ≤ |A| < 0.995 |B|`, and is not in the exceptional case. -/
theorem unequal_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a < G.b ∧
    ¬ (G.b = G.a + 1 ∧ G.maxDeg = G.a) ∧ 2 ≤ G.a ∧ (G.a : ℚ) < 995 / 1000 * G.b := by
  refine ⟨full 2 (n₀ + 4) two_pos (by omega),
    by change n₀ ≤ max 2 (n₀ + 4); omega,
    nearComplete_full _ _, by change 2 < n₀ + 4; omega, ?_, le_rfl, ?_⟩
  · rintro ⟨h, -⟩
    change n₀ + 4 = 2 + 1 at h
    omega
  · have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
    push_cast
    linarith

/-- The second clause of part (3): `K_{n,n+1}` minus a matching that covers `A`. -/
theorem directed_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a < G.b ∧
    G.b = G.a + 1 ∧ G.maxDeg = G.a ∧ ∀ x, G.deg (Sum.inl x) = G.maxDeg := by
  have hn : 0 < n₀ + 100000 := by omega
  have hA : ∀ x, (offDiagSucc (n₀ + 100000) hn).deg (Sum.inl x) = n₀ + 100000 := fun x => by
    have h1 := (offDiagSucc (n₀ + 100000) hn).compl_deg_inl x
    have h2 := (compl_deg_offDiagSucc (hn := hn)).1 x
    change _ = n₀ + 100000 + 1 at h1
    omega
  have hD : (offDiagSucc (n₀ + 100000) hn).maxDeg = n₀ + 100000 := by
    refine BipGraph.maxDeg_eq _ ?_ (Sum.inl ⟨0, hn⟩) (hA _)
    rintro (x | y)
    · exact (hA x).le
    · have h1 := (offDiagSucc (n₀ + 100000) hn).compl_deg_inr y
      change _ = n₀ + 100000 at h1
      omega
  refine ⟨offDiagSucc (n₀ + 100000) hn,
    by change n₀ ≤ max (n₀ + 100000) (n₀ + 100000 + 1); omega,
    nearComplete_of_compl (k := 1) ?_ ?_ ?_, Nat.lt_succ_self _, rfl, hD,
    fun x => (hA x).trans hD.symm⟩
  · rintro (x | y)
    · exact (compl_deg_offDiagSucc.1 x).le
    · exact compl_deg_offDiagSucc.2 y
  · change 100000 * 1 ≤ n₀ + 100000; omega
  · change 100000 * 1 ≤ n₀ + 100000 + 1; omega

/-- (4a): `J` consists of 4-cycles and one more edge. -/
theorem large_shortfall_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    G.a = G.b ∧ G.maxDeg + 2 ≤ G.a ∧ G.a - G.maxDeg - 1 ≤ G.shortfall := by
  obtain ⟨m, hm'⟩ : ∃ m, n₀ + 150000 ≤ m := ⟨_, le_rfl⟩
  have hm : 0 < m := by omega
  let G := offSquaresPlus m hm
  have h1 : G.compl.deg (Sum.inl ⟨1, by change 1 < 2 * m; omega⟩) = 2 := by
    refine (BipGraph.deg_inl _ _).trans ((?_ : _ = _).trans
      (ncard_half (m := m) ⟨1, by omega⟩))
    refine congrArg Set.ncard (Set.ext fun j => ?_)
    refine not_not.trans (or_iff_left ?_)
    rintro ⟨h, -⟩
    exact absurd h one_ne_zero
  have h0 : 3 ≤ G.compl.deg (Sum.inl ⟨0, by change 0 < 2 * m; omega⟩) := by
    refine le_of_le_of_eq ?_ (BipGraph.deg_inl _ _).symm
    have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} :
        Finset (Fin (2 * m))).card = 3 := rfl
    rw [← h3, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun j hj => not_not.2 ?_) (Set.toFinite _)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  have hD : G.maxDeg + 2 = G.a := maxDeg_of_compl rfl (fun v => (compl_deg_offSquaresPlus v).1) _ h1
  refine ⟨G, by change n₀ ≤ max (2 * m) (2 * m); omega,
    nearComplete_of_compl (k := 3) (fun v => (compl_deg_offSquaresPlus v).2) ?_ ?_, rfl, hD.le, ?_⟩
  · change 100000 * 3 ≤ 2 * m; omega
  · change 100000 * 3 ≤ 2 * m; omega
  · have h2 : G.deficiency (Sum.inl ⟨0, by change 0 < 2 * m; omega⟩) ≤ G.shortfall := by
      rw [(G.shortfall_eq rfl).1]
      exact Finset.single_le_sum (f := fun x => G.deficiency (Sum.inl x)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have h4 : 3 + G.deg (Sum.inl ⟨0, by change 0 < 2 * m; omega⟩) ≤ G.b :=
      (Nat.add_le_add_right h0 _).trans (G.compl_deg_inl _).le
    have h5 : G.b = G.a := rfl
    unfold BipGraph.deficiency at h2
    omega

/-- The second clause of (4b): `J` is one long cycle, and the shortfall is `0`. -/
theorem square_free_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a = G.b ∧
    G.maxDeg + 2 ≤ G.a ∧ SquareFree G.compl.graph := by
  have hn : 0 < n₀ + 200000 := by omega
  have h := compl_deg_offCycle (hn := hn) (by omega)
  refine ⟨offCycle _ hn, by change n₀ ≤ max (n₀ + 200000) (n₀ + 200000); omega,
    nearComplete_of_compl (k := 2) (fun v => (h v).le) ?_ ?_, rfl,
    (maxDeg_of_compl rfl (fun v => (h v).ge) (Sum.inl ⟨0, hn⟩) (h _)).le,
    BipGraph.squareFree_of_adj ?_⟩
  · change 100000 * 2 ≤ n₀ + 200000; omega
  · change 100000 * 2 ≤ n₀ + 200000; omega
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ ⟨y, hy⟩ ⟨y', hy'⟩ hxx hyy h1 h2 h3 h4
    replace h1 := not_not.1 h1
    replace h2 := not_not.1 h2
    replace h3 := not_not.1 h3
    replace h4 := not_not.1 h4
    change x < n₀ + 200000 at hx
    change x' < n₀ + 200000 at hx'
    change y < n₀ + 200000 at hy
    change y' < n₀ + 200000 at hy'
    have hxx' : x ≠ x' := fun e => hxx (Fin.ext e)
    have hyy' : y ≠ y' := fun e => hyy (Fin.ext e)
    simp only at h1 h2 h3 h4
    omega

/-- (4c): `K_{n,n}`. -/
theorem full_degree_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a = G.b ∧
    G.maxDeg = G.a :=
  ⟨full (n₀ + 1) (n₀ + 1) n₀.succ_pos n₀.succ_pos,
    by change n₀ ≤ max (n₀ + 1) (n₀ + 1); omega,
    nearComplete_full _ _, rfl, maxDeg_full.trans (max_self _)⟩

/-- (4d): `J` consists of 4-cycles and two isolated vertices on each side, and `D = n`. -/
theorem very_large_shortfall_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    G.a = G.b ∧ G.a ≤ G.shortfall := by
  obtain ⟨m, hm'⟩ : ∃ m, n₀ + 100000 ≤ m := ⟨_, le_rfl⟩
  have hm : 0 < m := by omega
  let G := offSquaresMinus m hm
  have hle : ∀ v, G.compl.deg v ≤ 2 := by
    rintro (x | y)
    · refine (BipGraph.deg_inl _ _).trans_le ((Set.ncard_le_ncard (fun j hj => ?_)
        (Set.toFinite _)).trans (ncard_half (m := m) x).le)
      exact (not_not.1 hj).1
    · refine (BipGraph.deg_inr _ _).trans_le ((Set.ncard_le_ncard (fun j hj => ?_)
        (Set.toFinite _)).trans (ncard_half (m := m) y).le)
      exact (not_not.1 hj).1.symm
  have h0 : G.compl.deg (Sum.inl ⟨0, by change 0 < 2 * m; omega⟩) = 0 := by
    refine (BipGraph.deg_inl _ _).trans ((Set.ncard_eq_zero (Set.toFinite _)).2 ?_)
    refine Set.eq_empty_iff_forall_notMem.2 fun j hj => ?_
    have := (not_not.1 hj).2
    simp at this
  have h2 : ∀ x : Fin G.a, 2 ≤ x.val → G.compl.deg (Sum.inl x) = 2 := by
    intro x hx
    refine (BipGraph.deg_inl _ _).trans ((?_ : _ = _).trans (ncard_half (m := m) x))
    exact congrArg Set.ncard (Set.ext fun j => not_not.trans (and_iff_left hx))
  have hD : G.maxDeg + 0 = G.a := maxDeg_of_compl rfl (fun _ => Nat.zero_le _) _ h0
  refine ⟨G, by change n₀ ≤ max (2 * m) (2 * m); omega,
    nearComplete_of_compl (k := 2) hle ?_ ?_, rfl, ?_⟩
  · change 100000 * 2 ≤ 2 * m; omega
  · change 100000 * 2 ≤ 2 * m; omega
  · have h3 : ∀ x : Fin G.a, (if 2 ≤ x.val then 2 else 0) ≤ G.deficiency (Sum.inl x) := by
      intro x
      split_ifs with hx
      · have h4 := G.compl_deg_inl x
        have h5 := h2 x hx
        have h6 : G.b = G.a := rfl
        unfold BipGraph.deficiency
        omega
      · exact Nat.zero_le _
    have h4 : ∑ x : Fin (2 * m), (if 2 ≤ x.val then 2 else 0) =
        2 * (2 * m - 2) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if 2 ≤ i then 2 else 0),
        show 2 * m = 2 + (2 * m - 2) by omega, Finset.sum_range_add]
      simp [Finset.sum_range_succ, mul_comm]
    rw [(G.shortfall_eq rfl).1]
    refine le_trans ?_ (Finset.sum_le_sum fun x _ => h3 x)
    refine le_trans ?_ h4.ge
    change 2 * m ≤ _
    omega

/-- Part (2), the first case: `K_{n,n}` minus a perfect matching. -/
theorem criterion_type_one_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    G.HasAbsenceSystem := by
  have hn : 0 < n₀ + 100000 := by omega
  exact ⟨offDiag _ hn, by change n₀ ≤ max (n₀ + 100000) (n₀ + 100000); omega,
    (offDiag_props n₀ hn).1, hasAbsenceSystem_offDiag hn⟩

/-- Part (2), the second case: `K_{n,n}`. -/
theorem criterion_type_two_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    ¬ G.HasAbsenceSystem :=
  ⟨full (n₀ + 1) (n₀ + 1) n₀.succ_pos n₀.succ_pos,
    by change n₀ ≤ max (n₀ + 1) (n₀ + 1); omega,
    nearComplete_full _ _, not_hasAbsenceSystem_full _⟩

/-- The classes of (6a) contain graphs for every `h` and every `n₀`. -/
theorem fixedGap_premises (n₀ h : ℕ) : ∃ G, BipGraph.FixedGap n₀ h G := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact ⟨full (n₀ + 1) (n₀ + 1) n₀.succ_pos n₀.succ_pos, nearComplete_full _ _, rfl,
      by change n₀ ≤ n₀ + 1; omega, maxDeg_full.trans (max_self _)⟩
  · obtain ⟨m, hm⟩ : ∃ m, n₀ + 100000 ≤ m := ⟨_, le_rfl⟩
    have hmh : 0 < m * h := Nat.mul_pos (by omega) hh
    have h1 : 100000 * h ≤ m * h := Nat.mul_le_mul_right h (by omega)
    have h2 : m ≤ m * h := Nat.le_mul_of_pos_right m hh
    exact ⟨offBlocks m h hmh,
      nearComplete_of_compl (fun v => (compl_deg_offBlocks v).le) h1 h1, rfl,
      by change n₀ ≤ m * h; omega,
      maxDeg_of_compl rfl (fun v => (compl_deg_offBlocks v).ge) (Sum.inl ⟨0, hmh⟩)
        (compl_deg_offBlocks _)⟩

/-- `square_free_type_two_examples` with the number `h = 2`, so `d = 0`. -/
theorem square_free_type_two_examples_at_two : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
    G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 2 = n ∧ G.shortfall = 0 ∧
    SquareFree G.compl.graph ∧ G.chi = G.maxDeg + 2 :=
  square_free_type_two_examples 2 le_rfl

/-- `half_deficiency_type_two_examples` with the number `d = 6`. -/
theorem half_deficiency_type_two_examples_at_six : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
    G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = 6 ∧
    (∃ v, G.deficiency v = 6 ∧ ∀ w, w ≠ v → G.deficiency w ≤ 3) ∧ G.chi = G.maxDeg + 2 :=
  half_deficiency_type_two_examples 6 (by decide) le_rfl

/-- The last clause of (5b) with the number `c = 1`. -/
theorem no_constant_above_half_at_one : ∃ d n₁ : ℕ, 0 < d ∧ ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
    G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
    (∀ v, (G.deficiency v : ℝ) ≤ 1 * d) ∧ G.chi = G.maxDeg + 2 :=
  no_constant_above_half 1 (by norm_num)

/-- (5a): `K_{n,n}` minus a perfect matching has no deficiencies. -/
theorem gap_one_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a = G.b ∧
    G.maxDeg + 1 = G.a ∧ ∀ v, (G.deficiency v : ℚ) ≤ G.shortfall / 2 := by
  have hn : 0 < n₀ + 100000 := by omega
  obtain ⟨h1, h2⟩ := offDiag_props n₀ hn
  refine ⟨offDiag _ hn, by change n₀ ≤ max (n₀ + 100000) (n₀ + 100000); omega, h1, rfl, h2,
    fun v => ?_⟩
  have h3 : (offDiag _ hn).deficiency v = 0 := by
    have h4 := compl_deg_offDiag (hn := hn) v
    have h5 : (offDiag _ hn).compl.deg v + (offDiag _ hn).deg v = n₀ + 100000 := by
      rcases v with x | y
      · exact (offDiag _ hn).compl_deg_inl x
      · exact (offDiag _ hn).compl_deg_inr y
    unfold BipGraph.deficiency
    omega
  rw [h3]
  positivity

/-- The first sentence of (6b): `J` is a perfect matching, `k = 1`. -/
theorem regular_premises (n₀ : ℕ) : ∃ (G : BipGraph) (k : ℕ), n₀ ≤ G.N ∧ G.a = G.b ∧
    (∀ v, G.compl.deg v = k) ∧ (k : ℚ) ≤ G.a / 100 := by
  have hn : 0 < n₀ + 100000 := by omega
  refine ⟨offDiag _ hn, 1, by change n₀ ≤ max (n₀ + 100000) (n₀ + 100000); omega, rfl,
    compl_deg_offDiag, ?_⟩
  have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
  push_cast
  linarith

/-- The classes of (5c) and (6a) with `h = 1` contain graphs for every `n₀`. -/
theorem fixedGap_pos (n₀ : ℕ) : ∃ G, BipGraph.FixedGap n₀ 1 G := by
  have hn : 0 < n₀ + 100000 := by omega
  obtain ⟨h1, h2⟩ := offDiag_props n₀ hn
  exact ⟨offDiag _ hn, h1, rfl, by change n₀ ≤ n₀ + 100000; omega, h2⟩

theorem sparseGapOne_pos (n₀ : ℕ) : ∃ G, BipGraph.SparseGapOne n₀ G := by
  have hn : 0 < n₀ + 100000 := by omega
  obtain ⟨h1, h2⟩ := offDiag_props n₀ hn
  refine ⟨offDiag _ hn, ⟨h1, rfl, by change n₀ ≤ n₀ + 100000; omega, h2⟩, fun v c hc => ?_, ?_⟩
  · exact absurd hc (BipGraph.not_isCycle_of_deg_le_one (fun v => (compl_deg_offDiag v).le) v c)
  · refine le_trans (le_of_eq ((Set.ncard_eq_zero (Set.toFinite _)).2 ?_)) (Nat.zero_le 2)
    refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
    have h3 : 3 < (offDiag _ hn).compl.deg v := hv
    rw [compl_deg_offDiag] at h3
    omega

/-- The graph of the reduction for one triple has exactly two vertices of degree more than three in
the complement. -/
theorem sparseGapTwo_pos (n₀ : ℕ) : ∃ G, BipGraph.SparseGapTwo n₀ G := by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, h7⟩ := Hardness.sparseGapTwo_graphOf (n₀ := n₀ + 10 ^ 12)
    (q := 1) (fun _ _ _ => true) (Nat.le_add_left _ _) Nat.one_pos
  exact ⟨_, ⟨⟨h1, h2, (Nat.le_add_right _ _).trans h3, h4⟩, h5, h6⟩, h7⟩

/-- The classes of the second sentence of (6b) contain graphs for every `n₀` and every `t > 0`. -/
theorem regularComplement_pos (n₀ : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ G, BipGraph.RegularComplement n₀ t G := by
  have hn : 0 < n₀ + 100000 := by omega
  obtain ⟨h1, h2⟩ := offDiag_props n₀ hn
  refine ⟨offDiag _ hn, h1, rfl, by change n₀ ≤ n₀ + 100000; omega, 1, compl_deg_offDiag, ?_⟩
  rw [Nat.cast_one]
  refine Real.one_le_rpow ?_ ht.le
  exact_mod_cast (by change 1 ≤ n₀ + 100000; omega : 1 ≤ (offDiag _ hn).a)

/-- The premises on `t` in the second sentence of (6b), with a graph in the class. -/
theorem regularComplement_premises (n₀ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ G, BipGraph.RegularComplement n₀ t G :=
  ⟨1 / 2, by norm_num, by norm_num, regularComplement_pos n₀ _ (by norm_num)⟩

/-- `K_{m,2m}` minus a matching that covers all vertices of `A` except `0`. -/
abbrev oneFull (m : ℕ) (hm : 0 < m) : BipGraph :=
  ⟨m, 2 * m, hm, by omega, fun x y => x.val = 0 ∨ y.val ≠ x.val⟩

/-- The last clause of (7), its first case: one vertex only has degree `D`. -/
theorem one_full_degree_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    2 ≤ G.a ∧ (G.a : ℚ) < 995 / 1000 * G.b ∧ G.degreeCount G.maxDeg = 1 := by
  obtain ⟨m, hm'⟩ : ∃ m, n₀ + 100000 ≤ m := ⟨_, le_rfl⟩
  have hm : 0 < m := by omega
  have hle : ∀ v, (oneFull m hm).compl.deg v ≤ 1 := by
    rintro (x | y)
    · refine (BipGraph.deg_inl _ _).trans_le
        ((Set.ncard_le_one_iff (Set.toFinite _)).2 fun {i j} hi hj => ?_)
      exact Fin.ext ((not_not.1 (not_or.1 hi).2).trans (not_not.1 (not_or.1 hj).2).symm)
    · refine (BipGraph.deg_inr _ _).trans_le
        ((Set.ncard_le_one_iff (Set.toFinite _)).2 fun {i j} hi hj => ?_)
      exact Fin.ext ((not_not.1 (not_or.1 hi).2).symm.trans (not_not.1 (not_or.1 hj).2))
  have h0 : (oneFull m hm).deg (Sum.inl ⟨0, hm⟩) = 2 * m := by
    refine ((oneFull m hm).deg_inl _).trans ?_
    rw [Set.eq_univ_of_forall (s := {y | (oneFull m hm).adj ⟨0, hm⟩ y}) fun y => Or.inl rfl,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hx : ∀ x : Fin m, x.val ≠ 0 → (oneFull m hm).deg (Sum.inl x) < 2 * m := fun x hx => by
    have h1 : (oneFull m hm).compl.deg (Sum.inl x) + (oneFull m hm).deg (Sum.inl x) = 2 * m :=
      (oneFull m hm).compl_deg_inl x
    have h2 : (oneFull m hm).compl.deg (Sum.inl x) ≠ 0 := by
      refine fun e => ?_
      have h3 := (Set.ncard_eq_zero (Set.toFinite _)).1
        (((oneFull m hm).compl.deg_inl x).symm.trans e)
      exact Set.eq_empty_iff_forall_notMem.1 h3 ⟨x.val, by change x.val < 2 * m; omega⟩
        (not_or.2 ⟨hx, not_not.2 rfl⟩)
    omega
  have hy : ∀ y : Fin (2 * m), (oneFull m hm).deg (Sum.inr y) ≤ m := fun y => by
    have h1 : (oneFull m hm).compl.deg (Sum.inr y) + (oneFull m hm).deg (Sum.inr y) = m :=
      (oneFull m hm).compl_deg_inr y
    omega
  have hD : (oneFull m hm).maxDeg = 2 * m := by
    refine (oneFull m hm).maxDeg_eq ?_ _ h0
    rintro (x | y)
    · by_cases h : x.val = 0
      · rw [show x = ⟨0, hm⟩ from Fin.ext h]; exact h0.le
      · exact (hx x h).le
    · exact (hy y).trans (by omega)
  refine ⟨oneFull m hm, by change n₀ ≤ max m (2 * m); omega,
    nearComplete_of_compl hle ?_ ?_, by change 2 ≤ m; omega, ?_, ?_⟩
  · change 100000 * 1 ≤ m; omega
  · change 100000 * 1 ≤ 2 * m; omega
  · change (m : ℚ) < 995 / 1000 * ((2 * m : ℕ) : ℚ)
    have : (0 : ℚ) < m := by exact_mod_cast hm
    push_cast
    linarith
  · rw [BipGraph.degreeCount, hD]
    refine Set.ncard_eq_one.2 ⟨Sum.inl ⟨0, hm⟩, Set.eq_singleton_iff_unique_mem.2 ⟨h0, ?_⟩⟩
    rintro (x | y) h
    · by_contra hne
      exact (hx x fun e => hne (congrArg Sum.inl (Fin.ext e))).ne h
    · have h1 := hy y
      have h2 : (oneFull m hm).deg (Sum.inr y) = 2 * m := h
      omega

/-- The last clause of (7), its second case: in `K_{2,b}` with `b` large, both vertices of `A` have
degree `D`. -/
theorem two_full_degrees_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧
    2 ≤ G.a ∧ (G.a : ℚ) < 995 / 1000 * G.b ∧ G.degreeCount G.maxDeg ≠ 1 := by
  have hb : 0 < n₀ + 4 := by omega
  refine ⟨full 2 (n₀ + 4) two_pos hb, by change n₀ ≤ max 2 (n₀ + 4); omega,
    nearComplete_full _ _, le_rfl, ?_, fun h => ?_⟩
  · have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
    push_cast
    linarith
  · have hD : (full 2 (n₀ + 4) two_pos hb).maxDeg = n₀ + 4 := maxDeg_full.trans (by omega)
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 h
    have h1 : ∀ x : Fin 2, (Sum.inl x : (full 2 (n₀ + 4) two_pos hb).V) = v := fun x => by
      have : (Sum.inl x : (full 2 (n₀ + 4) two_pos hb).V) ∈ ({v} : Set _) :=
        hv ▸ (deg_full_inl x).trans hD.symm
      exact this
    exact zero_ne_one (α := Fin 2) (Sum.inl_injective ((h1 0).trans (h1 1).symm))

/-- The first clause of (4b): `J` consists of an odd number of 4-cycles. Here `d = 0`, `n - D = 2`,
and `χ''(G) = D + 1`. -/
theorem packing_premises (n₀ : ℕ) : ∃ G : BipGraph, n₀ ≤ G.N ∧ G.NearComplete ∧ G.a = G.b ∧
    G.maxDeg + 2 ≤ G.a ∧ G.shortfall ≤ G.a - G.maxDeg - 2 ∧ G.chi = G.maxDeg + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, n₀ + 100000 ≤ t := ⟨_, le_rfl⟩
  have hm : 0 < 2 * t + 1 := by omega
  obtain ⟨hD, hc⟩ := chi_offSquares t hm
  refine ⟨offSquares (2 * t + 1) hm,
    by change n₀ ≤ max (2 * (2 * t + 1)) (2 * (2 * t + 1)); omega,
    nearComplete_of_compl (k := 2) (fun v => (compl_deg_offSquares v).le) ?_ ?_, rfl, ?_, ?_, hc⟩
  · change 100000 * 2 ≤ 2 * (2 * t + 1); omega
  · change 100000 * 2 ≤ 2 * (2 * t + 1); omega
  · rw [hD]; change 4 * t + 2 ≤ 2 * (2 * t + 1); omega
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [((offSquares (2 * t + 1) hm).shortfall_eq rfl).1]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 : 2 + (offSquares (2 * t + 1) hm).deg (Sum.inl x) = 2 * (2 * t + 1) :=
      (congrArg (· + _) (compl_deg_offSquares (Sum.inl x)).symm).trans
        ((offSquares (2 * t + 1) hm).compl_deg_inl x)
    unfold BipGraph.deficiency
    omega

/-! ## Colourings of a graph

The test graphs are `edge1` (one edge), `void1` (two isolated vertices) and `star2` (a vertex of `A`
joined to two vertices of `B`). -/

/-- The two edges of a star get two colours. -/
theorem isProperEdgeColouring_pos :
    IsProperEdgeColouring star2.graph (star2.edgeColouring fun _ y => y) :=
  BipGraph.isProper_edgeColouring (fun _ _ _ _ _ h => h)
    fun x x' _ _ _ h => absurd (Subsingleton.elim (α := Fin 1) x x') h

theorem isProperEdgeColouring_neg :
    ¬ IsProperEdgeColouring star2.graph fun _ => (0 : Fin 1) := fun h =>
  h (fullEdge 0 0) (fullEdge 0 1) (fun e => by
    have := congrArg Subtype.val e
    simp [fullEdge] at this) ⟨Sum.inl 0, by simp [fullEdge], by simp [fullEdge]⟩ rfl

/-- The centre of a star sees both colours, and a leaf sees one. -/
theorem seen_pos : seen star2.graph (star2.edgeColouring fun _ y => y) (Sum.inl 0) = Set.univ ∧
    seen star2.graph (star2.edgeColouring fun _ y => y) (Sum.inr 1) = {(1 : Fin 2)} := by
  constructor
  · rw [BipGraph.seen_inl]
    exact Set.eq_univ_of_forall fun k => ⟨k, trivial, rfl⟩
  · rw [BipGraph.seen_inr]
    refine Set.ext fun k => ⟨?_, fun h => ⟨(0 : Fin 1), trivial, Eq.symm h⟩⟩
    rintro ⟨_, _, rfl⟩
    rfl

/-- A leaf does not see the colour of the other edge. -/
theorem seen_neg :
    (0 : Fin 2) ∉ seen star2.graph (star2.edgeColouring fun _ y => y) (Sum.inr 1) := by
  rw [seen_pos.2]
  decide

/-- One edge and its two ends need three different colours. -/
theorem isTotalColouring_pos : IsTotalColouring edge1.graph
    (Sum.elim (fun _ => (0 : Fin 3)) fun _ => 1) (edge1.edgeColouring fun _ _ => 2) :=
  BipGraph.isTotal_edgeColouring
    (fun _ y y' _ _ h => absurd (Subsingleton.elim (α := Fin 1) y y') h)
    (fun x x' _ _ _ h => absurd (Subsingleton.elim (α := Fin 1) x x') h)
    fun _ _ _ => ⟨by simp, by simp, by simp⟩

/-- A vertex must not have the colour of an edge at it. -/
theorem isTotalColouring_neg : ¬ IsTotalColouring edge1.graph
    (Sum.elim (fun _ => (0 : Fin 3)) fun _ => 1) (edge1.edgeColouring fun _ _ => 1) := by
  intro h
  refine h.2.2 (Sum.inr 0) ?_
  rw [BipGraph.seen_inr]
  exact ⟨(0 : Fin 1), trivial, rfl⟩

/-- `χ''(K₂) = 3 = D + 2`, so `K₂` is Type 2. -/
theorem totalChromaticNumber_pos : totalChromaticNumber edge1.graph = 3 := by
  refine totalChromaticNumber_eq _ ⟨_, _, isTotalColouring_pos⟩ ?_
  rintro m ⟨f, g, h⟩
  have h1 : f (Sum.inl 0) ≠ f (Sum.inr 0) :=
    h.1 _ _ ((BipGraph.graph_adj_lr edge1).2 trivial)
  have h2 : f (Sum.inl 0) ≠ g (fullEdge 0 0) := fun e =>
    h.2.2 (Sum.inl 0) ⟨fullEdge 0 0, by simp [fullEdge], e.symm⟩
  have h3 : f (Sum.inr 0) ≠ g (fullEdge 0 0) := fun e =>
    h.2.2 (Sum.inr 0) ⟨fullEdge 0 0, by simp [fullEdge], e.symm⟩
  have h4 : ({f (Sum.inl 0), f (Sum.inr 0), g (fullEdge 0 0)} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  calc 3 = _ := h4.symm
    _ ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    _ = m := Fintype.card_fin m

/-- Without edges one colour suffices: `χ'' = 1 = D + 1`. -/
theorem chi_void1 : totalChromaticNumber void1.graph = 1 :=
  totalChromaticNumber_eq _ ⟨fun _ => 0, fun _ => 0, fun u v h => absurd h (not_adj_void1 u v),
    fun e => isEmpty_edge_void1.elim e, fun _ ⟨e, _⟩ => isEmpty_edge_void1.elim e⟩
    fun _ ⟨f, _⟩ => (f (Sum.inl 0)).pos

theorem totalChromaticNumber_neg : totalChromaticNumber void1.graph ≠ 2 := by
  rw [chi_void1]; decide

/-- The star with two leaves: the centre sees `{0, 1}` and the leaves see `{0}` and `{1}`. -/
theorem hasDistinguishingColouring_pos : HasDistinguishingColouring star2.graph 2 := by
  refine ⟨star2.edgeColouring fun _ y => y, isProperEdgeColouring_pos, ?_⟩
  have hl : ∀ y : Fin 2, seen star2.graph (star2.edgeColouring fun _ y => y) (Sum.inr y) = {y} := by
    intro y
    rw [BipGraph.seen_inr]
    refine Set.ext fun k => ⟨?_, fun h => ⟨(0 : Fin 1), trivial, Eq.symm h⟩⟩
    rintro ⟨_, _, rfl⟩
    rfl
  have hc : ∀ x : Fin 1, seen star2.graph (star2.edgeColouring fun _ y => y) (Sum.inl x) =
      Set.univ := fun x => by rw [Subsingleton.elim x 0]; exact seen_pos.1
  have hne : ∀ y : Fin 2, (Set.univ : Set (Fin 2)) ≠ {y} := fun y h => by
    have h0 : (0 : Fin 2) ∈ ({y} : Set (Fin 2)) := h ▸ Set.mem_univ _
    have h1 : (1 : Fin 2) ∈ ({y} : Set (Fin 2)) := h ▸ Set.mem_univ _
    exact absurd ((Set.mem_singleton_iff.1 h0).trans (Set.mem_singleton_iff.1 h1).symm) (by decide)
  rintro (x | y) (x' | y') h
  · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) x x')) h
  · rw [hc x, hl y']; exact hne y'
  · rw [hc x', hl y]; exact (hne y).symm
  · rw [hl y, hl y']; exact fun e => h (congrArg Sum.inr (Set.singleton_injective e))

/-- The two ends of `K₂` always see the same colour. -/
theorem hasDistinguishingColouring_neg (k : ℕ) : ¬ HasDistinguishingColouring edge1.graph k := by
  rintro ⟨g, _, h⟩
  refine h (Sum.inl 0) (Sum.inr 0) (by simp) (Set.ext fun c => ?_)
  have hall : ∀ (e : edge1.graph.edgeSet) (v : edge1.V), v ∈ (e : Sym2 edge1.V) := by
    intro e v
    obtain ⟨x, y, _, he⟩ := edge1.exists_ends e
    rw [he, Sym2.mem_iff]
    rcases v with v | v
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v x))
    · exact Or.inr (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) v y))
  exact ⟨fun ⟨e, _, h⟩ => ⟨e, hall _ _, h⟩, fun ⟨e, _, h⟩ => ⟨e, hall _ _, h⟩⟩

theorem matchingNumber_pos : matchingNumber edge1.graph = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨{s(Sum.inl 0, Sum.inr 0)}, ?_, ?_, rfl⟩, ?_⟩
  · rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact (fullEdge 0 0).2
  · intro e he e' he' hne
    exact absurd ((Finset.mem_singleton.1 he).trans (Finset.mem_singleton.1 he').symm) hne
  · rintro m ⟨M, hM, _, rfl⟩
    refine Finset.card_le_one.2 fun e he e' he' => ?_
    obtain ⟨x, y, _, h⟩ := edge1.exists_ends ⟨e, hM he⟩
    obtain ⟨x', y', _, h'⟩ := edge1.exists_ends ⟨e', hM he'⟩
    rw [Subsingleton.elim (α := Fin 1) x' x, Subsingleton.elim (α := Fin 1) y' y] at h'
    exact h.trans h'.symm

/-- A star has two edges and no two disjoint ones. -/
theorem matchingNumber_neg : matchingNumber star2.graph ≠ 2 := by
  refine ne_of_lt (lt_of_le_of_lt (csSup_le ⟨0, ∅, by simp, by simp, rfl⟩ ?_) one_lt_two)
  rintro m ⟨M, hM, hd, rfl⟩
  refine Finset.card_le_one.2 fun e he e' he' => ?_
  by_contra hne
  obtain ⟨x, y, _, h⟩ := star2.exists_ends ⟨e, hM he⟩
  obtain ⟨x', y', _, h'⟩ := star2.exists_ends ⟨e', hM he'⟩
  rw [Subsingleton.elim (α := Fin 1) x' x] at h'
  refine hd e he e' he' hne (Sum.inl x) ⟨?_, ?_⟩
  · exact (congrArg (Sum.inl x ∈ ·) h).mpr (Sym2.mem_mk_left _ _)
  · exact (congrArg (Sum.inl x ∈ ·) h').mpr (Sym2.mem_mk_left _ _)

/-- A star has no cycle. -/
theorem squareFree_pos : SquareFree star2.graph :=
  BipGraph.squareFree_of_adj fun x x' _ _ h => absurd (Subsingleton.elim (α := Fin 1) x x') h

/-- The closed walk `0, 1, 2, 3, 0` in `K₄` is a 4-cycle. -/
theorem squareFree_neg : ¬ SquareFree (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  let c : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
      (.cons (v := 0) (by decide) .nil)))
  refine h 0 c ?_ rfl
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, ?_, ?_⟩
  · decide
  · exact fun e => absurd (congrArg SimpleGraph.Walk.length e) (by decide)
  · decide

/-- `K_{2,2}` contains itself, with `s = 2` and `s - 1 = 1`. -/
theorem hasBicliquePacking_pos :
    HasBicliquePacking (completeBipartiteGraph (Fin 2) (Fin 2)) 1 :=
  ⟨1, fun _ => 2, fun _ => SimpleGraph.Copy.id _, fun _ => le_rfl,
    fun i j h => absurd (Subsingleton.elim i j) h, by simp⟩

/-- One vertex has no room for a `K_{s,s}` with `s ≥ 2`. -/
theorem hasBicliquePacking_neg : ¬ HasBicliquePacking (⊥ : SimpleGraph (Fin 1)) 1 := by
  rintro ⟨r, s, φ, hs, _, h⟩
  have hr : ∀ i : Fin r, False := by
    intro i
    have h1 := Fintype.card_le_of_injective _ (φ i).injective
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    have := hs i
    omega
  have : IsEmpty (Fin r) := ⟨hr⟩
  simp at h

/-- `K₂` is one `K_{1,1}`. -/
theorem hasBicliquePartition_pos :
    HasBicliquePartition (completeBipartiteGraph (Fin 1) (Fin 1)) 1 := by
  refine ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty, by simp, fun U hU => ?_⟩
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hU
  subst hU
  refine ⟨1, le_rfl, ⟨?_⟩⟩
  rw [Finset.coe_univ]
  exact SimpleGraph.induceUnivIso _

/-- An isolated vertex lies in no induced `K_{s,s}` with `s ≥ 1`. -/
theorem hasBicliquePartition_neg (m : ℕ) : ¬ HasBicliquePartition (⊥ : SimpleGraph (Fin 1)) m := by
  rintro ⟨Q, _, h⟩
  obtain ⟨U, hU, _⟩ := Q.exists_mem (Finset.mem_univ 0)
  obtain ⟨s, hs, ⟨φ⟩⟩ := h U hU
  have h1 := Fintype.card_le_of_injective _ (Subtype.val_injective.comp φ.symm.injective)
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  omega

/-! ## Bipartite graphs -/

theorem bipGraph_pos : (edge1 : BipGraph).a = 1 ∧ (edge1 : BipGraph).b = 1 ∧
    (edge1 : BipGraph).adj (0 : Fin 1) (0 : Fin 1) :=
  ⟨rfl, rfl, trivial⟩

/-- No `BipGraph` has an empty side. -/
theorem bipGraph_neg : ¬ ∃ G : BipGraph, G.a = 0 ∨ G.b = 0 :=
  fun ⟨G, h⟩ => h.elim G.a_pos.ne' G.b_pos.ne'

theorem vertices_pos : Fintype.card (BipGraph.V star2) = 3 := rfl

theorem vertices_neg : Fintype.card (BipGraph.V star2) ≠ 2 := by decide

theorem graph_pos : (BipGraph.graph star2).Adj (Sum.inl 0) (Sum.inr 1) :=
  (BipGraph.graph_adj_lr star2).2 trivial

/-- Vertices of the same side are not adjacent. -/
theorem graph_neg : ¬ (BipGraph.graph star2).Adj (Sum.inr 0) (Sum.inr 1) :=
  BipGraph.graph_adj_rr star2

theorem compl_pos : (BipGraph.compl void1).adj (0 : Fin 1) (0 : Fin 1) := fun h => h

theorem compl_neg : ¬ (BipGraph.compl edge1).adj (0 : Fin 1) (0 : Fin 1) := fun h => h trivial

theorem N_pos : BipGraph.N star2 = 2 := rfl

theorem N_neg : BipGraph.N star2 ≠ 1 := by decide

theorem deg_pos : BipGraph.deg star2 (Sum.inl 0) = 2 := deg_full_inl (0 : Fin 1)

theorem deg_neg : BipGraph.deg star2 (Sum.inr 0) ≠ 2 := by
  rw [deg_full_inr (0 : Fin 2)]; decide

theorem maxDeg_pos : BipGraph.maxDeg star2 = 2 := maxDeg_full

theorem maxDeg_neg : BipGraph.maxDeg void1 ≠ 1 := by rw [maxDeg_void]; decide

theorem edgeCount_pos : BipGraph.edgeCount star2 = 2 := by
  rw [BipGraph.edgeCount_eq_sum_A]
  exact (Fin.sum_univ_one _).trans deg_pos

theorem edgeCount_neg : BipGraph.edgeCount void1 ≠ 1 := by
  rw [BipGraph.edgeCount_eq_sum_A, Finset.sum_eq_zero fun x _ => deg_void _]; decide

theorem chi_pos : BipGraph.chi edge1 = BipGraph.maxDeg edge1 + 2 := by
  rw [maxDeg_edge1]; exact totalChromaticNumber_pos

theorem chi_neg : BipGraph.chi void1 ≠ BipGraph.maxDeg void1 + 2 := by
  rw [maxDeg_void]; exact totalChromaticNumber_neg

theorem nearComplete_pos : BipGraph.NearComplete star2 := nearComplete_full _ _

theorem nearComplete_neg : ¬ BipGraph.NearComplete void1 := by
  intro h
  have h1 := h.1 0
  rw [deg_void] at h1
  change (1 - 1 / 100000 : ℚ) * ((1 : ℕ) : ℚ) ≤ ((0 : ℕ) : ℚ) at h1
  norm_num at h1

/-- A leaf of the star with `D = 2` has degree `1`. -/
theorem deficiency_pos : BipGraph.deficiency star2 (Sum.inr 0) = 1 := by
  rw [BipGraph.deficiency, maxDeg_pos, deg_full_inr (0 : Fin 2)]

theorem deficiency_neg : BipGraph.deficiency star2 (Sum.inl 0) ≠ 1 := by
  rw [BipGraph.deficiency, maxDeg_pos, deg_pos]; decide

/-- `n = 2`, `D = 1` and `e(G) = 1`, so `d = 2 · 1 - 1 = 1`. -/
theorem shortfall_pos : BipGraph.shortfall corner = 1 := by
  have h : corner.edgeCount = 1 := by
    rw [BipGraph.edgeCount_eq_sum_A]
    refine (Fin.sum_univ_two _).trans ?_
    rw [deg_corner.1, deg_corner.2.1]
  rw [BipGraph.shortfall, h, maxDeg_corner]
  rfl

theorem shortfall_neg : BipGraph.shortfall void1 ≠ 1 := by
  rw [BipGraph.shortfall, maxDeg_void]
  change 1 * 0 - _ ≠ 1
  omega

/-- The premises of `shortfall_eq_sum`, with a shortfall that is not `0`. -/
theorem shortfall_eq_sum_premises : ∃ G : BipGraph, G.a = G.b ∧ G.shortfall ≠ 0 :=
  ⟨corner, rfl, by rw [shortfall_pos]; decide⟩

/-- The premises of `packing_of_type_one`, with a number `n - D - 1 - d` that is not `0`: two
isolated vertices on each side, so `n = 2`, `D = d = 0` and `χ'' = 1`. -/
theorem packing_of_type_one_premises : ∃ G : BipGraph, G.a = G.b ∧ G.chi = G.maxDeg + 1 ∧
    G.a - G.maxDeg - 1 - G.shortfall = 1 := by
  have hadj : ∀ u v : (void 2 2 two_pos two_pos).V, ¬ (void 2 2 two_pos two_pos).graph.Adj u v := by
    rintro (x | y) (x' | y')
    · exact BipGraph.graph_adj_ll _
    · exact fun h => (BipGraph.graph_adj_lr (void 2 2 two_pos two_pos)).1 h
    · exact fun h => (BipGraph.graph_adj_rl (void 2 2 two_pos two_pos)).1 h
    · exact BipGraph.graph_adj_rr _
  have he : IsEmpty (void 2 2 two_pos two_pos).graph.edgeSet := by
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    induction e using Sym2.ind with
    | _ u v => exact hadj u v he
  refine ⟨void 2 2 two_pos two_pos, rfl, ?_, ?_⟩
  · rw [maxDeg_void]
    exact totalChromaticNumber_eq _ ⟨fun _ => 0, fun _ => 0, fun u v h => absurd h (hadj u v),
      fun e => he.elim e, fun _ ⟨e, _⟩ => he.elim e⟩ fun _ ⟨f, _⟩ => (f (Sum.inl 0)).pos
  · rw [BipGraph.shortfall, maxDeg_void]
    change 2 - 0 - 1 - (2 * 0 - _) = 1
    omega

/-! ## The hypotheses of the other compared theorems

For each compared theorem without a cited theorem, a proof that its hypotheses can be met. -/

theorem type_one_or_two_nonvacuous : ∃ (_ : BipGraph), True := ⟨edge1, trivial⟩

theorem shortfall_eq_sum_nonvacuous : ∃ (G : BipGraph) (_ : G.a = G.b), True :=
  let ⟨G, h, _⟩ := shortfall_eq_sum_premises
  ⟨G, h, trivial⟩

theorem packing_of_type_one_nonvacuous :
    ∃ (G : BipGraph) (_ : G.a = G.b) (_ : G.chi = G.maxDeg + 1), True :=
  let ⟨G, h, h1, _⟩ := packing_of_type_one_premises
  ⟨G, h, h1, trivial⟩

theorem square_free_type_two_examples_nonvacuous : ∃ (h : ℕ) (_ : 2 ≤ h), True :=
  ⟨2, le_rfl, trivial⟩

theorem half_deficiency_type_two_examples_nonvacuous : ∃ (d : ℕ) (_ : Even d) (_ : 6 ≤ d), True :=
  ⟨6, by decide, le_rfl, trivial⟩

/-! ## Prescribed absences -/

theorem absentA_pos : BipGraph.absentA star2 (q := 1) (fun _ => {0}) 0 = 1 := by decide

theorem absentA_neg : BipGraph.absentA star2 (q := 1) (fun _ => ∅) 0 ≠ 1 := by decide

theorem absentB_pos : BipGraph.absentB star2 (q := 1) (fun _ => {0}) 0 = 2 := by decide

theorem absentB_neg : BipGraph.absentB star2 (q := 1) (fun _ => {0}) 0 ≠ 1 := by decide

/-- The colour is absent everywhere, so it is seen at no vertex of either side. -/
theorem balanced_pos : BipGraph.Balanced star2 (q := 1) fun _ => {0} := by
  unfold BipGraph.Balanced; decide

/-- The colour is absent nowhere, and the sides have `1` and `2` vertices. -/
theorem balanced_neg : ¬ BipGraph.Balanced star2 (q := 1) fun _ => ∅ := by
  unfold BipGraph.Balanced; decide

theorem paletteHypotheses_pos (n₀ : ℕ) : ∃ (G : BipGraph) (q : ℕ) (P : G.V → Finset (Fin q)),
    n₀ ≤ G.N ∧ G.PaletteHypotheses q P := palette_premises n₀

/-- Fewer colours than the maximum degree are not allowed. -/
theorem paletteHypotheses_neg : ¬ BipGraph.PaletteHypotheses star2 1 fun _ => ∅ := fun h => by
  have := h.maxDeg_le
  rw [maxDeg_pos] at this
  omega

/-- One colour on one edge is absent at neither end. -/
theorem realisesAbsences_pos : BipGraph.RealisesAbsences edge1 1 fun _ => ∅ := by
  refine ⟨edge1.edgeColouring fun _ _ => 0, BipGraph.isProper_edgeColouring
    (fun _ y y' _ _ h => absurd (Subsingleton.elim (α := Fin 1) y y') h)
    (fun x x' _ _ _ h => absurd (Subsingleton.elim (α := Fin 1) x x') h), ?_⟩
  rintro (x | y) c
  · rw [BipGraph.seen_inl]
    exact iff_of_false (Finset.notMem_empty _)
      (not_not.2 ⟨(0 : Fin 1), trivial, Subsingleton.elim _ _⟩)
  · rw [BipGraph.seen_inr]
    exact iff_of_false (Finset.notMem_empty _)
      (not_not.2 ⟨(0 : Fin 1), trivial, Subsingleton.elim _ _⟩)

/-- The only colour cannot be absent at the ends of an edge. -/
theorem realisesAbsences_neg : ¬ BipGraph.RealisesAbsences edge1 1 fun _ => {0} := by
  rintro ⟨g, _, h⟩
  exact (h (Sum.inl 0) 0).1 (Finset.mem_singleton_self _)
    ⟨fullEdge 0 0, by simp [fullEdge], Subsingleton.elim _ _⟩

/-- Without edges, `D = 0` and all vertices get the one colour, which is absent everywhere. -/
theorem hasAbsenceSystem_pos : BipGraph.HasAbsenceSystem void1 := by
  refine ⟨fun _ => {0}, fun _ => 0, fun v => ?_, fun u v h => absurd h (not_adj_void1 u v),
    fun _ => Finset.mem_singleton_self _, fun c => ?_⟩
  · rw [deg_void, maxDeg_void]; rfl
  · have hc : c = 0 := by
      have h1 := c.2
      have h2 : void1.maxDeg = 0 := maxDeg_void
      exact Fin.ext (by simp; omega)
    subst hc
    simp [BipGraph.absentA, BipGraph.absentB]

/-- For `K₂` every vertex misses exactly one of the two colours, its own, and these differ. So the
colour of the vertex in `A` is seen in `B` and not in `A`. -/
theorem hasAbsenceSystem_neg : ¬ BipGraph.HasAbsenceSystem edge1 := by
  rintro ⟨P, f, hP, hf, hfP, hb⟩
  have h1 : P (Sum.inr 0) = {f (Sum.inr 0)} := by
    have hcard : (P (Sum.inr 0)).card = 1 := by
      rw [hP, maxDeg_edge1, deg_full_inr (0 : Fin 1)]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
    have := hfP (Sum.inr 0)
    rw [hc, Finset.mem_singleton] at this
    rw [hc, this]
  have h2 : f (Sum.inl 0) ∉ P (Sum.inr 0) := by
    rw [h1, Finset.mem_singleton]
    exact hf _ _ ((BipGraph.graph_adj_lr edge1).2 trivial)
  have h3 := hb (f (Sum.inl 0))
  have h4 : edge1.absentA P (f (Sum.inl 0)) = 1 := by
    refine Finset.card_eq_one.2 ⟨0, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun x _ => ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfP _⟩
    · exact Subsingleton.elim (α := Fin 1) x 0
  have h5 : edge1.absentB P (f (Sum.inl 0)) = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ h => h2 ?_)
    rwa [Subsingleton.elim (α := Fin 1) y 0] at h
  rw [h4, h5] at h3
  exact absurd h3 (by decide)

/-- No missing edges: the digraph without arcs. -/
theorem hasMissingDigraph_pos : BipGraph.HasMissingDigraph edge1 :=
  ⟨⟨fun _ _ => False⟩, fun _ h => h, fun y => by simp⟩

/-- One vertex in `B` with one non-neighbour would need a loop. -/
theorem hasMissingDigraph_neg : ¬ BipGraph.HasMissingDigraph void1 := by
  rintro ⟨R, hl, h⟩
  have h1 : {z | R.Adj (0 : Fin 1) z}.ncard = 1 :=
    (h 0).1.trans (ncard_eq_one (n := 1) 0 fun j =>
      iff_of_true (fun h => h) (Subsingleton.elim _ _))
  rw [(Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun z hz => hl 0 (by
    rwa [Subsingleton.elim (α := Fin 1) z 0] at hz))] at h1
  exact absurd h1 (by decide)

theorem degreeCount_pos : BipGraph.degreeCount star2 1 = 2 := by rw [degreeCount_star2]; rfl

theorem degreeCount_neg : BipGraph.degreeCount star2 2 ≠ 2 := by rw [degreeCount_star2]; decide

/-- Two vertices of degree `1` and one of degree `2`: `k = 2`. -/
theorem isCountingBound_pos : BipGraph.IsCountingBound star2 2 := by
  constructor
  · intro j
    rw [degreeCount_star2]
    split_ifs with h1 h2
    · subst h1; decide
    · subst h2; decide
    · exact Nat.zero_le _
  · intro k hk
    have := hk 1
    rwa [degreeCount_pos, Nat.choose_one_right] at this

theorem isCountingBound_neg : ¬ BipGraph.IsCountingBound star2 3 := fun h =>
  absurd (h.2 isCountingBound_pos.1) (by decide)

/-! ## The classes of input graphs -/

theorem not_fixedGap_edge1 (n₀ : ℕ) : ¬ BipGraph.FixedGap n₀ 1 edge1 := by
  rintro ⟨-, -, -, h⟩
  rw [maxDeg_edge1] at h
  exact absurd h (by decide)

/-- `K₂` has `D = n`, not `D = n - 1`. -/
theorem fixedGap_neg (n₀ : ℕ) : ¬ BipGraph.FixedGap n₀ 1 edge1 := not_fixedGap_edge1 n₀

theorem sparseGapOne_neg (n₀ : ℕ) : ¬ BipGraph.SparseGapOne n₀ edge1 :=
  fun h => not_fixedGap_edge1 n₀ h.1

/-- In `K_{n,n}` minus a perfect matching the complement has no vertex of degree more than 3. For large
`n` this graph is in the class `SparseGapOne n₀`. -/
theorem sparseGapTwo_neg (n₀ n : ℕ) (hn : 0 < n) : ¬ BipGraph.SparseGapTwo n₀ (offDiag n hn) := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (h.trans_ne two_ne_zero)
  have h3 : 3 < (offDiag n hn).compl.deg v := hv
  rw [compl_deg_offDiag] at h3
  omega

/-- The sides of the star have `1` and `2` vertices, and the class asks for equal sides. -/
theorem regularComplement_neg (n₀ : ℕ) (t : ℝ) : ¬ BipGraph.RegularComplement n₀ t star2 := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- `K₂` is written `1 0 1 0 1`. -/
theorem encode_pos : BipGraph.encode edge1 = [true, false, true, false, true] := by
  simp [BipGraph.encode, List.finRange_succ]

theorem encode_neg : BipGraph.encode edge1 ≠ BipGraph.encode void1 := by
  simp [BipGraph.encode, List.finRange_succ]

theorem encodeIn_pos : BipGraph.encodeIn (fun G => G.a = 1) ⟨edge1, rfl⟩ =
    [true, false, true, false, true] := encode_pos

theorem encodeIn_neg : BipGraph.encodeIn (fun G => G.a = 1) ⟨edge1, rfl⟩ ≠
    BipGraph.encodeIn (fun G => G.a = 1) ⟨void1, rfl⟩ := encode_neg

theorem typeOneIn_pos : BipGraph.TypeOneIn (fun G => G.a = 1) ⟨void1, rfl⟩ := by
  change void1.chi = void1.maxDeg + 1
  rw [maxDeg_void]; exact chi_void1

theorem typeOneIn_neg : ¬ BipGraph.TypeOneIn (fun G => G.a = 1) ⟨edge1, rfl⟩ := by
  change ¬ edge1.chi = edge1.maxDeg + 1
  rw [chi_pos]; omega

/-- Different graphs have different bit strings. -/
theorem encode_injective : Injective BipGraph.encode := by
  classical
  rintro ⟨a, b, ha, hb, R⟩ ⟨a', b', ha', hb', R'⟩ h
  have h1 := congrArg lead h
  simp only [BipGraph.encode, lead_replicate] at h1
  subst h1
  replace h := List.tail_eq_of_cons_eq (List.append_cancel_left h)
  have h2 := congrArg lead h
  simp only [lead_replicate] at h2
  subst h2
  replace h := List.tail_eq_of_cons_eq (List.append_cancel_left h)
  congr 1
  funext x y
  have hx := flatMap_rows (n := b) (fun x => (List.finRange b).map fun y => decide (R x y))
    (by simp) (List.finRange a) x (by simp) y y.2
  have hx' := flatMap_rows (n := b) (fun x => (List.finRange b).map fun y => decide (R' x y))
    (by simp) (List.finRange a) x (by simp) y y.2
  have := hx.symm.trans ((congrArg (·[x.val * b + y.val]?) h).trans hx')
  simpa using this

/-! ## Polynomial time and NP -/

theorem pairCode_pos : pairCode [true, false] [false, true] =
    [true, true, true, false, false, false, true] := rfl

theorem pairCode_neg : pairCode [] [false] ≠ pairCode [false] [] := by decide

/-- A pair can be read from its bit string. -/
theorem pairCode_inj (x c x' c' : List Bool) :
    pairCode x c = pairCode x' c' ↔ x = x' ∧ c = c' := by
  constructor
  · intro h
    have := congrArg unpair h
    rw [unpair_pairCode, unpair_pairCode] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩; rfl

private theorem iterate_halt {σ : Type*} (f : σ → Option σ) {a : Option σ} {b c : σ} {m n : ℕ}
    (hb : (flip Bind.bind f)^[m] a = some b) (hc : (flip Bind.bind f)^[n] a = some c)
    (fb : f b = none) (hmn : m ≤ n) : b = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [iterate_add_apply, hb] at hc
  cases k with
  | zero => exact Option.some.inj hc
  | succ k =>
    have h1 : flip Bind.bind f (some b) = none := fb
    have h2 : ∀ k, (flip Bind.bind f)^[k] (none : Option σ) = none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply]; exact ih
    rw [iterate_succ_apply, h1, h2] at hc
    cases hc

/-- A machine has at most one output on every input. -/
private theorem outputs_unique {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {r s : List (tm.Γ tm.k₁)}
    (hr : Turing.TM2Outputs tm l (some r)) (hs : Turing.TM2Outputs tm l (some s)) : r = s := by
  have h : Turing.haltList tm r = Turing.haltList tm s := by
    rcases le_total hr.steps hs.steps with h | h
    · exact iterate_halt tm.step hr.evals_in_steps hs.evals_in_steps rfl h
    · exact (iterate_halt tm.step hs.evals_in_steps hr.evals_in_steps rfl h).symm
  have h1 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simpa [Turing.haltList] using h1

/-- For a problem in P, instances with the same bit string have the same answer. -/
theorem InP.same {α : Type} {enc : α → List Bool} {P : α → Prop} (h : InP enc P) {a b : α}
    (hab : enc a = enc b) (ha : P a) : P b := by
  obtain ⟨V, ⟨m⟩, hV⟩ := h
  have h1 := (hV a).1 ha
  refine (hV b).2 ?_
  have ho := (m.outputsFun a).toTM2Outputs
  have ho' := (m.outputsFun b).toTM2Outputs
  rw [hab] at ho
  have e := outputs_unique ho ho'
  have e' := List.map_injective_iff.2 m.outputAlphabet.symm.injective e
  rw [← h1]
  exact (List.cons.inj e').1.symm

/-- For a problem in NP, instances with the same bit string have the same answer. -/
theorem InNP.same {α : Type} {enc : α → List Bool} {P : α → Prop} (h : InNP enc P) {a b : α}
    (hab : enc a = enc b) (ha : P a) : P b := by
  obtain ⟨p, V, ⟨m⟩, hV⟩ := h
  obtain ⟨c, hc, h1⟩ := (hV a).1 ha
  refine (hV b).2 ⟨c, hab ▸ hc, ?_⟩
  have ho := (m.outputsFun (a, c)).toTM2Outputs
  have ho' := (m.outputsFun (b, c)).toTM2Outputs
  dsimp only at ho ho'
  rw [hab] at ho
  have e := outputs_unique ho ho'
  have e' := List.map_injective_iff.2 m.outputAlphabet.symm.injective e
  rw [← h1]
  exact (List.cons.inj e').1.symm

/-- "The side `A` has at least two vertices" is in P: the machine reads the unary number `a`. -/
theorem inP_pos : InP BipGraph.encode fun G => 2 ≤ G.a :=
  ⟨fun G => decide (2 ≤ lead G.encode),
    PolyTime.computable (fun x : List Bool => [decide (2 ≤ lead x)])
      (by have := polyTime_lead; fun_prop) fun _ => rfl,
    fun G => by simp only [BipGraph.encode, lead_replicate, decide_eq_true_eq]⟩

/-- A problem is not in P if a yes-instance and a no-instance have the same bit string. -/
theorem inP_neg : ¬ InP (fun _ : Bool => []) fun b => b = true := fun h =>
  absurd (InP.same h (a := true) (b := false) rfl rfl) (by decide)

/-- Three-dimensional matching is in NP. -/
theorem inNP_pos : InNP TripleSystem.encode TripleSystem.HasMatching :=
  TripleSystem.inNP_hasMatching

/-- A problem is not in NP if a yes-instance and a no-instance have the same bit string. -/
theorem inNP_neg : ¬ InNP (fun _ : Bool => []) fun b => b = true := fun h =>
  absurd (InNP.same h (a := true) (b := false) rfl rfl) (by decide)

theorem inNP_false {α : Type} (enc : α → List Bool) : InNP enc fun _ => False :=
  ⟨0, fun _ => false, PolyTime.computable (fun _ => [false]) (PolyTime.const' _) fun _ => rfl,
    fun _ => by simp⟩

/-- A problem that contains every language in NP is NP-hard. -/
theorem npHard_pos : NPHard
    (fun a : {L : List Bool → Prop // InNP (fun x => x) L} × List Bool => a.2)
    fun a => a.1.1 a.2 := by
  intro L hL
  let m := Turing.idComputableInPolyTime fun x : List Bool => x
  exact ⟨fun x => (⟨L, hL⟩, x), ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩, fun _ => Iff.rfl⟩

/-- A problem without no-instances is not NP-hard. -/
theorem npHard_neg {α : Type} (enc : α → List Bool) : ¬ NPHard enc fun _ => True := fun h => by
  obtain ⟨f, _, hf⟩ := h (fun _ => False) (inNP_false _)
  exact (hf []).2 trivial

/-- With the cited theorem, three-dimensional matching is NP-complete. -/
theorem npComplete_pos (h : ThreeDimensionalMatchingHard) :
    NPComplete TripleSystem.encode TripleSystem.HasMatching := ⟨TripleSystem.inNP_hasMatching, h⟩

/-- A problem without no-instances is not NP-complete, although it is in NP. -/
theorem npComplete_neg {α : Type} (enc : α → List Bool) : ¬ NPComplete enc fun _ => True :=
  fun h => npHard_neg enc h.2

/-! ## The cited theorems -/

/-- One triangle. -/
theorem isTriangleDecomposition_pos :
    IsTriangleDecomposition (⊤ : SimpleGraph (Fin 3)) {Finset.univ} := by
  constructor
  · rintro t rfl
    rw [SimpleGraph.isNClique_iff]
    exact ⟨fun u _ v _ h => h, rfl⟩
  · exact fun u v _ => ⟨Finset.univ, ⟨rfl, Finset.mem_univ _, Finset.mem_univ _⟩, fun t h => h.1⟩

/-- A single edge has no decomposition into triangles. Its ends have one neighbour in one of the
other parts and none in the other. Large dense graphs without a decomposition are in
`tripartiteTriangleDecomposition_neg`. -/
theorem isTriangleDecomposition_neg (T : Set (Finset (Fin 3 × Fin 1))) :
    ¬ IsTriangleDecomposition (SimpleGraph.fromEdgeSet {s((0, 0), (1, 0))}) T := by
  rintro ⟨h1, h2⟩
  obtain ⟨t, ⟨ht, h0, -⟩, -⟩ := h2 (0, 0) (1, 0) (by simp)
  obtain ⟨hc, h3⟩ := (SimpleGraph.isNClique_iff _).1 (h1 t ht)
  have hsub : t ⊆ {(0, 0), (1, 0)} := by
    intro v hv
    by_cases hv0 : v = (0, 0)
    · simp [hv0]
    · have := hc h0 hv (Ne.symm hv0)
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this
      rcases this.1 with h | h
      · simp [h.2]
      · simp [h.2]
  have := Finset.card_le_card hsub
  rw [h3] at this
  exact absurd (this.trans Finset.card_le_two) (by decide)

theorem partDegree_tripartite {m : ℕ} (v : Fin 3 × Fin m) (j : Fin 3) (h : j ≠ v.1) :
    partDegree (tripartite m) v j = m := by
  have : {y : Fin m | (tripartite m).Adj v (j, y)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => tripartite_adj.2 h.symm
  rw [partDegree, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem partDegree_pos : partDegree (tripartite 2) (0, 0) 1 = 2 :=
  partDegree_tripartite _ _ (by decide)

/-- No neighbours inside the own part. -/
theorem partDegree_neg : partDegree (tripartite 2) (0, 0) 0 ≠ 2 := by
  have : {y : Fin 2 | (tripartite 2).Adj (0, 0) (0, y)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => tripartite_adj.1 h rfl
  rw [partDegree, this, Set.ncard_empty]
  decide

theorem partDegree_sixCycle (v : Fin 3 × Fin 2) (j : Fin 3) (h : j ≠ v.1) :
    partDegree sixCycle v j = 1 := by
  have e : {y : Fin 2 | sixCycle.Adj v (j, y)} = ↑(Finset.univ.filter fun y : Fin 2 => v ≠ (j, y) ∧
      ((j = v.1 + 1 ∧ (y = v.2 ↔ v.1 ≠ 2)) ∨ (v.1 = j + 1 ∧ (v.2 = y ↔ j ≠ 2)))) := by
    ext y
    simp [sixCycle_adj]
  rw [partDegree, e, Set.ncard_coe_finset]
  clear e
  revert v j
  decide

/-- For `γ = 1/25` only the complete tripartite graph with parts of size `m` meets the conditions, and
the triangles `(0, x), (1, y), (2, z)` with `x + y + z = 0` modulo `m` decompose it. So no `m` is too
small. -/
theorem triangleThreshold_pos : TriangleThreshold (1 / 25) 0 := by
  classical
  intro m _ H hp _ hd
  rcases m with _ | k
  · exact ⟨∅, by simp, fun u => u.2.elim0⟩
  have hadj : ∀ i j : Fin 3, i ≠ j → ∀ a b : Fin (k + 1), H.Adj (i, a) (j, b) := by
    intro i j hij a b
    have h1 := hd (i, a) j hij.symm
    have h2 : k + 1 ≤ partDegree H (i, a) j := by
      have h3 : ((k + 1 : ℕ) : ℝ) ≤ partDegree H (i, a) j := by linarith
      exact_mod_cast h3
    have h4 : {y : Fin (k + 1) | H.Adj (i, a) (j, y)} = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; exact h2)
    exact Set.eq_univ_iff_forall.1 h4 b
  let tr : (Fin 3 → Fin (k + 1)) → Finset (Fin 3 × Fin (k + 1)) := fun s =>
    Finset.univ.image fun i => (i, s i)
  have mem : ∀ s i a, (i, a) ∈ tr s ↔ s i = a := by
    intro s i a
    simp only [tr, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨i, rfl, h⟩⟩
  refine ⟨{t | ∃ s : Fin 3 → Fin (k + 1), s 0 + s 1 + s 2 = 0 ∧ t = tr s}, ?_, ?_⟩
  · rintro t ⟨s, -, rfl⟩
    rw [SimpleGraph.isNClique_iff]
    constructor
    · rintro ⟨i, a⟩ ha ⟨j, b⟩ hb hne
      have e1 := (mem s i a).1 ha
      have e2 := (mem s j b).1 hb
      refine hadj i j (fun e => hne ?_) a b
      subst e
      rw [← e1, ← e2]
    · rw [Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h, Finset.card_univ,
        Fintype.card_fin]
  · rintro ⟨i, a⟩ ⟨j, b⟩ huv
    have hij : i ≠ j := hp _ _ huv
    obtain ⟨s, hs, h1, h2⟩ : ∃ s : Fin 3 → Fin (k + 1), s 0 + s 1 + s 2 = 0 ∧ s i = a ∧ s j = b := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨![a, b, -(a + b)], by simp, rfl, rfl⟩
      · exact ⟨![a, -(a + b), b], by simp, rfl, rfl⟩
      · exact ⟨![b, a, -(a + b)], by simp; abel, rfl, rfl⟩
      · exact absurd rfl hij
      · exact ⟨![-(a + b), a, b], by simp, rfl, rfl⟩
      · exact ⟨![b, -(a + b), a], by simp, rfl, rfl⟩
      · exact ⟨![-(a + b), b, a], by simp, rfl, rfl⟩
      · exact absurd rfl hij
    refine ⟨tr s, ⟨⟨s, hs, rfl⟩, (mem _ _ _).2 h1, (mem _ _ _).2 h2⟩, ?_⟩
    rintro _ ⟨⟨s', hs', rfl⟩, h1', h2'⟩
    have e1 := ((mem _ _ _).1 h1').trans h1.symm
    have e2 := ((mem _ _ _).1 h2').trans h2.symm
    rw [eq_of_sum_eq (hs'.trans hs.symm) hij e1 e2]

/-- With `γ = -24/25` the lower bound on the numbers of neighbours is zero. Every vertex must still have
equally many neighbours in the two other parts. The cycle of length six has three parts of size two
and one neighbour of every vertex in each other part, but no triangle. -/
theorem triangleThreshold_neg : ¬ TriangleThreshold (-(24 / 25)) 0 := by
  intro h
  obtain ⟨T, h1, h2⟩ := h 2 (Nat.zero_le _) sixCycle
    (fun u v huv => by
      rw [sixCycle_adj] at huv
      revert u v
      decide)
    (fun v j j' hj hj' => (partDegree_sixCycle v j hj).trans (partDegree_sixCycle v j' hj').symm)
    (fun v j _ => by simp)
  obtain ⟨t, ⟨ht, -, -⟩, -⟩ := h2 (0, 0) (1, 0) (sixCycle_adj.2 (by decide))
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 (h1 t ht)
  rw [sixCycle_adj] at hab hac hbc
  revert a b c
  decide

/-- With the cited theorem, the complete tripartite graph with three parts of size `m` decomposes into
triangles for all large `m`. It meets all conditions of the theorem with `γ = 1/25`. -/
theorem tripartiteTriangleDecomposition_pos (h : TripartiteTriangleDecomposition) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ T, IsTriangleDecomposition (tripartite m) T := by
  obtain ⟨m₀, h⟩ := h (1 / 25) (by norm_num)
  refine ⟨m₀, fun m hm => h m hm _ ?_ ?_ ?_⟩
  · exact fun u v huv => tripartite_adj.1 huv
  · intro v j j' hj hj'
    rw [partDegree_tripartite v j hj, partDegree_tripartite v j' hj']
  · intro v j hj
    rw [partDegree_tripartite v j hj]
    norm_num

/-- In a decomposition the triangles at `(0, 0)` would match its `m` neighbours in the part `2` with
its `m - 1` neighbours in the part `1`. -/
theorem no_decomposition_tripartiteMinus {m : ℕ} (hm : 0 < m) (T : Set (Finset (Fin 3 × Fin m))) :
    ¬ IsTriangleDecomposition (tripartiteMinus m hm) T := by
  rintro ⟨h1, h2⟩
  have key : ∀ z : Fin m, ∃ w : Fin m, w ≠ ⟨0, hm⟩ ∧ ∃ t ∈ T,
      ((0 : Fin 3), (⟨0, hm⟩ : Fin m)) ∈ t ∧ ((2 : Fin 3), z) ∈ t ∧ ((1 : Fin 3), w) ∈ t := by
    intro z
    obtain ⟨t, ⟨ht, hu, hz⟩, -⟩ := h2 (0, ⟨0, hm⟩) (2, z)
      (tripartiteMinus_adj.2 ⟨by simp, by simp, by simp⟩)
    obtain ⟨hc, h3⟩ := (SimpleGraph.isNClique_iff _).1 (h1 t ht)
    obtain ⟨⟨i, w⟩, hw, hne⟩ : ∃ w ∈ t, w ∉ ({(0, ⟨0, hm⟩), (2, z)} : Finset (Fin 3 × Fin m)) := by
      by_contra hcon
      push Not at hcon
      have := (Finset.card_le_card hcon).trans Finset.card_le_two
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have e1 := tripartiteMinus_adj.1 (hc hu hw (Ne.symm hne.1))
    have e2 := tripartiteMinus_adj.1 (hc hz hw (Ne.symm hne.2))
    have aux : ∀ i : Fin 3, 0 ≠ i → 2 ≠ i → i = 1 := by decide
    obtain rfl := aux i e1.1 e2.1
    exact ⟨w, fun e => e1.2.1 ⟨rfl, by rw [e]⟩, t, ht, hu, hz, hw⟩
  choose w hw t ht hu hz hwt using key
  have hinj : Injective w := by
    intro z z' e
    have hadj : (tripartiteMinus m hm).Adj (0, ⟨0, hm⟩) (1, w z) :=
      tripartiteMinus_adj.2 ⟨by simp, by simpa using hw z, by simp⟩
    obtain ⟨s, -, hs⟩ := h2 _ _ hadj
    have e1 := hs _ ⟨ht z, hu z, hwt z⟩
    have e2 := hs _ ⟨ht z', hu z', by rw [e]; exact hwt z'⟩
    by_contra hne
    have hz' := hz z'
    rw [e2, ← e1] at hz'
    exact (tripartiteMinus_adj.1 (((SimpleGraph.isNClique_iff _).1 (h1 _ (ht z))).1 (hz z) hz'
      fun e => hne (congrArg Prod.snd e))).1 rfl
  obtain ⟨z, hz0⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨0, hm⟩
  exact hw z hz0

/-- The statement of the cited theorem is false without the condition that every vertex has equally
many neighbours in the two other parts. -/
theorem tripartiteTriangleDecomposition_neg :
    ¬ ∀ γ : ℝ, 0 < γ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ H : SimpleGraph (Fin 3 × Fin m),
      (∀ u v, H.Adj u v → u.1 ≠ v.1) →
      (∀ v j, j ≠ v.1 → (24 / 25 + γ) * m ≤ partDegree H v j) →
      ∃ T, IsTriangleDecomposition H T := by
  intro h
  obtain ⟨m₀, h⟩ := h (1 / 50) (by norm_num)
  have hm : 0 < m₀ + 50 := by omega
  obtain ⟨T, hT⟩ := h (m₀ + 50) (by omega) (tripartiteMinus _ hm)
    (fun u v huv => (tripartiteMinus_adj.1 huv).1) fun v j hj => by
      have h1 : ({⟨0, hm⟩}ᶜ : Set (Fin (m₀ + 50))) ⊆
          {y | (tripartiteMinus _ hm).Adj v (j, y)} := fun y hy =>
        tripartiteMinus_adj.2 ⟨Ne.symm hj, fun e => hy (congrArg Prod.snd e.2),
          fun e => hy (congrArg Prod.snd e.1)⟩
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      have h3 := Set.ncard_add_ncard_compl ({⟨0, hm⟩} : Set (Fin (m₀ + 50)))
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
      have h4 : m₀ + 49 ≤ partDegree (tripartiteMinus _ hm) v j := by
        unfold partDegree; omega
      have h5 : ((m₀ + 49 : ℕ) : ℝ) ≤ partDegree (tripartiteMinus _ hm) v j := by exact_mod_cast h4
      have h6 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      push_cast at h5 ⊢
      linarith
  exact no_decomposition_tripartiteMinus hm T hT

/-- The one triple `(0, 0, 0)` on three sets of size `1`. -/
def oneTriple : TripleSystem := ⟨1, fun _ _ _ => True⟩

/-- The two triples `(0, 0, 0)` and `(1, 0, 1)` on three sets of size `2`. -/
def twoTriples : TripleSystem := ⟨2, fun x y z => x = z ∧ y = 0⟩

theorem tripleSystem_pos : (oneTriple : TripleSystem).q = 1 := rfl

theorem tripleSystem_neg : twoTriples ≠ (oneTriple : TripleSystem) := fun h =>
  absurd (congrArg TripleSystem.q h) (by decide)

theorem hasMatching_pos : TripleSystem.HasMatching oneTriple :=
  ⟨{((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))}, rfl, fun _ _ => trivial, fun _ ht _ hu h =>
    absurd ((Finset.mem_singleton.1 ht).trans (Finset.mem_singleton.1 hu).symm) h⟩

/-- Both triples have the same second coordinate, so there are no two disjoint ones. -/
theorem hasMatching_neg : ¬ TripleSystem.HasMatching twoTriples := by
  rintro ⟨M, hM, h1, h2⟩
  have h3 : 1 < M.card := hM.symm ▸ (by decide : 1 < twoTriples.q)
  obtain ⟨t, ht, u, hu, hne⟩ := Finset.one_lt_card.1 h3
  exact (h2 t ht u hu hne).2.1 ((h1 t ht).2.trans (h1 u hu).2.symm)

theorem tripleEncode_pos : TripleSystem.encode oneTriple = [true, false, true] := by
  simp [TripleSystem.encode, oneTriple, List.finRange_succ]
  exact @decide_eq_true _ (_) trivial

theorem tripleEncode_neg :
    TripleSystem.encode oneTriple ≠ TripleSystem.encode ⟨1, fun _ _ _ => False⟩ := by
  simp [TripleSystem.encode, oneTriple, List.finRange_succ]
  exact @decide_eq_true _ (_) trivial

/-- The cited theorem gives a reduction from every language in NP. -/
theorem threeDimensionalMatchingHard_pos (h : ThreeDimensionalMatchingHard) (L : List Bool → Prop)
    (hL : InNP (fun x => x) L) : ∃ f : List Bool → TripleSystem, ∀ x, L x ↔ (f x).HasMatching :=
  let ⟨f, _, hf⟩ := h L hL
  ⟨f, hf⟩

/-- The statement of the cited theorem fails for the problem with only yes-instances. -/
theorem threeDimensionalMatchingHard_neg : ¬ NPHard TripleSystem.encode fun _ => True :=
  npHard_neg _

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Sanity
end
