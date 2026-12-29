/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Membership
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularBuild
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCode
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCount

/-! # NP-completeness for regular bipartite complements

The second sentence of (6b). A set of triples over `Fin q` is sent to the graph whose bipartite
complement is the `k`-regular graph around the core of the triples, with `k = 2 q³ + 6 q + 1`, where
the number of the copies is so large that the size conditions of the class hold. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

namespace Regular

/-- The number of copies for every vertex of the core. -/
def copies (n₀ L q : ℕ) : ℕ := n₀ + 100000 * degK q + (Polynomial.X ^ L : Polynomial ℕ).eval (degK q)

/-- The adjacency of the graph `G`, the complement of the regular graph. -/
def adjG (w : List Bool) (q : ℕ) (a b : Code) : Bool := !relCode w q (degK q) a b

theorem vertList_ne_nil (q R k : ℕ) : vertList q R k ≠ [] :=
  List.ne_nil_of_mem (mem_vertList (R := R) (k := k) (Core.d, none))

/-- The graph of a set of triples. -/
def graphOf (n₀ L : ℕ) (S : TripleSystem) : BipGraph :=
  ofLists (vertList S.q (copies n₀ L S.q) (degK S.q)) (vertList S.q (copies n₀ L S.q) (degK S.q))
    (vertList_ne_nil _ _ _) (vertList_ne_nil _ _ _) (adjG S.encode S.q)

/-- The bit string of `graphOf`, computed from the bit string of the triples. -/
def graphCode (n₀ L : ℕ) (w : List Bool) : List Bool :=
  listsCode (vertList (min (lead w) w.length) (copies n₀ L (min (lead w) w.length))
      (degK (min (lead w) w.length)))
    (vertList (min (lead w) w.length) (copies n₀ L (min (lead w) w.length))
      (degK (min (lead w) w.length))) (adjG w (min (lead w) w.length))

theorem graphCode_encode (n₀ L : ℕ) (S : TripleSystem) :
    graphCode n₀ L S.encode = (graphOf n₀ L S).encode := by
  have h : min (lead S.encode) S.encode.length = S.q := by
    rw [S.lead_encode, S.length_encode]; omega
  rw [graphOf, encode_ofLists, graphCode, h]

theorem polyTime_degK {α : Type} [Enc α] {n : α → ℕ} (h1 : PolyTime fun a => Unary.mk (n a)) :
    PolyTime fun a => Unary.mk (degK (n a)) := by
  unfold degK
  exact PolyTime.mk_add (PolyTime.mk_add (PolyTime.mk_mul (PolyTime.const' (Unary.mk 2))
    (PolyTime.mk_mul (PolyTime.mk_mul h1 h1) h1))
    (PolyTime.mk_mul (PolyTime.const' (Unary.mk 6)) h1)) (PolyTime.const' (Unary.mk 1))

theorem polyTime_copies (n₀ L : ℕ) {α : Type} [Enc α] {n : α → ℕ}
    (h1 : PolyTime fun a => Unary.mk (n a)) : PolyTime fun a => Unary.mk (copies n₀ L (n a)) := by
  have h2 := polyTime_degK h1
  have h3 := PolyTime.mk_eval (Polynomial.X ^ L) h2
  have h4 : ∀ c : ℕ, PolyTime fun a => Unary.mk (c * degK (n a)) := fun c =>
    PolyTime.mk_mul (PolyTime.const' (Unary.mk c)) h2
  unfold copies
  exact PolyTime.mk_add (PolyTime.mk_add (PolyTime.const' (Unary.mk n₀)) (h4 _)) h3

theorem polyTime_adjG {α : Type} [Enc α] {w : α → List Bool} {n : α → ℕ} {a b : α → Code}
    (hw : PolyTime w) (hn : PolyTime fun a => Unary.mk (n a)) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => adjG (w x) (n x) (a x) (b x) :=
  PolyTime.not (polyTime_relCode hw hn (PolyTime.val (polyTime_degK hn)) ha hb)

theorem polyTime_graphCode (n₀ L : ℕ) : PolyTime (graphCode n₀ L) := by
  have h1 : PolyTime fun w : List Bool => Unary.mk (min (lead w) w.length) :=
    PolyTime.mk_min polyTime_lead (PolyTime.mk_length PolyTime.id')
  have h4 := polyTime_vertList h1 (polyTime_copies n₀ L h1) (polyTime_degK h1)
  have h5 : PolyTime fun p : (List Bool × Code) × Code =>
      Unary.mk (min (lead p.1.1) p.1.1.length) :=
    h1.comp' (f := fun p : (List Bool × Code) × Code => p.1.1)
      (by with_reducible_and_instances fun_prop)
  exact polyTime_listsCode h4 h4 (polyTime_adjG (by with_reducible_and_instances fun_prop) h5
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop))

section
variable (n₀ L : ℕ) (S : TripleSystem)

theorem exists_model : ∃ (eA : Vert (Core S.q) (copies n₀ L S.q) (degK S.q) ≃ Fin (graphOf n₀ L S).a)
    (eB : Vert (Core S.q) (copies n₀ L S.q) (degK S.q) ≃ Fin (graphOf n₀ L S).b),
    IsModel (graphOf n₀ L S) (Adj (memT S)) (fun c => {c' | Adj (memT S) c c'}.ncard) eA eB := by
  obtain ⟨e, he⟩ := exists_index (vertList S.q (copies n₀ L S.q) (degK S.q)) vertCode
    vertCode_injective mem_vertList (length_vertList _ _)
  refine ⟨e, e, fun u w => ?_⟩
  change adjG S.encode S.q (vertList S.q (copies n₀ L S.q) (degK S.q))[e u]
    (vertList S.q (copies n₀ L S.q) (degK S.q))[e w] = true ↔ _
  rw [he, he, ← relCode_encode, adjG]
  simp

theorem degK_le_copies : degK S.q ≤ copies n₀ L S.q := by unfold copies; omega

theorem compl_deg_graphOf (v : (graphOf n₀ L S).V) : (graphOf n₀ L S).compl.deg v = degK S.q := by
  obtain ⟨eA, eB, h⟩ := exists_model n₀ L S
  exact compl_deg h adj_symm (fun _ => rfl) (fun c => ncard_adj_le c) (degK_le_copies n₀ L S) v

theorem a_eq_b : (graphOf n₀ L S).a = (graphOf n₀ L S).b := rfl

theorem copies_le : copies n₀ L S.q ≤ (graphOf n₀ L S).a := by
  change _ ≤ (vertList S.q (copies n₀ L S.q) (degK S.q)).length
  have hk : 0 < degK S.q := Nat.succ_pos _
  rw [length_vertList, Fintype.card_prod, card_core]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  calc copies n₀ L S.q ≤ copies n₀ L S.q * (degK S.q * (degK S.q * degK S.q)) :=
        Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- The graph lies in the class of (6b). -/
theorem graphOf_mem {t : ℝ} (h0 : 0 < t) (hL : 1 ≤ L * t) :
    BipGraph.RegularComplement n₀ t (graphOf n₀ L S) := by
  have h1 := copies_le n₀ L S
  have h2 := compl_deg_graphOf n₀ L S
  have h3 : 100000 * degK S.q ≤ (graphOf n₀ L S).a := by unfold copies at h1; omega
  have h4 : degK S.q ^ L ≤ (graphOf n₀ L S).a := by
    unfold copies at h1
    rw [Polynomial.eval_pow, Polynomial.eval_X] at h1
    omega
  refine ⟨BipGraph.nearComplete_of_compl_deg _ (fun x => ?_) fun y => ?_, rfl,
    by unfold copies at h1; omega, degK S.q, h2, ?_⟩
  · exact (congrArg (100000 * ·) (h2 (Sum.inl x))).le.trans h3
  · exact (congrArg (100000 * ·) (h2 (Sum.inr y))).le.trans h3
  · have hk : (1 : ℝ) ≤ degK S.q := by exact_mod_cast Nat.succ_pos _
    have h5 : ((degK S.q : ℝ) ^ L) ≤ (graphOf n₀ L S).a := by exact_mod_cast h4
    calc (degK S.q : ℝ) = (degK S.q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (degK S.q : ℝ) ^ (L * t) := Real.rpow_le_rpow_of_exponent_le hk hL
      _ = ((degK S.q : ℝ) ^ L) ^ t := by
        rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h5 h0.le

variable {n₀}

/-- The reduction is correct. -/
theorem hasMatching_iff (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) :
    S.HasMatching ↔ (graphOf n₀ L S).chi = (graphOf n₀ L S).maxDeg + 1 := by
  have h1 := copies_le n₀ L S
  have h2 := compl_deg_graphOf n₀ L S
  have h3 : 100000 * degK S.q + n₀ ≤ (graphOf n₀ L S).a := by unfold copies at h1; omega
  obtain ⟨eA, eB, h⟩ := exists_model n₀ L S
  have hD := (BipGraph.maxDeg_of_regular (a_eq_b n₀ L S) h2).1
  have hcard : Fintype.card (Vert (Core S.q) (copies n₀ L S.q) (degK S.q)) =
      ((graphOf n₀ L S).a - degK S.q + 1) + (2 * (S.q * S.q * S.q) + 6 * S.q) := by
    rw [Fintype.card_congr eA, Fintype.card_fin]
    have : degK S.q = 2 * (S.q * S.q * S.q) + 6 * S.q + 1 := rfl
    omega
  rw [hD, BipGraph.chi_eq_iff_balanced hP hn (by unfold BipGraph.N; omega) (a_eq_b n₀ L S) h2
    (by omega), hasBalancedColouring_iff h]
  constructor
  · rintro ⟨M, m1, m2, m3⟩
    have : NeZero (degK S.q) := ⟨Nat.succ_ne_zero _⟩
    refine exists_balanced_of_matching m1 m2 m3 hcard fun c hc => ?_
    have key : 0 < S.q → 2 ≤ degK S.q := fun h => by unfold degK; omega
    cases c with
    | s t i => exact key t.1.pos
    | v i x => exact key x.pos
    | p t i b => exact key t.1.pos
    | d =>
      have : 0 < {c' | Adj (memT S) Core.d c'}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨Core.d, trivial⟩
      omega
  · rintro ⟨f, hf⟩
    exact hf.exists_matching hcard

end

end Regular

/-- The second sentence of (6b): for `0 < t < 1` it is NP-complete to decide whether a near-complete
graph with regular bipartite complement of degree at most `n ^ t` is Type 1. -/
theorem BipGraph.npComplete_regularComplement {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀)
    (hM : ThreeDimensionalMatchingHard) (t : ℝ) (h0 : 0 < t) (_h1 : t < 1) :
    NPComplete (BipGraph.encodeIn (BipGraph.RegularComplement n₀ t))
      (BipGraph.TypeOneIn (BipGraph.RegularComplement n₀ t)) := by
  obtain ⟨L, hL⟩ := exists_nat_ge (1 / t)
  have hL' : 1 ≤ L * t := by rwa [div_le_iff₀ h0] at hL
  exact ⟨BipGraph.inNP_typeOneIn _, NPHard.reduce hM
    (fun S => ⟨Regular.graphOf n₀ L S, Regular.graphOf_mem n₀ L S h0 hL'⟩)
    (Regular.graphCode n₀ L) (Regular.polyTime_graphCode n₀ L)
    (fun S => Regular.graphCode_encode n₀ L S) fun S => Regular.hasMatching_iff L S hP hn⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
