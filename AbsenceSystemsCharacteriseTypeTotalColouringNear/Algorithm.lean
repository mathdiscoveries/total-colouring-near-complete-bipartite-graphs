/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.AlgorithmFull
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.AlgorithmSearch

/-! # Polynomial algorithms for fixed `h ≠ 1`

For `h = 0` the criterion (4c) is a question about perfect matchings. For `h ≥ 2` a shortfall of at
least `h - 1` decides by (4a), and for a smaller shortfall the search for a certificate decides. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Algorithm
open BipGraph

/-- The shortfall, computed from the bit string. -/
def shortBit (w : List Bool) : ℕ := sideA w * maxDegBit w - ((idxA w).map (degBitA w)).sum

theorem shortBit_encode (G : BipGraph) : shortBit G.encode = G.shortfall := by
  rw [shortBit, sideA_encode, maxDegBit_encode, idxA_encode, shortfall, edgeCount_eq_sum_A]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun x _ => G.degBitA_encode x

/-- All lists of at most `C` pairs of a vertex of `A` and a colour below `C`. -/
def candidates (C : ℕ) (w : List Bool) : List Pairs :=
  shortLists C ((idxA w).flatMap fun v => (List.range C).map fun c => (v, c))

/-- The search for a certificate with at most `C` pairs in each list. -/
def search (C : ℕ) (w : List Bool) : Bool :=
  (candidates C w).any fun oA => (candidates C w).any fun oB =>
    (candidates C w).any fun uA => (candidates C w).any fun uB =>
      checkOwn C w oA oB uA uB && (checkUnits C w oA oB uA uB && checkRest C w oA oB)

/-- The decision for `h ≥ 2`. -/
def decideGap (h : ℕ) (w : List Bool) : Bool :=
  decide (h ≤ shortBit w + 1) || search (20 * h) w

/-! ## Correctness -/

theorem listOf_mem_candidates (G : BipGraph) {n C : ℕ} (hn : n = G.a) (R : Finset (Fin n × Fin C))
    (h : R.card ≤ C) : listOf R ∈ candidates C G.encode := by
  subst hn
  rw [candidates, idxA_encode]
  exact listOf_mem_shortLists R h

theorem search_iff (G : BipGraph) (hab : G.a = G.b) {h : ℕ} (hD : G.maxDeg + h = G.a)
    (hd : G.shortfall ≤ h) : search (20 * h) G.encode = true ↔ G.HasClassSystem := by
  classical
  constructor
  · intro hs
    simp only [search, List.any_eq_true] at hs
    obtain ⟨oA, -, oB, -, uA, -, uB, -, hc⟩ := hs
    obtain ⟨α, hα, hα0⟩ := exists_colours (20 * h) G.a oA
    obtain ⟨β, hβ, hβ0⟩ := exists_colours (20 * h) G.b oB
    exact ((check_iff G hab hα hα0 hβ hβ0
      (SA := fun x => Finset.univ.filter fun c => (x.val, c.val) ∈ uA)
      (SB := fun x => Finset.univ.filter fun c => (x.val, c.val) ∈ uB)
      (fun x c => by simp) fun x c => by simp).1 hc).hasClassSystem
  · intro hcs
    obtain ⟨α, β, SA, SB, hc, c1, c2, c3, c4⟩ := exists_certificate hab hD hd hcs
    have own : ∀ {n : ℕ} (γ : Fin n → Option (Fin (20 * h))),
        (Finset.univ.filter fun x => γ x ≠ none).card ≤ 20 * h →
        (Finset.univ.filter fun p : Fin n × Fin (20 * h) => γ p.1 = some p.2).card ≤ 20 * h := by
      intro n γ hγ
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hγ
      · intro p hp
        have hp := (Finset.mem_filter.1 hp).2
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hp]; simp⟩)
      · intro p hp p' hp' e
        have hp := (Finset.mem_filter.1 hp).2
        have hp' := (Finset.mem_filter.1 hp').2
        rw [e, hp'] at hp
        exact Prod.ext e (Option.some.inj hp).symm
    have unit : ∀ {n : ℕ} (S : Fin n → Finset (Fin (20 * h))), ∑ x, (S x).card ≤ 20 * h →
        (Finset.univ.filter fun p : Fin n × Fin (20 * h) => p.2 ∈ S p.1).card ≤ 20 * h := by
      intro n S hS
      refine le_trans ?_ hS
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hp
        exact Finset.mem_coe.2 (hp.2 ▸ hp.1)
      · intro p hp p' hp' e
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hp hp'
        exact Prod.ext (hp.2.trans hp'.2.symm) e
    obtain ⟨a1, a2⟩ := col_listOf α (R := Finset.univ.filter fun p => α p.1 = some p.2)
      fun x c => by simp
    obtain ⟨b1, b2⟩ := col_listOf β (R := Finset.univ.filter fun p => β p.1 = some p.2)
      fun x c => by simp
    simp only [search, List.any_eq_true]
    refine ⟨_, listOf_mem_candidates G rfl _ (own α c1), _, listOf_mem_candidates G hab.symm _
      (own β c2), _, listOf_mem_candidates G rfl _ (unit SA c3), _,
      listOf_mem_candidates G hab.symm _ (unit SB c4), ?_⟩
    refine (check_iff G hab a1 a2 b1 b2 (SA := SA) (SB := SB) (fun x c => ?_) fun x c => ?_).2 hc <;>
    · rw [mem_listOf]; simp

/-! ## Running time -/

@[fun_prop] theorem polyTime_shortBit : PolyTime shortBit := by
  unfold shortBit; with_reducible_and_instances fun_prop

theorem polyTime_candidates (C : ℕ) : PolyTime (candidates C) :=
  polyTime_shortLists C (by with_reducible_and_instances fun_prop)

/-- The input of the check: the bit string and the four lists. -/
abbrev Input := (((List Bool × Pairs) × Pairs) × Pairs) × Pairs

@[fun_prop] theorem polyTime_col {α : Type*} [Enc α] (C : ℕ) {l : α → Pairs} {v : α → ℕ}
    (hl : PolyTime l) (hv : PolyTime v) : PolyTime fun a => col C (l a) (v a) := by
  unfold col; with_reducible_and_instances fun_prop

theorem polyTime_checkOwn (C : ℕ) : PolyTime fun p : Input =>
    checkOwn C p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  have hA : PolyTime fun p : Input => idxA p.1.1.1.1 := by with_reducible_and_instances fun_prop
  have hB : PolyTime fun p : Input => idxB p.1.1.1.1 := by with_reducible_and_instances fun_prop
  unfold checkOwn
  refine PolyTime.and ?_ (PolyTime.and ?_ ?_)
  · refine PolyTime.all hA (PolyTime.all (hB.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (PolyTime.const' _) ?_))
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hA (PolyTime.all (PolyTime.const' _) ?_)
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hB (PolyTime.all (PolyTime.const' _) ?_)
    with_reducible_and_instances fun_prop

theorem polyTime_checkUnits (C : ℕ) : PolyTime fun p : Input =>
    checkUnits C p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  have hA : PolyTime fun p : Input => idxA p.1.1.1.1 := by with_reducible_and_instances fun_prop
  have hB : PolyTime fun p : Input => idxB p.1.1.1.1 := by with_reducible_and_instances fun_prop
  unfold checkUnits
  refine PolyTime.and (PolyTime.and ?_ ?_) ?_
  · refine PolyTime.all hA ?_
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hB ?_
    with_reducible_and_instances fun_prop
  · refine PolyTime.all (PolyTime.const' _) ?_
    with_reducible_and_instances fun_prop

theorem polyTime_checkRest (C : ℕ) : PolyTime fun p : Input =>
    checkRest C p.1.1.1.1 p.1.1.1.2 p.1.1.2 := by
  have hA : PolyTime fun p : Input => idxA p.1.1.1.1 := by with_reducible_and_instances fun_prop
  have hB : PolyTime fun p : Input => idxB p.1.1.1.1 := by with_reducible_and_instances fun_prop
  unfold checkRest
  refine PolyTime.and ?_ ?_
  · refine PolyTime.decide_le (PolyTime.add (PolyTime.length (PolyTime.filter (PolyTime.const' _)
      (PolyTime.or (PolyTime.any (hA.comp' (by with_reducible_and_instances fun_prop)) ?_)
        (PolyTime.any (hB.comp' (by with_reducible_and_instances fun_prop)) ?_)))) ?_) ?_ <;>
    with_reducible_and_instances fun_prop
  · refine polyTime_hasPerfect (u := fun p : Input => Unary.mk (idxA p.1.1.1.1).length)
      (r := fun p => pairing C p.1.1.1.1 p.1.1.1.2 p.1.1.2) (PolyTime.mk_length hA) ?_
    unfold pairing
    with_reducible_and_instances fun_prop

theorem polyTime_search (C : ℕ) : PolyTime (search C) := by
  have hc := polyTime_candidates C
  unfold search
  refine PolyTime.any hc (PolyTime.any (hc.comp' (by with_reducible_and_instances fun_prop))
    (PolyTime.any (hc.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.any (hc.comp' (by with_reducible_and_instances fun_prop)) ?_)))
  exact PolyTime.and (polyTime_checkOwn C) (PolyTime.and (polyTime_checkUnits C)
    (polyTime_checkRest C))

theorem polyTime_decideGap (h : ℕ) : PolyTime (decideGap h) := by
  unfold decideGap
  exact PolyTime.or (by with_reducible_and_instances fun_prop) (polyTime_search _)

end Algorithm

namespace BipGraph
open Algorithm

/-- Part (6a): for fixed `h ≠ 1` a polynomial-time machine decides whether a graph of
`FixedGap n₀ h` is Type 1. The hypotheses are `10¹² ≤ n₀`, that a class system suffices for Type 1
(`hC`), and the parts (4a) and (4c). -/
theorem inP_typeOneIn {n₀ : ℕ} (_hn : 10 ^ 12 ≤ n₀)
    (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.HasClassSystem →
      G.chi = G.maxDeg + 1)
    (h4a : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.maxDeg + 2 ≤ G.a →
      G.a - G.maxDeg - 1 ≤ G.shortfall → G.chi = G.maxDeg + 1)
    (h4c : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.maxDeg = G.a →
      (G.chi = G.a + 1 ↔ G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph))
    (h : ℕ) (hh : h ≠ 1) : InP (encodeIn (FixedGap n₀ h)) (TypeOneIn (FixedGap n₀ h)) := by
  have hNa : ∀ G : BipGraph, n₀ ≤ G.a → n₀ ≤ G.N := fun G h => h.trans (le_max_left _ _)
  have build : ∀ V : List Bool → Bool, PolyTime V →
      (∀ G : BipGraph, FixedGap n₀ h G → (G.chi = G.maxDeg + 1 ↔ V G.encode = true)) →
      InP (encodeIn (FixedGap n₀ h)) (TypeOneIn (FixedGap n₀ h)) := by
    intro V hV hG
    refine ⟨fun G => V G.1.encode, ?_, fun G => hG G.1 G.2⟩
    exact PolyTime.computable (fun w => [V w])
      ((hV.cons (PolyTime.const' [])).comp' PolyTime.val') fun a => rfl
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · refine build decideFull polyTime_decideFull fun G ⟨h1, h2, h3, h4⟩ => ?_
    rw [decideFull_iff G h2, ← h4c G (hNa G h3) h1 h2 h4]
    rw [Nat.add_zero] at h4
    rw [h4]
  · refine build (decideGap h) (polyTime_decideGap h) fun G ⟨h1, h2, h3, h4⟩ => ?_
    rw [decideGap, shortBit_encode, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hd : h ≤ G.shortfall + 1
    · exact ⟨fun _ => Or.inl hd, fun _ => h4a G (hNa G h3) h1 h2 (by omega) (by omega)⟩
    · rw [search_iff G h2 h4 (by omega)]
      exact ⟨fun hc => Or.inr ((G.hasAbsenceSystem_of_chi hc).hasClassSystem h2),
        fun hc => hC G (hNa G h3) h1 h2 (hc.resolve_left hd)⟩

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
