/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Assign

/-! # Large shortfall and full degree

Class systems for parts (4d) and (4c) on equal sides, the necessity in (4c), and the passage
between the matching number and matchings that are given as partial functions from `A` to `B`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace FullDegree

/-! ## Matchings as partial functions -/

section
variable {X Y K : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

/-- No element of `Y` is the image of two elements of `X`. -/
def Inj (φ : X → Option Y) : Prop := ∀ x x' y, φ x = some y → φ x' = some y → x = x'

/-- The number of elements to which `φ` assigns something. -/
def size (φ : X → Option Y) : ℕ := (Finset.univ.filter fun x => (φ x).isSome).card

omit [DecidableEq X] [DecidableEq Y] in
theorem size_eq_sum_load [Fintype Y] [DecidableEq Y] (φ : X → Option Y) :
    size φ = ∑ y, load φ y := by
  have h1 := card_none_add_sum_load φ
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    (fun x => (φ x).isSome)
  have h3 : (Finset.univ.filter fun x => ¬ (φ x).isSome) = Finset.univ.filter fun x => φ x = none :=
    Finset.filter_congr fun x _ => by simp
  rw [h3, Finset.card_univ] at h2
  unfold size
  omega

omit [DecidableEq X] in
theorem inj_of_load {φ : X → Option Y} (h : ∀ y, load φ y ≤ 1) : Inj φ := fun x x' y hx hx' =>
  Finset.card_le_one.1 (h y) x (by simpa using hx) x' (by simpa using hx')

/-- The elements of `Y` to which nothing is assigned. -/
def missed [Fintype Y] (φ : X → Option Y) : Finset Y :=
  Finset.univ.filter fun y => ∀ x, φ x ≠ some y

omit [DecidableEq X] in
theorem card_missed [Fintype Y] {φ : X → Option Y} (h : Inj φ) :
    (missed φ).card + size φ = Fintype.card Y := by
  have h1 : size φ =
      (Finset.univ.filter fun y => ¬ ∀ x, φ x ≠ some y).card := by
    refine Finset.card_bij (fun x hx => (φ x).get
      (Finset.mem_filter.1 hx).2) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hn => hn x ?_⟩
      simp
    · intro x hx x' hx' e
      refine h x x' ((φ x).get (Finset.mem_filter.1 hx).2)
        (Option.some_get _).symm ?_
      rw [e]
      exact (Option.some_get _).symm
    · intro y hy
      have hy := (Finset.mem_filter.1 hy).2
      push Not at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, by simp [hx], by simp [hx]⟩
  rw [h1, missed, Finset.card_filter_add_card_filter_not, Finset.card_univ]

omit [DecidableEq Y] in
/-- A partial function restricted to a smaller number of elements. -/
theorem exists_restrict (φ : X → Option Y) {m : ℕ}
    (hm : m ≤ size φ) :
    ∃ φ' : X → Option Y, (∀ x y, φ' x = some y → φ x = some y) ∧
      size φ' = m := by
  obtain ⟨W, hW, hc⟩ := Finset.exists_subset_card_eq hm
  refine ⟨fun x => if x ∈ W then φ x else none, fun x y h => ?_, ?_⟩
  · dsimp only at h
    split_ifs at h
    exact h
  · rw [← hc, size]
    congr 1
    ext x
    by_cases hx : x ∈ W
    · have := (Finset.mem_filter.1 (hW hx)).2
      simp only [hx, ite_true, Finset.mem_filter, Finset.mem_univ, true_and, this]
    · simp [hx]

/-- Classes with prescribed sizes `t c` on a set `U`. -/
theorem exists_classes [Fintype K] [DecidableEq K] (U : Finset X) (t : K → ℕ)
    (h : ∑ c, t c = U.card) :
    ∃ g : X → Option K, (∀ x, g x = none ↔ x ∉ U) ∧ ∀ c, load g c = t c := by
  have hc : Fintype.card U = Fintype.card (Σ c, Fin (t c)) := by simp [h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun x => if hx : x ∈ U then some (e ⟨x, hx⟩).1 else none, fun x => ?_, fun c => ?_⟩
  · by_cases hx : x ∈ U <;> simp [hx]
  · rw [load, ← Fintype.card_fin (t c), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun k _ => (e.symm ⟨c, k⟩ : X)) ?_ ?_ ?_
    · intro k _
      simp
    · intro k _ k' _ hk
      have := e.symm.injective (Subtype.ext hk)
      simpa using this
    · intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      by_cases hU : x ∈ U
      · rw [dite_eq_left hU, Option.some.injEq] at hx
        subst hx
        exact ⟨(e ⟨x, hU⟩).2, Finset.mem_univ _, by simp⟩
      · rw [dite_eq_right hU] at hx
        cases hx

omit [DecidableEq Y] in
/-- For classes on both sides there is a matching inside the classes with `min (s_c, t_c)` edges in
the class `c`. -/
theorem exists_matching_in_classes [Fintype Y] [Nonempty Y] [Fintype K] [DecidableEq K] (f : X → K)
    (g : Y → K) : ∃ φ : X → Option Y, Inj φ ∧ (∀ x y, φ x = some y → f x = g y) ∧
      size φ =
        ∑ c, min (Finset.univ.filter fun x => f x = c).card
          (Finset.univ.filter fun y => g y = c).card := by
  classical
  have h1 : ∀ c, ∃ (W : Finset X) (e : X → Y), (∀ x ∈ W, f x = c ∧ g (e x) = c) ∧
      (∀ x ∈ W, ∀ x' ∈ W, e x = e x' → x = x') ∧
      W.card = min (Finset.univ.filter fun x => f x = c).card
          (Finset.univ.filter fun y => g y = c).card := by
    intro c
    obtain ⟨W, hW, hc⟩ := Finset.exists_subset_card_eq
      (min_le_left (Finset.univ.filter fun x => f x = c).card
          (Finset.univ.filter fun y => g y = c).card)
    obtain ⟨i⟩ : Nonempty (W ↪ (Finset.univ.filter fun y => g y = c)) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_coe, Fintype.card_coe, hc]
      exact min_le_right _ _
    refine ⟨W, fun x => if hx : x ∈ W then i ⟨x, hx⟩ else Classical.arbitrary Y, ?_, ?_, hc⟩
    · intro x hx
      refine ⟨(Finset.mem_filter.1 (hW hx)).2, ?_⟩
      dsimp only
      rw [dite_eq_left hx]
      exact (Finset.mem_filter.1 (i ⟨x, hx⟩).2).2
    · intro x hx x' hx' h
      dsimp only at h
      rw [dite_eq_left hx, dite_eq_left hx'] at h
      exact congrArg Subtype.val (i.injective (Subtype.ext h))
  choose W e h2 h3 h4 using h1
  have key : ∀ x y, (if x ∈ W (f x) then some (e (f x) x) else none) = some y ↔
      x ∈ W (f x) ∧ e (f x) x = y := by
    intro x y
    by_cases h : x ∈ W (f x) <;> simp [h]
  refine ⟨fun x => if x ∈ W (f x) then some (e (f x) x) else none, ?_, ?_, ?_⟩
  · intro x x' y h h'
    rw [key] at h h'
    have k1 := (h2 _ x h.1).2
    have k2 := (h2 _ x' h'.1).2
    rw [h.2] at k1
    rw [h'.2] at k2
    have k3 : f x = f x' := k1.symm.trans k2
    refine h3 (f x) x h.1 x' (k3 ▸ h'.1) ?_
    rw [h.2, k3, h'.2]
  · intro x y h
    rw [key] at h
    rw [← h.2]
    exact (h2 _ x h.1).2.symm
  · rw [size, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← h4 c]
    congr 1
    ext x
    constructor
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨h, rfl⟩ := h
      by_contra hn
      rw [ite_eq_right hn] at h
      cases h
    · intro h
      have := (h2 c x h).1
      subst this
      simp [h]

end

/-- A class for every `x`: the class `i` if `ρ i x` holds, and otherwise the class `g x`. -/
theorem exists_class_map {X I P : Type*} (ρ : I → X → Prop) (g : X → Option P)
    (hu : ∀ x i i', ρ i x → ρ i' x → i = i') (hg : ∀ x, g x = none ↔ ∃ i, ρ i x) :
    ∃ f : X → I ⊕ P, (∀ x i, f x = .inl i ↔ ρ i x) ∧ ∀ x k, f x = .inr k ↔ g x = some k := by
  have : ∀ x, ∃ c : I ⊕ P, (∀ i, c = .inl i ↔ ρ i x) ∧ ∀ k, c = .inr k ↔ g x = some k := by
    intro x
    cases h : g x with
    | none =>
      obtain ⟨i, hi⟩ := (hg x).1 h
      exact ⟨.inl i, fun i' => ⟨fun e => Sum.inl_injective e ▸ hi, fun e => congrArg _ (hu x _ _ hi e)⟩,
        fun k => by simp⟩
    | some k =>
      refine ⟨.inr k, fun i => ⟨fun e => by simp at e, fun e => ?_⟩, fun k' => by simp⟩
      rw [(hg x).2 ⟨i, e⟩] at h
      cases h
  choose f h1 h2 using this
  exact ⟨f, h1, h2⟩

/-! ## Dealing -/

/-- Smaller values with a prescribed sum. -/
theorem exists_le_sum {K : Type*} [DecidableEq K] (s : Finset K) (u : K → ℕ) :
    ∀ n, n ≤ ∑ c ∈ s, u c → ∃ t : K → ℕ, (∀ c, t c ≤ u c) ∧ ∑ c ∈ s, t c = n := by
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    exact ⟨u, fun _ => le_rfl, by simp_all⟩
  | insert a s ha ih =>
    intro n hn
    rw [Finset.sum_insert ha] at hn
    obtain ⟨t, h1, h2⟩ := ih (n - min n (u a)) (by omega)
    refine ⟨update t a (min n (u a)), fun c => ?_, ?_⟩
    · by_cases hc : c = a
      · subst hc; simp
      · rw [update_of_ne hc]; exact h1 c
    · rw [Finset.sum_insert ha, update_self, Finset.sum_congr rfl fun c hc =>
        update_of_ne (ne_of_mem_of_not_mem hc ha) _ _, h2]
      omega

/-- The supply for pure classes: `m` labels, each held by at least as many vertices as the size of
its class, and `n` vertices to be put into these classes. -/
theorem exists_deal {k m n : ℕ} (r : Fin k → ℕ) (hr : ∀ i, r i ≤ m) (hn : n ≤ ∑ i, r i) :
    ∃ (R : Fin k → Finset (Fin m)) (t : Fin m → ℕ), (∀ i, (R i).card ≤ r i) ∧ ∑ c, t c = n ∧
      ∀ c, t c ≤ (Finset.univ.filter fun i => c ∈ R i).card := by
  have h1 : ∃ R : Fin k → Finset (Fin m), ∀ i, (R i).card = r i := by
    have : ∀ i, ∃ s : Finset (Fin m), s.card = r i := fun i => by
      obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
        (n := r i) (by simpa using hr i)
      exact ⟨s, hs⟩
    choose R hR using this
    exact ⟨R, hR⟩
  obtain ⟨R, hR⟩ := h1
  obtain ⟨t, h2, h3⟩ := exists_le_sum Finset.univ
    (fun c : Fin m => (Finset.univ.filter fun i => c ∈ R i).card) n (by
      rw [← sum_card_eq_sum_count, Finset.sum_congr rfl fun i _ => hR i]
      exact hn)
  exact ⟨R, t, fun i => (hR i).le, h3, h2⟩

end FullDegree

namespace BipGraph
variable {G : BipGraph}
open FullDegree

/-! ## The matching number -/

theorem finite_matchings (H : BipGraph) : BddAbove {m : ℕ | ∃ M : Finset (Sym2 H.V),
    (M : Set (Sym2 H.V)) ⊆ H.graph.edgeSet ∧
    (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : H.V, ¬ (v ∈ e ∧ v ∈ e')) ∧ M.card = m} := by
  classical
  refine ⟨Fintype.card (Sym2 H.V), ?_⟩
  rintro m ⟨M, -, -, rfl⟩
  exact Finset.card_le_univ M

/-- A matching that is given as a partial injective function has at most `ν` edges. -/
theorem card_le_matchingNumber (H : BipGraph) (φ : Fin H.a → Option (Fin H.b)) (hφ : Inj φ)
    (hadj : ∀ x y, φ x = some y → H.adj x y) :
    size φ ≤ matchingNumber H.graph := by
  classical
  let M : Finset (Sym2 H.V) := (Finset.univ : Finset (Fin H.a × Fin H.b)).filter
    (fun p => φ p.1 = some p.2) |>.image fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hM : ∀ e, e ∈ M ↔ ∃ x y, φ x = some y ∧ s(Sum.inl x, Sum.inr y) = e := by
    intro e
    simp [M]
  refine le_csSup H.finite_matchings ⟨M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, y, h, rfl⟩ := (hM e).1 he
    exact H.graph_adj_lr.2 (hadj x y h)
  · intro e he e' he' hne v ⟨hv, hv'⟩
    obtain ⟨x, y, h, rfl⟩ := (hM e).1 he
    obtain ⟨x', y', h', rfl⟩ := (hM e').1 he'
    rw [Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with hv' | hv' <;> cases hv'
    · rw [h] at h'
      cases h'
      exact hne rfl
    · exact hne (by rw [hφ x x' y h h'])
  · symm
    refine Finset.card_bij (fun x hx => s(Sum.inl x, Sum.inr ((φ x).get
      (Finset.mem_filter.1 hx).2))) ?_ ?_ ?_
    · intro x hx
      exact (hM _).2 ⟨x, _, (Option.some_get _).symm, rfl⟩
    · intro x hx x' hx' e
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at e
      exact e.1
    · intro e he
      obtain ⟨x, y, h, rfl⟩ := (hM e).1 he
      exact ⟨x, by simp [h], by simp [h]⟩

/-- A largest matching as a partial injective function from `A` to `B`. -/
theorem exists_matchingNumber (H : BipGraph) : ∃ φ : Fin H.a → Option (Fin H.b), Inj φ ∧
    (∀ x y, φ x = some y → H.adj x y) ∧
      size φ = matchingNumber H.graph := by
  classical
  obtain ⟨M, h1, h2, h3⟩ := Nat.sSup_mem (by exact ⟨0, ∅, by simp, by simp, rfl⟩) H.finite_matchings
  have key : ∀ x y y', s(Sum.inl x, Sum.inr y) ∈ M → s(Sum.inl x, Sum.inr y') ∈ M → y = y' := by
    intro x y y' h h'
    by_contra hne
    exact h2 _ h _ h' (by simpa using hne) (Sum.inl x) ⟨by simp, by simp⟩
  let φ : Fin H.a → Option (Fin H.b) := fun x =>
    if h : ∃ y, s(Sum.inl x, Sum.inr y) ∈ M then some h.choose else none
  have hφ : ∀ x y, φ x = some y ↔ s(Sum.inl x, Sum.inr y) ∈ M := by
    intro x y
    by_cases h : ∃ y, s(Sum.inl x, Sum.inr y) ∈ M
    · have e : φ x = some h.choose := dite_eq_left h
      rw [e, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun h' => key x _ _ h.choose_spec h'⟩
    · have e : φ x = none := dite_eq_right h
      rw [e]
      exact ⟨fun e => (nomatch e), fun h' => absurd ⟨y, h'⟩ h⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x x' y h h'
    rw [hφ] at h h'
    by_contra hne
    exact h2 _ h _ h' (by simpa using hne) (Sum.inr y) ⟨by simp, by simp⟩
  · intro x y h
    exact H.graph_adj_lr.1 (h1 ((hφ x y).1 h))
  · refine Eq.trans ?_ h3
    refine Finset.card_bij (fun x hx => s(Sum.inl x, Sum.inr ((φ x).get
      (Finset.mem_filter.1 hx).2))) ?_ ?_ ?_
    · intro x hx
      exact (hφ _ _).1 (Option.some_get _).symm
    · intro x hx x' hx' e
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at e
      exact e.1
    · intro e he
      obtain ⟨x, y, -, h⟩ := H.exists_ends ⟨e, h1 he⟩
      have h : e = s(Sum.inl x, Sum.inr y) := h
      subst h
      have := (hφ x y).2 he
      exact ⟨x, by simp [this], by simp [this]⟩

/-! ## Matching edges and pure classes -/

/-- A class system from a matching `φ` with `u` unmatched vertices on each side, where `u` is at most
the shortfall: the unmatched vertices of either side are put into pure classes, `mB` of them on `A`
and `mA` of them on `B`. -/
theorem hasClassSystem_of_matching (hab : G.a = G.b) (φ : Fin G.a → Option (Fin G.b)) (hφ : Inj φ)
    (hadj : ∀ x y, φ x = some y → ¬ G.adj x y) {mA mB : ℕ}
    (hA : ∀ x, G.deficiency (Sum.inl x) ≤ mA) (hB : ∀ y, G.deficiency (Sum.inr y) ≤ mB)
    (hu : G.a ≤ size φ + G.shortfall)
    (hK : size φ + mA + mB ≤ G.maxDeg + 1) :
    G.HasClassSystem := by
  obtain ⟨hd1, hd2⟩ := G.shortfall_eq hab
  have c1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.a)))
    (fun x => (φ x).isSome)
  have c2 := card_missed hφ
  rw [Finset.card_univ, Fintype.card_fin] at c1
  rw [Fintype.card_fin] at c2
  let UA : Finset (Fin G.a) := Finset.univ.filter fun x => ¬ (φ x).isSome
  let UB : Finset (Fin G.b) := missed φ
  have eA : UA.card + size φ = G.a := (add_comm _ _).trans c1
  have eB : UB.card + size φ = G.b := c2
  obtain ⟨RB, tB, k1, k2, k3⟩ := exists_deal (n := UA.card) (fun y => G.deficiency (Sum.inr y)) hB
    (by rw [← hd2]; omega)
  obtain ⟨RA, tA, l1, l2, l3⟩ := exists_deal (n := UB.card) (fun x => G.deficiency (Sum.inl x)) hA
    (by rw [← hd1]; omega)
  obtain ⟨gA, k4, k5⟩ := exists_classes UA tB k2
  obtain ⟨gB, l4, l5⟩ := exists_classes UB tA l2
  obtain ⟨fA, p1, p2'⟩ := exists_class_map (I := {x : Fin G.a // (φ x).isSome})
    (fun i x => i.1 = x) (fun x => (gA x).map (Sum.inl : _ → Fin mB ⊕ Fin mA))
    (fun x i i' h h' => Subtype.ext (h.trans h'.symm)) fun x => by
      rw [Option.map_eq_none_iff, k4]
      simp only [UA, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
  obtain ⟨fB, q1, q2'⟩ := exists_class_map (I := {x : Fin G.a // (φ x).isSome})
    (fun i y => φ i.1 = some y) (fun y => (gB y).map (Sum.inr : _ → Fin mB ⊕ Fin mA))
    (fun y i i' h h' => Subtype.ext (hφ _ _ _ h h')) fun y => by
      rw [Option.map_eq_none_iff, l4]
      simp only [UB, missed, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
      exact ⟨fun ⟨x, hx⟩ => ⟨⟨x, by simp [hx]⟩, hx⟩, fun ⟨i, hi⟩ => ⟨i.1, hi⟩⟩
  have p2 : ∀ x k, fA x = .inr (.inl k) ↔ gA x = some k := fun x k => by simp [p2']
  have p3 : ∀ x k, fA x ≠ .inr (.inr k) := fun x k => by simp [p2']
  have q2 : ∀ y k, fB y = .inr (.inr k) ↔ gB y = some k := fun y k => by simp [q2']
  have q3 : ∀ y k, fB y ≠ .inr (.inl k) := fun y k => by simp [q2']
  refine hasClassSystem_of_supplies ?_ (Sum.elim fA fB)
    (Sum.elim (fun x => (RA x).image fun k => .inr (.inr k))
      fun y => (RB y).image fun k => .inr (.inl k)) ?_ ?_ ?_ ?_ ?_
  · have : Fintype.card {x : Fin G.a // (φ x).isSome} = size φ := Fintype.card_subtype _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, this]
    omega
  · intro x y ha h
    rw [Sum.elim_inl, Sum.elim_inr] at h
    match hc : fA x with
    | .inl i =>
      have h1 := (p1 x i).1 hc
      have h2 := (q1 y i).1 (h ▸ hc)
      exact hadj _ _ h2 (h1 ▸ ha)
    | .inr (.inl k) => exact q3 y k (h ▸ hc)
    | .inr (.inr k) => exact p3 x k hc
  · rintro (x | y) h
    · rw [Sum.elim_inl, Sum.elim_inl, Finset.mem_image] at h
      obtain ⟨k, -, h⟩ := h
      exact p3 x k h.symm
    · rw [Sum.elim_inr, Sum.elim_inr, Finset.mem_image] at h
      obtain ⟨k, -, h⟩ := h
      exact q3 y k h.symm
  · rintro (x | y)
    · exact Finset.card_image_le.trans (l1 x)
    · exact Finset.card_image_le.trans (k1 y)
  · intro c
    match c with
    | .inl i =>
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 i.2
      refine le_trans (Finset.card_le_one.2 fun x hx x' hx' => ?_)
        (Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (q1 y i).2 hy⟩⟩)
      have h1 := (p1 x i).1 (Finset.mem_filter.1 hx).2
      have h2 := (p1 x' i).1 (Finset.mem_filter.1 hx').2
      exact h1.symm.trans h2
    | .inr (.inl k) =>
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans (le_of_eq ?_) ((k3 k).trans (Finset.card_le_card fun y hy => ?_))
      · rw [← k5 k]
        exact congrArg Finset.card (Finset.filter_congr fun x _ => p2 x k)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).2⟩
    | .inr (.inr k) =>
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => p3 x k)
  · intro c
    match c with
    | .inl i =>
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans (Finset.card_le_one.2 fun y hy y' hy' => ?_)
        (Finset.card_pos.2 ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (p1 i.1 i).2 rfl⟩⟩)
      have h1 := (q1 y i).1 (Finset.mem_filter.1 hy).2
      have h2 := (q1 y' i).1 (Finset.mem_filter.1 hy').2
      exact Option.some.inj (h1.symm.trans h2)
    | .inr (.inr k) =>
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans (le_of_eq ?_) ((l3 k).trans (Finset.card_le_card fun y hy => ?_))
      · rw [← l5 k]
        exact congrArg Finset.card (Finset.filter_congr fun x _ => q2 x k)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).2⟩
    | .inr (.inl k) =>
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => q3 x k)

theorem maxDeg_le_a (hab : G.a = G.b) : G.maxDeg ≤ G.a := by
  obtain ⟨v, hv⟩ := G.exists_deg_eq_maxDeg
  rcases v with x | y
  · have := G.compl_deg_inl x; omega
  · have := G.compl_deg_inr y; omega

theorem deficiency_le_div (hG : G.NearComplete) (hab : G.a = G.b) (v : G.V) :
    G.deficiency v ≤ G.a / 100000 := by
  have hD := maxDeg_le_a hab
  rcases v with x | y
  · have h1 := hG.inl x
    have h2 := G.compl_deg_add_maxDeg_inl x
    omega
  · have h1 := hG.inr y
    have h2 := G.compl_deg_add_maxDeg_inr y
    omega

theorem maxDeg_add_ge (hG : G.NearComplete) (hab : G.a = G.b) :
    G.a ≤ G.maxDeg + G.a / 100000 := by
  have h1 := hG.inl ⟨0, G.a_pos⟩
  have h2 := G.compl_deg_add_maxDeg_inl ⟨0, G.a_pos⟩
  omega

/-- Part (4d): the shortfall is at least `n`. -/
theorem hasClassSystem_of_le_shortfall (hab : G.a = G.b) (hG : G.NearComplete)
    (h : G.a ≤ G.shortfall) : G.HasClassSystem := by
  have := maxDeg_add_ge hG hab
  refine hasClassSystem_of_matching hab (fun _ => none) (fun _ _ _ h => (nomatch h))
    (fun _ _ h => (nomatch h)) (fun x => deficiency_le_div hG hab _)
    (fun y => deficiency_le_div hG hab _) (h.trans (Nat.le_add_left _ _)) ?_
  simp only [size, Option.isSome_none, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
  omega

theorem compl_edgeCount_eq (hab : G.a = G.b) (hD : G.maxDeg = G.a) :
    G.compl.edgeCount = G.shortfall := by
  rw [(G.shortfall_eq hab).1]
  refine G.compl.edgeCount_eq_sum_A.trans (Finset.sum_congr rfl fun x _ => ?_)
  have h1 : G.compl.deg (Sum.inl x) + G.maxDeg = _ := G.compl_deg_add_maxDeg_inl x
  change G.compl.deg (Sum.inl x) = _
  omega

/-- Part (4c), sufficiency: `D = n` and `ν(J) ≥ n - e(J)`. -/
theorem hasClassSystem_of_full_degree (hab : G.a = G.b) (hG : G.NearComplete)
    (hD : G.maxDeg = G.a) (h : G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph) :
    G.HasClassSystem := by
  classical
  by_cases hd : G.a ≤ G.shortfall
  · exact hasClassSystem_of_le_shortfall hab hG hd
  rw [compl_edgeCount_eq hab hD] at h
  obtain ⟨φ, h1, h2, h3⟩ := G.compl.exists_matchingNumber
  obtain ⟨φ', h4, h5⟩ := exists_restrict φ (m := G.a - G.shortfall)
    ((by omega : _ ≤ matchingNumber G.compl.graph).trans h3.ge)
  obtain ⟨hd1, hd2⟩ := G.shortfall_eq hab
  have : Nonempty (Fin G.a) := ⟨⟨0, G.a_pos⟩⟩
  have : Nonempty (Fin G.b) := ⟨⟨0, G.b_pos⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun x => G.deficiency (Sum.inl x)
  obtain ⟨b, hb⟩ := Finite.exists_max fun y => G.deficiency (Sum.inr y)
  have hsum : G.deficiency (Sum.inl a) + G.deficiency (Sum.inr b) ≤ G.shortfall + 1 := by
    have e1 : G.deficiency (Sum.inl a) = (Finset.univ.filter fun y => ¬ G.adj a y).card := by
      have := G.compl_deg_add_maxDeg_inl a
      rw [← compl_deg_inl']
      omega
    have e2 : ((Finset.univ.filter fun y => ¬ G.adj a y).erase b).card ≤
        ∑ y ∈ Finset.univ.erase b, G.deficiency (Sum.inr y) := by
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset
        (Finset.erase_subset_erase _ (Finset.filter_subset _ _)))
      have hy := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hy)).2
      have h6 := G.compl_deg_add_maxDeg_inr y
      have h7 : 0 < G.compl.deg (Sum.inr y) := by
        rw [compl_deg_inr']
        exact Finset.card_pos.2 ⟨a, by simpa using hy⟩
      omega
    have e3 := Finset.add_sum_erase Finset.univ (fun y => G.deficiency (Sum.inr y))
      (Finset.mem_univ b)
    have e4 := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun y => ¬ G.adj a y)
      (a := b)
    omega
  exact hasClassSystem_of_matching hab φ' (fun x x' y k k' => h1 x x' y (h4 _ _ k) (h4 _ _ k'))
    (fun x y k => h2 x y (h4 _ _ k)) ha hb (h5 ▸ by omega) (h5 ▸ by omega)

/-- Part (4c), necessity: `n ≤ e(J) + ν(J)`. -/
theorem le_of_hasClassSystem (hab : G.a = G.b) (hD : G.maxDeg = G.a) (h : G.HasClassSystem) :
    G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph := by
  rw [compl_edgeCount_eq hab hD]
  obtain ⟨f, S, h1, h2, h3, h4, h5⟩ := h.normal
  have : Nonempty (Fin G.b) := ⟨⟨0, G.b_pos⟩⟩
  obtain ⟨φ, k1, k2, k3⟩ := exists_matching_in_classes (fun x => f (Sum.inl x))
    fun y => f (Sum.inr y)
  have h6 := G.compl.card_le_matchingNumber φ k1 fun x y h ha => h1 x y ha (k2 x y h)
  have h7 : ∑ c, G.ownA f c = ∑ c, min (G.ownA f c) (G.ownB f c) + ∑ c, G.holdB S c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h5]
    omega
  rw [sum_ownA, sum_holdB] at h7
  have h8 : ∑ y, (S (Sum.inr y)).card ≤ G.shortfall := by
    rw [(G.shortfall_eq hab).2]
    exact Finset.sum_le_sum fun y _ => h3 _
  have h9 : ∑ c, min (G.ownA f c) (G.ownB f c) ≤ matchingNumber G.compl.graph := k3.symm.le.trans h6
  omega

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
