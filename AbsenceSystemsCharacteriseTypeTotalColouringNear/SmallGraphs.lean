/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Basic
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.System

/-! # Small test graphs

The complete bipartite graph, the graph without edges, and complete bipartite graphs with a few
edges removed, together with their degrees and absence systems, a total colouring of one family, and
two families of tripartite graphs. `Sanity.lean` tests the definitions and the hypotheses of the
theorems on these graphs. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.SmallGraphs
open AbsenceSystemsCharacteriseTypeTotalColouringNear Function

/-- The complete bipartite graph with sides of sizes `a` and `b`. -/
abbrev full (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : BipGraph := ⟨a, b, ha, hb, fun _ _ => True⟩

/-- The graph without edges with sides of sizes `a` and `b`. -/
abbrev void (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : BipGraph := ⟨a, b, ha, hb, fun _ _ => False⟩

/-- One edge `K₂`. -/
abbrev edge1 : BipGraph := full 1 1 one_pos one_pos

/-- Two isolated vertices, one on each side. -/
abbrev void1 : BipGraph := void 1 1 one_pos one_pos

/-- The star with one vertex in `A` and two in `B`. -/
abbrev star2 : BipGraph := full 1 2 one_pos two_pos

/-- `K_{n,n}` minus a perfect matching. -/
abbrev offDiag (n : ℕ) (hn : 0 < n) : BipGraph := ⟨n, n, hn, hn, fun x y => x ≠ y⟩

/-- `K_{n,n+1}` minus a matching that covers `A`. -/
abbrev offDiagSucc (n : ℕ) (hn : 0 < n) : BipGraph :=
  ⟨n, n + 1, hn, n.succ_pos, fun x y => x.val ≠ y.val⟩

/-- `K_{n,n}` minus the edges that join `x` to `x` and to `x + 1` modulo `n`. For `n ≥ 2` they form a
Hamilton cycle. -/
abbrev offCycle (n : ℕ) (hn : 0 < n) : BipGraph :=
  ⟨n, n, hn, hn, fun x y => ¬ (y.val = x.val ∨ y.val = x.val + 1 ∨ (x.val + 1 = n ∧ y.val = 0))⟩

/-- `K_{2m,2m}` minus `m` disjoint 4-cycles, the pairs `{2i, 2i + 1}` against each other. -/
abbrev offSquares (m : ℕ) (hm : 0 < m) : BipGraph :=
  ⟨2 * m, 2 * m, by omega, by omega, fun x y => x.val / 2 ≠ y.val / 2⟩

/-- `offSquares` with one more missing edge, from `0` in `A` to `2` in `B`, if `m ≥ 2`. For `m = 1` it
is the same graph as `offSquares`. -/
abbrev offSquaresPlus (m : ℕ) (hm : 0 < m) : BipGraph :=
  ⟨2 * m, 2 * m, by omega, by omega,
    fun x y => ¬ (x.val / 2 = y.val / 2 ∨ (x.val = 0 ∧ y.val = 2))⟩

/-- `offSquares` with the first 4-cycle added back. -/
abbrev offSquaresMinus (m : ℕ) (hm : 0 < m) : BipGraph :=
  ⟨2 * m, 2 * m, by omega, by omega, fun x y => ¬ (x.val / 2 = y.val / 2 ∧ 2 ≤ x.val)⟩

theorem deg_full_inl {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (x : Fin a) :
    (full a b ha hb).deg (Sum.inl x) = b := by
  rw [BipGraph.deg_inl]
  change {y : Fin b | True}.ncard = b
  simp

theorem deg_full_inr {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (y : Fin b) :
    (full a b ha hb).deg (Sum.inr y) = a := by
  rw [BipGraph.deg_inr]
  change {x : Fin a | True}.ncard = a
  simp

theorem deg_void {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (v : (void a b ha hb).V) :
    (void a b ha hb).deg v = 0 := by
  rcases v with x | y
  · rw [BipGraph.deg_inl]
    change {y : Fin b | False}.ncard = 0
    simp
  · rw [BipGraph.deg_inr]
    change {x : Fin a | False}.ncard = 0
    simp

theorem maxDeg_full {a b : ℕ} {ha : 0 < a} {hb : 0 < b} : (full a b ha hb).maxDeg = max a b := by
  have h : ∀ v, (full a b ha hb).deg v ≤ max a b := by
    rintro (x | y)
    · rw [deg_full_inl]; exact le_max_right _ _
    · rw [deg_full_inr]; exact le_max_left _ _
  rcases le_total a b with hab | hab
  · exact BipGraph.maxDeg_eq _ h (Sum.inl ⟨0, ha⟩) (by rw [deg_full_inl, max_eq_right hab])
  · exact BipGraph.maxDeg_eq _ h (Sum.inr ⟨0, hb⟩) (by rw [deg_full_inr, max_eq_left hab])

theorem maxDeg_void {a b : ℕ} {ha : 0 < a} {hb : 0 < b} : (void a b ha hb).maxDeg = 0 :=
  BipGraph.maxDeg_eq _ (fun v => (deg_void v).le) (Sum.inl ⟨0, ha⟩) (deg_void _)

/-- A graph is near-complete if the numbers of missing edges at all vertices are at most `10⁻⁵`
times the opposite side. -/
theorem nearComplete_of_compl {G : BipGraph} {k : ℕ} (h : ∀ v, G.compl.deg v ≤ k)
    (ha : 100000 * k ≤ G.a) (hb : 100000 * k ≤ G.b) : G.NearComplete := by
  have ha' : (100000 * k : ℚ) ≤ G.a := by exact_mod_cast ha
  have hb' : (100000 * k : ℚ) ≤ G.b := by exact_mod_cast hb
  constructor
  · intro x
    have h1 : (G.compl.deg (Sum.inl x) + G.deg (Sum.inl x) : ℚ) = G.b := by
      exact_mod_cast G.compl_deg_inl x
    have h2 : (G.compl.deg (Sum.inl x) : ℚ) ≤ k := by exact_mod_cast h (Sum.inl x)
    linarith
  · intro y
    have h1 : (G.compl.deg (Sum.inr y) + G.deg (Sum.inr y) : ℚ) = G.a := by
      exact_mod_cast G.compl_deg_inr y
    have h2 : (G.compl.deg (Sum.inr y) : ℚ) ≤ k := by exact_mod_cast h (Sum.inr y)
    linarith

/-- If all complement degrees are at least `h`, with equality somewhere, then `D = n - h`. -/
theorem maxDeg_of_compl {G : BipGraph} (hab : G.a = G.b) {h : ℕ} (h1 : ∀ v, h ≤ G.compl.deg v)
    (v : G.V) (hv : G.compl.deg v = h) : G.maxDeg + h = G.a := by
  have key : ∀ v, G.compl.deg v + G.deg v = G.a := by
    rintro (x | y)
    · exact (G.compl_deg_inl x).trans hab.symm
    · exact G.compl_deg_inr y
  have h3 : G.maxDeg = G.a - h :=
    G.maxDeg_eq (fun w => by have := key w; have := h1 w; omega) v (by have := key v; omega)
  have := key v
  omega

theorem ncard_eq_one {n : ℕ} {p : Fin n → Prop} (i : Fin n) (h : ∀ j, p j ↔ j = i) :
    {j | p j}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  exact ⟨i, Set.ext fun j => h j⟩

theorem ncard_eq_two {n : ℕ} {p : Fin n → Prop} (i i' : Fin n) (hi : i ≠ i')
    (h : ∀ j, p j ↔ j = i ∨ j = i') : {j | p j}.ncard = 2 := by
  rw [Set.ncard_eq_two]
  exact ⟨i, i', hi, Set.ext fun j => h j⟩

theorem compl_deg_offDiag {n : ℕ} {hn : 0 < n} (v : (offDiag n hn).compl.V) :
    (offDiag n hn).compl.deg v = 1 := by
  rcases v with x | y
  · rw [BipGraph.deg_inl]
    exact ncard_eq_one (n := n) x fun j => not_not.trans eq_comm
  · rw [BipGraph.deg_inr]
    exact ncard_eq_one (n := n) y fun j => not_not

theorem compl_deg_offCycle {n : ℕ} {hn : 0 < n} (h2 : 2 ≤ n) (v : (offCycle n hn).compl.V) :
    (offCycle n hn).compl.deg v = 2 := by
  rcases v with ⟨x, hx⟩ | ⟨y, hy⟩
  · rw [BipGraph.deg_inl]
    change x < n at hx
    by_cases h : x + 1 = n
    · refine ncard_eq_two (n := n) ⟨x, hx⟩ ⟨0, hn⟩ (by simp; omega) fun j => ?_
      change ¬ ¬ _ ↔ _
      have := j.2
      simp only [Fin.ext_iff, not_not]
      omega
    · refine ncard_eq_two (n := n) ⟨x, hx⟩ ⟨x + 1, by omega⟩ (by simp) fun j => ?_
      change ¬ ¬ _ ↔ _
      have := j.2
      simp only [Fin.ext_iff, not_not]
      omega
  · rw [BipGraph.deg_inr]
    change y < n at hy
    by_cases h : y = 0
    · refine ncard_eq_two (n := n) ⟨y, hy⟩ ⟨n - 1, by omega⟩ (by simp; omega) fun j => ?_
      change ¬ ¬ _ ↔ _
      have := j.2
      simp only [Fin.ext_iff, not_not]
      omega
    · refine ncard_eq_two (n := n) ⟨y, hy⟩ ⟨y - 1, by omega⟩ (by simp; omega) fun j => ?_
      change ¬ ¬ _ ↔ _
      have := j.2
      simp only [Fin.ext_iff, not_not]
      omega

theorem ncard_half {m : ℕ} (x : Fin (2 * m)) :
    {y : Fin (2 * m) | x.val / 2 = y.val / 2}.ncard = 2 :=
  ncard_eq_two ⟨2 * (x.val / 2), by omega⟩ ⟨2 * (x.val / 2) + 1, by omega⟩ (by simp) fun j => by
    simp only [Fin.ext_iff]
    omega

theorem compl_deg_offSquares {m : ℕ} {hm : 0 < m} (v : (offSquares m hm).compl.V) :
    (offSquares m hm).compl.deg v = 2 := by
  rcases v with x | y
  · refine (BipGraph.deg_inl _ x).trans ((?_ : _ = _).trans (ncard_half (m := m) x))
    exact congrArg Set.ncard (Set.ext fun j => not_not)
  · refine (BipGraph.deg_inr _ y).trans ((?_ : _ = _).trans (ncard_half (m := m) y))
    exact congrArg Set.ncard (Set.ext fun j => not_not.trans eq_comm)

theorem compl_deg_offSquaresPlus {m : ℕ} {hm : 0 < m} (v : (offSquaresPlus m hm).compl.V) :
    2 ≤ (offSquaresPlus m hm).compl.deg v ∧ (offSquaresPlus m hm).compl.deg v ≤ 3 := by
  rcases v with x | y
  · rw [BipGraph.deg_inl]
    constructor
    · rw [← ncard_half (m := m) x]
      exact Set.ncard_le_ncard (fun j hj => not_not.2 (Or.inl hj)) (Set.toFinite _)
    · refine (Set.ncard_le_ncard (t := {j : Fin (2 * m) | x.val / 2 = j.val / 2} ∪
        {j : Fin (2 * m) | j.val = 2}) (fun j hj => (not_not.1 hj).imp id And.right)
        (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
      refine Nat.add_le_add (ncard_half (m := m) x).le
        ((Set.ncard_le_one_iff (Set.toFinite _)).2 fun {a b} ha hb => ?_)
      exact Fin.ext (Eq.trans ha (Eq.symm hb))
  · rw [BipGraph.deg_inr]
    constructor
    · rw [← ncard_half (m := m) y]
      exact Set.ncard_le_ncard (fun j hj => not_not.2 (Or.inl (Eq.symm hj))) (Set.toFinite _)
    · refine (Set.ncard_le_ncard (t := {j : Fin (2 * m) | y.val / 2 = j.val / 2} ∪
        {j : Fin (2 * m) | j.val = 0}) (fun j hj => (not_not.1 hj).imp Eq.symm And.left)
        (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
      refine Nat.add_le_add (ncard_half (m := m) y).le
        ((Set.ncard_le_one_iff (Set.toFinite _)).2 fun {a b} ha hb => ?_)
      exact Fin.ext (Eq.trans ha (Eq.symm hb))

theorem nearComplete_full {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (full a b ha hb).NearComplete := by
  constructor
  · intro x
    rw [deg_full_inl]
    have : (0 : ℚ) ≤ b := Nat.cast_nonneg _
    change (1 - 1 / 100000 : ℚ) * b ≤ b
    linarith
  · intro y
    rw [deg_full_inr]
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg _
    change (1 - 1 / 100000 : ℚ) * a ≤ a
    linarith

theorem compl_deg_offDiagSucc {n : ℕ} {hn : 0 < n} :
    (∀ x, (offDiagSucc n hn).compl.deg (Sum.inl x) = 1) ∧
      ∀ y, (offDiagSucc n hn).compl.deg (Sum.inr y) ≤ 1 := by
  constructor
  · intro x
    rw [BipGraph.deg_inl]
    exact ncard_eq_one (n := n + 1) (Fin.castSucc x) fun j =>
      not_not.trans (by rw [Fin.ext_iff]; exact eq_comm)
  · intro y
    rw [BipGraph.deg_inr]
    refine (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {i j} hi hj => ?_
    exact Fin.ext ((not_not.1 hi).trans (not_not.1 hj).symm)

theorem offDiag_props (n₀ : ℕ) (hn : 0 < n₀ + 100000) :
    (offDiag _ hn).NearComplete ∧ (offDiag _ hn).maxDeg + 1 = n₀ + 100000 := by
  refine ⟨nearComplete_of_compl (k := 1) (fun v => (compl_deg_offDiag v).le) ?_ ?_,
    maxDeg_of_compl rfl (fun v => (compl_deg_offDiag v).ge) (Sum.inl ⟨0, hn⟩) (compl_deg_offDiag _)⟩
  · change 100000 * 1 ≤ n₀ + 100000; omega
  · change 100000 * 1 ≤ n₀ + 100000; omega

/-- `K_{n,n}` minus a perfect matching has an absence system: the vertices `x` in `A` and `x` in `B`
are not adjacent, and both get the colour `x` as their only absent colour. -/
theorem hasAbsenceSystem_offDiag {n : ℕ} (hn : 0 < n) : (offDiag n hn).HasAbsenceSystem := by
  have hD : (offDiag n hn).maxDeg + 1 = n :=
    maxDeg_of_compl rfl (fun v => (compl_deg_offDiag v).ge) (Sum.inl ⟨0, hn⟩) (compl_deg_offDiag _)
  have hdeg : ∀ v, (offDiag n hn).deg v + 1 = n := by
    rintro (x | y)
    · have h1 := (offDiag n hn).compl_deg_inl x
      rw [compl_deg_offDiag] at h1
      exact (Nat.add_comm _ _).trans h1
    · have h1 := (offDiag n hn).compl_deg_inr y
      rw [compl_deg_offDiag] at h1
      exact (Nat.add_comm _ _).trans h1
  let f : (offDiag n hn).V → Fin ((offDiag n hn).maxDeg + 1) :=
    Sum.elim (fun x : Fin n => Fin.cast hD.symm x) fun y : Fin n => Fin.cast hD.symm y
  refine ⟨fun v => {f v}, f, fun v => ?_, ?_, fun v => Finset.mem_singleton_self _, fun c => ?_⟩
  · have := hdeg v
    rw [Finset.card_singleton]
    omega
  · rintro (x | y) (x' | y') h
    · exact absurd h (BipGraph.graph_adj_ll _)
    · exact fun e => (BipGraph.graph_adj_lr (offDiag n hn)).1 h (Fin.cast_injective hD.symm e)
    · exact fun e => (BipGraph.graph_adj_rl (offDiag n hn)).1 h (Fin.cast_injective hD.symm e).symm
    · exact absurd h (BipGraph.graph_adj_rr _)
  · rfl

/-- `K_{n,n}` has no absence system: every vertex would have its own colour as its only absent
colour, and balance would give a vertex of `A` and a vertex of `B` the same colour. -/
theorem not_hasAbsenceSystem_full {n : ℕ} (hn : 0 < n) :
    ¬ (full n n hn hn).HasAbsenceSystem := by
  rintro ⟨P, f, hP, hf, hfP, hb⟩
  have hD : (full n n hn hn).maxDeg = n := maxDeg_full.trans (max_self n)
  have key : ∀ y : Fin n, ∀ c ∈ P (Sum.inr y), c = f (Sum.inr y) := fun y c hc => by
    have hcard : (P (Sum.inr y)).card = 1 := by
      rw [hP, hD, deg_full_inr y]
      omega
    exact Finset.card_le_one.1 hcard.le c hc _ (hfP _)
  have h1 : 0 < (full n n hn hn).absentA P (f (Sum.inl ⟨0, hn⟩)) :=
    Finset.card_pos.2 ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfP _⟩⟩
  have h2 : (full n n hn hn).absentA P (f (Sum.inl ⟨0, hn⟩)) ≤ n :=
    (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  have h3 : n - (full n n hn hn).absentA P (f (Sum.inl ⟨0, hn⟩)) =
      n - (full n n hn hn).absentB P (f (Sum.inl ⟨0, hn⟩)) := hb _
  have h4 : 0 < (full n n hn hn).absentB P (f (Sum.inl ⟨0, hn⟩)) := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h4
  exact hf (Sum.inl ⟨0, hn⟩) (Sum.inr y) ((BipGraph.graph_adj_lr (full n n hn hn)).2 trivial)
    (key y _ (Finset.mem_filter.1 hy).2)

/-- `K_{mh,mh}` minus `m` disjoint copies of `K_{h,h}`. -/
abbrev offBlocks (m h : ℕ) (hmh : 0 < m * h) : BipGraph :=
  ⟨m * h, m * h, hmh, hmh, fun x y => x.divNat ≠ y.divNat⟩

theorem ncard_block {m h : ℕ} (i : Fin m) : {y : Fin (m * h) | y.divNat = i}.ncard = h := by
  have : {y : Fin (m * h) | y.divNat = i} =
      (fun r : Fin h => finProdFinEquiv (i, r)) '' Set.univ := by
    ext y
    constructor
    · rintro rfl
      exact ⟨y.modNat, trivial, finProdFinEquiv.apply_symm_apply y⟩
    · rintro ⟨r, -, rfl⟩
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, r))
  rw [this, Set.ncard_image_of_injective _ fun r r' e =>
    congrArg Prod.snd (finProdFinEquiv.injective e), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem compl_deg_offBlocks {m h : ℕ} {hmh : 0 < m * h} (v : (offBlocks m h hmh).compl.V) :
    (offBlocks m h hmh).compl.deg v = h := by
  rcases v with x | y
  · refine (BipGraph.deg_inl _ _).trans (Eq.trans ?_ (ncard_block x.divNat))
    exact congrArg Set.ncard (Set.ext fun y => not_not.trans eq_comm)
  · refine (BipGraph.deg_inr _ _).trans (Eq.trans ?_ (ncard_block y.divNat))
    exact congrArg Set.ncard (Set.ext fun x => not_not)

/-! ## A total colouring of `offSquares` for odd `m`

For odd `m`, the graph `K_{2m,2m}` minus `m` disjoint 4-cycles has a total colouring with
`2m - 1 = D + 1` colours. Write a vertex as a pair `i = ⌊x / 2⌋`, `ε = x mod 2`. The four vertices
with the same `i` get the colour `i`. The edge from `(i, ε)` to `(j, δ)` gets a colour below `m` if
`ε = δ` and a colour from `m` to `2m - 2` otherwise. -/

/-- The colour below `m`: half of `i + j` modulo the odd number `m = 2t + 1`. -/
def halfSum (t i j : ℕ) : ℕ := (i + j) * (t + 1) % (2 * t + 1)

/-- The colour from `m = 2t + 1` on, for different `i` and `j` below `m`: `2t` plus the residue of
`j - i` modulo `m`, which is not `0`. -/
def shiftDiff (t i j : ℕ) : ℕ := 2 * t + (if i < j then j - i else j + (2 * t + 1) - i)

theorem halfSum_inj {t i j j' : ℕ} (hj : j < 2 * t + 1) (hj' : j' < 2 * t + 1)
    (h : halfSum t i j = halfSum t i j') : j = j' := by
  have h1 : (i + j) * (t + 1) ≡ (i + j') * (t + 1) [MOD 2 * t + 1] := h
  have hc : Nat.gcd (2 * t + 1) (t + 1) = 1 := by
    have : Nat.Coprime (t + 1 + t) (t + 1) := by simp
    rwa [show t + 1 + t = 2 * t + 1 by omega] at this
  have h2 : j ≡ j' [MOD 2 * t + 1] :=
    Nat.ModEq.add_left_cancel' i (Nat.ModEq.cancel_right_of_coprime hc h1)
  exact Nat.ModEq.eq_of_lt_of_lt h2 hj hj'

theorem halfSum_comm (t i j : ℕ) : halfSum t i j = halfSum t j i := by
  rw [halfSum, halfSum, add_comm]

theorem halfSum_self {t i : ℕ} (hi : i < 2 * t + 1) : halfSum t i i = i := by
  rw [halfSum, show (i + i) * (t + 1) = i + (2 * t + 1) * i by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi]

theorem halfSum_lt (t i j : ℕ) : halfSum t i j < 2 * t + 1 := Nat.mod_lt _ (by omega)

/-- The total colouring of `offSquares (2 * t + 1)` as a table. -/
def squareTable (t : ℕ) (x y : ℕ) : ℕ :=
  if x % 2 = y % 2 then halfSum t (x / 2) (y / 2) else shiftDiff t (x / 2) (y / 2)

theorem squareTable_lt {t x y : ℕ} (hx : x < 2 * (2 * t + 1)) (hy : y < 2 * (2 * t + 1))
    (h : x / 2 ≠ y / 2) : squareTable t x y < 4 * t + 1 := by
  have := halfSum_lt t (x / 2) (y / 2)
  unfold squareTable shiftDiff
  split_ifs <;> omega

theorem squareTable_row {t x y y' : ℕ} (hx : x < 2 * (2 * t + 1)) (hy : y < 2 * (2 * t + 1))
    (hy' : y' < 2 * (2 * t + 1)) (e : squareTable t x y = squareTable t x y') : y = y' := by
  have h1 := halfSum_lt t (x / 2) (y / 2)
  have h2 := halfSum_lt t (x / 2) (y' / 2)
  have h3 := halfSum_inj (t := t) (i := x / 2) (j := y / 2) (j' := y' / 2) (by omega) (by omega)
  unfold squareTable shiftDiff at e
  split_ifs at e
  · have := h3 e; omega
  all_goals omega

theorem squareTable_col {t x x' y : ℕ} (hx : x < 2 * (2 * t + 1)) (hx' : x' < 2 * (2 * t + 1))
    (e : squareTable t x y = squareTable t x' y) : x = x' := by
  have h1 := halfSum_lt t (x / 2) (y / 2)
  have h2 := halfSum_lt t (x' / 2) (y / 2)
  have h3 := halfSum_inj (t := t) (i := y / 2) (j := x / 2) (j' := x' / 2) (by omega) (by omega)
  rw [halfSum_comm t (y / 2), halfSum_comm t (y / 2)] at h3
  unfold squareTable shiftDiff at e
  split_ifs at e
  · have := h3 e; omega
  all_goals omega

theorem squareTable_ne {t x y : ℕ} (hx : x < 2 * (2 * t + 1)) (hy : y < 2 * (2 * t + 1))
    (h : x / 2 ≠ y / 2) : squareTable t x y ≠ x / 2 ∧ squareTable t x y ≠ y / 2 := by
  have h1 := halfSum_lt t (x / 2) (y / 2)
  constructor <;> intro e <;> unfold squareTable shiftDiff at e <;> split_ifs at e
  · exact h (halfSum_inj (t := t) (i := x / 2) (by omega) (by omega)
      (e.trans (halfSum_self (by omega)).symm)).symm
  · omega
  · omega
  · rw [halfSum_comm] at e
    exact h (halfSum_inj (t := t) (i := y / 2) (by omega) (by omega)
      (e.trans (halfSum_self (by omega)).symm))
  · omega
  · omega

theorem chi_offSquares (t : ℕ) (hm : 0 < 2 * t + 1) :
    (offSquares (2 * t + 1) hm).maxDeg = 4 * t ∧
      (offSquares (2 * t + 1) hm).chi = (offSquares (2 * t + 1) hm).maxDeg + 1 := by
  have hD : (offSquares (2 * t + 1) hm).maxDeg = 4 * t := by
    have := maxDeg_of_compl (G := offSquares (2 * t + 1) hm) rfl
      (fun v => (compl_deg_offSquares v).ge) (Sum.inl ⟨0, by change 0 < 2 * (2 * t + 1); omega⟩)
      (compl_deg_offSquares _)
    change _ = 2 * (2 * t + 1) at this
    omega
  refine ⟨hD, totalChromaticNumber_eq _ ?_ fun m ⟨f, g, h⟩ => BipGraph.lt_of_colouring _ h⟩
  rw [hD]
  refine ⟨fun v => ⟨(Sum.elim (fun x => x.val) (fun y => y.val) v) / 2, ?_⟩,
    BipGraph.edgeColouring (G := offSquares (2 * t + 1) hm) fun x y =>
      if h : x.val / 2 ≠ y.val / 2 then ⟨squareTable t x y, squareTable_lt x.2 y.2 h⟩
      else ⟨0, by omega⟩, BipGraph.isTotal_edgeColouring ?_ ?_ ?_⟩
  · rcases v with ⟨x, hx⟩ | ⟨y, hy⟩
    · change x < 2 * (2 * t + 1) at hx
      change x / 2 < 4 * t + 1
      omega
    · change y < 2 * (2 * t + 1) at hy
      change y / 2 < 4 * t + 1
      omega
  · intro x y y' h h' hne e
    rw [dite_eq_left h, dite_eq_left h', Fin.mk.injEq] at e
    exact hne (Fin.ext (squareTable_row x.2 y.2 y'.2 e))
  · intro x x' y h h' hne e
    rw [dite_eq_left h, dite_eq_left h', Fin.mk.injEq] at e
    exact hne (Fin.ext (squareTable_col x.2 x'.2 e))
  · intro x y h
    have h1 := squareTable_ne x.2 y.2 h
    rw [dite_eq_left h]
    exact ⟨fun e => h (congrArg Fin.val e), fun e => h1.1 (congrArg Fin.val e),
      fun e => h1.2 (congrArg Fin.val e)⟩

/-! ## Graphs with at most three vertices, and one with four -/

/-- The edge from `x` to `y` in a complete bipartite graph. -/
def fullEdge {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (x : Fin a) (y : Fin b) :
    (full a b ha hb).graph.edgeSet :=
  ⟨s(Sum.inl x, Sum.inr y), (BipGraph.graph_adj_lr (full a b ha hb)).2 trivial⟩

theorem not_adj_void1 (u v : void1.V) : ¬ void1.graph.Adj u v := by
  rcases u with x | y <;> rcases v with x' | y'
  · exact BipGraph.graph_adj_ll _
  · exact fun h => (BipGraph.graph_adj_lr void1).1 h
  · exact fun h => (BipGraph.graph_adj_rl void1).1 h
  · exact BipGraph.graph_adj_rr _

theorem isEmpty_edge_void1 : IsEmpty void1.graph.edgeSet := by
  refine ⟨fun ⟨e, he⟩ => ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact not_adj_void1 u v he

theorem maxDeg_edge1 : edge1.maxDeg = 1 := maxDeg_full

/-- Two vertices on each side and one edge, from `0` to `0`. -/
abbrev corner : BipGraph := ⟨2, 2, two_pos, two_pos, fun x y => x = 0 ∧ y = 0⟩

theorem deg_corner : corner.deg (Sum.inl 0) = 1 ∧ corner.deg (Sum.inl 1) = 0 ∧
    corner.deg (Sum.inr 0) = 1 ∧ corner.deg (Sum.inr 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (corner.deg_inl 0).trans (ncard_eq_one (n := 2) 0 (by decide))
  · refine (corner.deg_inl 1).trans ((Set.ncard_eq_zero (Set.toFinite _)).2 ?_)
    exact Set.eq_empty_of_forall_notMem fun y h => absurd h.1 (by decide)
  · exact (corner.deg_inr 0).trans (ncard_eq_one (n := 2) 0 (by decide))
  · refine (corner.deg_inr 1).trans ((Set.ncard_eq_zero (Set.toFinite _)).2 ?_)
    exact Set.eq_empty_of_forall_notMem fun y h => absurd h.2 (by decide)

theorem maxDeg_corner : corner.maxDeg = 1 := by
  refine corner.maxDeg_eq ?_ (Sum.inl 0) deg_corner.1
  rintro (x | y)
  · obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
    · exact deg_corner.1.le
    · exact deg_corner.2.1.le.trans zero_le_one
  · obtain rfl | rfl : y = 0 ∨ y = 1 := by revert y; decide
    · exact deg_corner.2.2.1.le
    · exact deg_corner.2.2.2.le.trans zero_le_one

theorem degreeCount_star2 (j : ℕ) :
    star2.degreeCount j = if j = 1 then 2 else if j = 2 then 1 else 0 := by
  classical
  have hA : ∀ x, star2.deg (Sum.inl x) = 2 := fun x => deg_full_inl x
  have hB : ∀ y, star2.deg (Sum.inr y) = 1 := fun y => deg_full_inr y
  rw [BipGraph.degreeCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Finset.card_filter, Fintype.sum_sum_type]
  simp only [hA, hB]
  change (∑ _ : Fin 1, _) + (∑ _ : Fin 2, _) = _
  simp only [Fin.sum_univ_one, Fin.sum_univ_two]
  split_ifs <;> omega

/-! ## Tripartite graphs -/

/-- The complete tripartite graph with parts of size `m`. -/
def tripartite (m : ℕ) : SimpleGraph (Fin 3 × Fin m) :=
  SimpleGraph.fromRel fun u v => u.1 ≠ v.1

theorem tripartite_adj {m : ℕ} {u v : Fin 3 × Fin m} : (tripartite m).Adj u v ↔ u.1 ≠ v.1 :=
  (SimpleGraph.fromRel_adj _ _ _).trans
    ⟨fun h => h.2.elim id Ne.symm, fun h => ⟨fun e => h (congrArg Prod.fst e), Or.inl h⟩⟩

/-- The cycle through `(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)`. -/
def sixCycle : SimpleGraph (Fin 3 × Fin 2) :=
  SimpleGraph.fromRel fun u v => (v.1 = u.1 + 1 ∧ (v.2 = u.2 ↔ u.1 ≠ 2))

theorem sixCycle_adj {u v : Fin 3 × Fin 2} : sixCycle.Adj u v ↔ u ≠ v ∧
    ((v.1 = u.1 + 1 ∧ (v.2 = u.2 ↔ u.1 ≠ 2)) ∨ (u.1 = v.1 + 1 ∧ (u.2 = v.2 ↔ v.1 ≠ 2))) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Needed in `Sanity.triangleThreshold_pos`: in the decomposition of `tripartite m` into the triangles
with coordinate sum zero modulo `m`, only one of these triangles contains a given edge. -/
theorem eq_of_sum_eq {k : ℕ} {s s' : Fin 3 → Fin (k + 1)}
    (h : s' 0 + s' 1 + s' 2 = s 0 + s 1 + s 2) {i j : Fin 3} (hij : i ≠ j) (h1 : s' i = s i)
    (h2 : s' j = s j) : s' = s := by
  have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  funext l
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
    rcases h3 l with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hij
      | assumption
      | simpa only [h1, h2, add_left_inj, add_right_inj] using h

/-- `tripartite m` without the edge from `(0, 0)` to `(1, 0)`. -/
def tripartiteMinus (m : ℕ) (hm : 0 < m) : SimpleGraph (Fin 3 × Fin m) :=
  SimpleGraph.fromRel fun u v => u.1 ≠ v.1 ∧
    ¬ (u = (0, ⟨0, hm⟩) ∧ v = (1, ⟨0, hm⟩)) ∧ ¬ (v = (0, ⟨0, hm⟩) ∧ u = (1, ⟨0, hm⟩))

theorem tripartiteMinus_adj {m : ℕ} {hm : 0 < m} {u v : Fin 3 × Fin m} :
    (tripartiteMinus m hm).Adj u v ↔ u.1 ≠ v.1 ∧
      ¬ (u = (0, ⟨0, hm⟩) ∧ v = (1, ⟨0, hm⟩)) ∧ ¬ (v = (0, ⟨0, hm⟩) ∧ u = (1, ⟨0, hm⟩)) :=
  (SimpleGraph.fromRel_adj _ _ _).trans
    ⟨fun h => h.2.elim id fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
      fun h => ⟨fun e => h.1 (congrArg Prod.fst e), Or.inl h⟩⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear.SmallGraphs
end
