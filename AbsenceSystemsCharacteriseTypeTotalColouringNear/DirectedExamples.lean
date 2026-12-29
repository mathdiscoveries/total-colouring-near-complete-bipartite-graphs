/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Directed
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Unequal

/-! # The directed criterion for total colourings, and both outcomes

The criterion for total colourings with `D + 1` colours, and arbitrarily large graphs with either
answer: a missing matching that covers `A` gives Type 1, and `10⁵` large missing stars give Type 2.
-/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {n₀ : ℕ}

/-- The directed criterion of (3). -/
theorem type_one_iff_hasMissingDigraph (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph)
    (hN : n₀ ≤ G.N) (hG : G.NearComplete) (hab : G.b = G.a + 1) (hD : G.maxDeg = G.a)
    (hA : ∀ x, G.deg (Sum.inl x) = G.maxDeg) :
    G.chi = G.maxDeg + 1 ↔ G.HasMissingDigraph := by
  rw [← G.hasAbsenceSystem_iff_hasMissingDigraph hab hD hA]
  exact ⟨G.hasAbsenceSystem_of_chi, type_one_of_absence_lt hP hn G hN hG (by omega)⟩

/-- The graph with sides `n` and `n + 1` in which the only missing neighbour of `x` in `A` is `β x`. -/
def oneMissing (n : ℕ) (hn : 0 < n) (β : Fin n → Fin (n + 1)) : BipGraph :=
  ⟨n, n + 1, hn, Nat.succ_pos n, fun x y => y ≠ β x⟩

section
variable {n : ℕ} (hn : 0 < n) (β : Fin n → Fin (n + 1))

theorem oneMissing_compl_inl (x : Fin n) : (oneMissing n hn β).compl.deg (Sum.inl x) = 1 := by
  refine ((oneMissing n hn β).compl.deg_inl x).trans (Set.ncard_eq_one.2 ⟨β x, ?_⟩)
  ext y
  exact not_not

theorem oneMissing_ncard (y : Fin (n + 1)) :
    {x | ¬ (oneMissing n hn β).adj x y}.ncard = {x | β x = y}.ncard := by
  congr 1
  ext x
  exact not_not.trans eq_comm

theorem oneMissing_compl_inr (y : Fin (n + 1)) :
    (oneMissing n hn β).compl.deg (Sum.inr y) = {x | β x = y}.ncard :=
  ((oneMissing n hn β).compl.deg_inr y).trans (oneMissing_ncard hn β y)

theorem oneMissing_deg_inl (x : Fin n) : (oneMissing n hn β).deg (Sum.inl x) = n := by
  have h1 := (oneMissing n hn β).compl_deg_inl x
  have h2 := oneMissing_compl_inl hn β x
  change _ = n + 1 at h1
  omega

theorem oneMissing_maxDeg : (oneMissing n hn β).maxDeg = n := by
  refine (oneMissing n hn β).maxDeg_eq (fun v => ?_) (Sum.inl ⟨0, hn⟩) (oneMissing_deg_inl hn β _)
  rcases v with x | y
  · exact (oneMissing_deg_inl hn β x).le
  · have h1 := (oneMissing n hn β).compl_deg_inr y
    change _ = n at h1
    omega

theorem oneMissing_nearComplete (h1 : 100000 ≤ n) (h2 : ∀ y, 100000 * {x | β x = y}.ncard ≤ n) :
    (oneMissing n hn β).NearComplete := by
  refine nearComplete_of_compl_deg _ (fun x => ?_) fun y => ?_
  · rw [oneMissing_compl_inl hn β x]
    exact h1.trans (Nat.le_succ n)
  · rw [oneMissing_compl_inr hn β y]
    exact h2 y

/-- The directed graphs of the criterion for `oneMissing n hn β`. -/
theorem oneMissing_digraph : (oneMissing n hn β).HasMissingDigraph ↔
    ∃ R : Digraph (Fin (n + 1)), (∀ y, ¬ R.Adj y y) ∧
      ∀ y, {z | R.Adj y z}.ncard = {x | β x = y}.ncard ∧
        {z | R.Adj z y}.ncard = {x | β x = y}.ncard :=
  ⟨fun ⟨R, h1, h2⟩ => ⟨R, h1, fun y => ⟨(h2 y).1.trans (oneMissing_ncard hn β y),
      (h2 y).2.trans (oneMissing_ncard hn β y)⟩⟩,
    fun ⟨R, h1, h2⟩ => ⟨R, h1, fun y => ⟨(h2 y).1.trans (oneMissing_ncard hn β y).symm,
      (h2 y).2.trans (oneMissing_ncard hn β y).symm⟩⟩⟩

end

/-- A missing matching that covers `A` admits a directed cycle through its ends. -/
theorem hasMissingDigraph_castSucc (k : ℕ) :
    (oneMissing (k + 2) (by omega) Fin.castSucc).HasMissingDigraph := by
  let σ : Fin (k + 2) ≃ Fin (k + 2) := Equiv.addRight 1
  have hσ : ∀ i, σ i ≠ i := fun i => by simp [σ]
  refine (oneMissing_digraph _ _).2 ⟨⟨fun y z => ∃ i : Fin (k + 2), y = i.castSucc ∧ z = (σ i).castSucc⟩, ?_, fun y => ⟨?_, ?_⟩⟩
  · rintro y ⟨i, h1, h2⟩
    exact hσ i (Fin.castSucc_injective _ (h2.symm.trans h1))
  · rw [← Set.ncard_image_of_injective _
      ((Fin.castSucc_injective _).comp σ.injective)]
    congr 1
    ext z
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, h1.symm, h2.symm⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, h1.symm, h2.symm⟩
  · rw [← Set.ncard_image_of_injective _
      ((Fin.castSucc_injective _).comp σ.symm.injective)]
    congr 1
    ext z
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨σ i, h2.symm, by simpa using h1.symm⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨σ.symm i, h2.symm, by simpa using h1.symm⟩

/-- Type 1 occurs in the case `|B| = |A| + 1`, `D = |A|`, for arbitrarily large `N`. -/
theorem exists_directed_type_one (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (m : ℕ) :
    ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 1 := by
  let k := max m n₀
  have h0 : 0 < k + 2 := by omega
  have hN : k + 3 ≤ (oneMissing (k + 2) h0 Fin.castSucc).N := le_max_right (k + 2) (k + 3)
  have hk : n₀ ≤ k := le_max_right _ _
  have hD := oneMissing_maxDeg h0 Fin.castSucc
  have hG : (oneMissing (k + 2) h0 Fin.castSucc).NearComplete := by
    refine oneMissing_nearComplete h0 _ (by omega) fun y => ?_
    have : {x : Fin (k + 2) | x.castSucc = y}.ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb =>
        Fin.castSucc_injective _ (ha.trans hb.symm)
    omega
  have hA : ∀ x, (oneMissing (k + 2) h0 Fin.castSucc).deg (Sum.inl x) =
      (oneMissing (k + 2) h0 Fin.castSucc).maxDeg := fun x =>
    (oneMissing_deg_inl h0 _ x).trans hD.symm
  refine ⟨_, (le_max_left m n₀).trans ((Nat.le_add_right k 3).trans hN), hG, rfl, hD, hA, ?_⟩
  exact (type_one_iff_hasMissingDigraph hP hn _ (hk.trans ((Nat.le_add_right k 3).trans hN)) hG rfl
    hD hA).2 (hasMissingDigraph_castSucc k)

/-- The remainder modulo `10⁵`, as a map to a larger range. -/
def residue (k : ℕ) (x : Fin (100000 * k)) : Fin (100000 * k + 1) :=
  ⟨x.val % 100000, by have := x.2; omega⟩

theorem ncard_residue_le (k : ℕ) (y) : {x | residue k x = y}.ncard ≤ k := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have : (Finset.univ.filter fun x => residue k x = y).card ≤ (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val / 100000) (fun x _ => ?_)
      fun x hx z hz h => Fin.ext ?_
    · have := x.2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · have h1 : x.val % 100000 = y.val := congrArg Fin.val (Finset.mem_filter.1 hx).2
      have h2 : z.val % 100000 = y.val := congrArg Fin.val (Finset.mem_filter.1 hz).2
      change x.val / 100000 = z.val / 100000 at h
      omega
  simpa using this

theorem le_ncard_residue (k : ℕ) : k ≤ {x | residue k x = 0}.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have : (Finset.univ : Finset (Fin k)).card ≤
      (Finset.univ.filter fun x => residue k x = 0).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => (⟨100000 * i.val, by have := i.2; omega⟩ : Fin (100000 * k))) (fun i _ => ?_)
      fun i _ j _ h => Fin.ext ?_
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩)
      change 100000 * i.val % 100000 = 0
      omega
    · have : 100000 * i.val = 100000 * j.val := congrArg Fin.val h
      omega
  simpa using this

/-- With `k ≥ 10⁵` leaves at each of the `10⁵` centres of the missing stars, a centre would need `k`
out-neighbours among the other centres. -/
theorem not_hasMissingDigraph_residue (k : ℕ) (hk : 100000 ≤ k) :
    ¬ (oneMissing (100000 * k) (by omega) (residue k)).HasMissingDigraph := by
  rw [oneMissing_digraph]
  rintro ⟨R, hR, hdeg⟩
  have h1 := (hdeg 0).1
  have h2 := le_ncard_residue k
  have h3 : {z | R.Adj 0 z}.ncard ≤
      ((Finset.Ico 1 100000 : Finset ℕ) : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun z : Fin (100000 * k + 1) => z.val) (fun z hz => ?_)
      Fin.val_injective.injOn (Finset.finite_toSet _)
    have h4 : 0 < {x | residue k x = z}.ncard := by
      rw [← (hdeg z).2]
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hz⟩
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 h4
    have h6 : x.val % 100000 = z.val := congrArg Fin.val hx
    have h7 : z.val ≠ 0 := fun h => hR 0 (by
      have : z = 0 := Fin.ext h
      rw [this] at hz
      exact hz)
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega
  rw [Set.ncard_coe_finset, Nat.card_Ico] at h3
  omega

/-- Type 2 occurs in the case `|B| = |A| + 1`, `D = |A|`, for arbitrarily large `N`. -/
theorem exists_directed_type_two (m : ℕ) :
    ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 2 := by
  let k := max m 100000
  have hk : 100000 ≤ k := le_max_right _ _
  have hm : m ≤ k := le_max_left _ _
  have h0 : 0 < 100000 * k := by omega
  have hD := oneMissing_maxDeg h0 (residue k)
  have hA : ∀ x, (oneMissing (100000 * k) h0 (residue k)).deg (Sum.inl x) =
      (oneMissing (100000 * k) h0 (residue k)).maxDeg := fun x =>
    (oneMissing_deg_inl h0 _ x).trans hD.symm
  have hN : 100000 * k ≤ (oneMissing (100000 * k) h0 (residue k)).N :=
    le_max_left (100000 * k) (100000 * k + 1)
  refine ⟨_, by omega, oneMissing_nearComplete h0 _ (by omega) fun y =>
    Nat.mul_le_mul_left _ (ncard_residue_le k y), rfl, hD, hA, ?_⟩
  refine (chi_eq_or _).resolve_left fun h => ?_
  exact not_hasMissingDigraph_residue k hk
    ((hasAbsenceSystem_iff_hasMissingDigraph _ rfl hD hA).1 (hasAbsenceSystem_of_chi _ h))

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
