/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingCount
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

/-! # Distinguishing colourings: separating sets and the enlarged graph

Few sets of a prescribed size `w` that separate the vertices of `B`, built from the binary digits,
and the graph that arises from `G` when `w` vertices are added to `A`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

theorem exists_cover {β : Type*} [DecidableEq β] {X : Finset β} {w : ℕ} (hw : w ≤ X.card) (M : ℕ) :
    ∀ Y ⊆ X, Y.card ≤ M * w →
      ∃ W : Fin M → Finset β, (∀ j, (W j).card = w ∧ W j ⊆ X) ∧ ∀ y ∈ Y, ∃ j, y ∈ W j := by
  induction M with
  | zero =>
    intro Y _ h
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun y hy => ?_⟩
    have := Finset.card_pos.2 ⟨y, hy⟩
    omega
  | succ M ih =>
    intro Y hY h
    obtain ⟨Y₀, h0, h0c⟩ := Finset.exists_subset_card_eq (min_le_right w Y.card)
    obtain ⟨W₀, k1, k2, k3⟩ := Finset.exists_subsuperset_card_eq (h0.trans hY)
      (h0c.trans_le (min_le_left _ _)) hw
    obtain ⟨W, hW, hc⟩ := ih (Y \ Y₀) (Finset.sdiff_subset.trans hY) (by
      rw [Finset.card_sdiff_of_subset h0, h0c]
      rw [add_mul, one_mul] at h
      omega)
    refine ⟨Fin.cons W₀ W, fun j => ?_, fun y hy => ?_⟩
    · refine Fin.cases ⟨k3, k2⟩ (fun j => ?_) j
      rw [Fin.cons_succ]
      exact hW j
    · by_cases hy0 : y ∈ Y₀
      · exact ⟨0, k1 hy0⟩
      · obtain ⟨j, hj⟩ := hc y (Finset.mem_sdiff.2 ⟨hy, hy0⟩)
        exact ⟨j.succ, by rwa [Fin.cons_succ]⟩

/-- `M` sets of size `w` that separate `X` from its complement. -/
theorem exists_separators {b w M : ℕ} (hw : w ≤ b) (h1 : b ≤ M * w) (h2 : b ≤ M * (b - w))
    (X : Finset (Fin b)) :
    ∃ W : Fin M → Finset (Fin b), (∀ j, (W j).card = w) ∧
      ∀ y ∈ X, ∀ y' ∉ X, ∃ j, y ∈ W j ∧ y' ∉ W j := by
  have hle : ∀ Y : Finset (Fin b), Y.card ≤ b := fun Y => by
    simpa using Finset.card_le_univ Y
  by_cases hX : w ≤ X.card
  · obtain ⟨W, k1, k2⟩ := exists_cover hX M X subset_rfl ((hle X).trans h1)
    refine ⟨W, fun j => (k1 j).1, fun y hy y' hy' => ?_⟩
    obtain ⟨j, hj⟩ := k2 y hy
    exact ⟨j, hj, fun h => hy' ((k1 j).2 h)⟩
  · have hc : Xᶜ.card = b - X.card := by rw [Finset.card_compl, Fintype.card_fin]
    obtain ⟨W, k1, k2⟩ := exists_cover (X := Xᶜ) (w := b - w) (by omega) M Xᶜ subset_rfl
      ((hle _).trans h2)
    refine ⟨fun j => (W j)ᶜ, fun j => ?_, fun y hy y' hy' => ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, (k1 j).1]
      omega
    · obtain ⟨j, hj⟩ := k2 y' (Finset.mem_compl.2 hy')
      exact ⟨j, Finset.mem_compl.2 fun h => Finset.mem_compl.1 ((k1 j).2 h) hy,
        fun h => Finset.mem_compl.1 h hj⟩

theorem many_digits {L : ℕ} (h : 40 ≤ L) : 100000 * (L * 201) ≤ 2 ^ (L - 1) := by
  induction L, h using Nat.le_induction with
  | base => norm_num
  | succ L h ih =>
    have : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- At most `b / 100000` sets of size `w` that separate any two elements of `Fin b`. -/
theorem exists_separating {b w : ℕ} (hb : 10 ^ 12 ≤ b) (hw : w ≤ b) (h1 : b ≤ 201 * w)
    (h2 : b ≤ 201 * (b - w)) :
    ∃ (m : ℕ) (W : Fin m → Finset (Fin b)), 100000 * m ≤ b ∧ (∀ c, (W c).card = w) ∧
      ∀ y y', (∀ c, y ∈ W c ↔ y' ∈ W c) → y = y' := by
  let L := Nat.log 2 b + 1
  have hL1 : b < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) b
  have hL2 : 2 ^ (L - 1) ≤ b := Nat.pow_log_le_self 2 (by omega)
  have hL : 40 ≤ L := by
    by_contra h
    have h3 : 2 ^ L ≤ 2 ^ 39 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 : ℕ) ^ 39 < 10 ^ 12 := by norm_num
    omega
  choose W hW hs using fun i : Fin L =>
    exists_separators hw h1 h2 (Finset.univ.filter fun y : Fin b => y.val.testBit i = true)
  refine ⟨L * 201, fun c => W (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2,
    (many_digits hL).trans hL2, fun c => hW _ _, fun y y' h => ?_⟩
  have h' : ∀ i j, y ∈ W i j ↔ y' ∈ W i j := fun i j => by
    simpa using h (finProdFinEquiv (i, j))
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < L
  · by_contra hne
    rcases Bool.eq_false_or_eq_true (y.val.testBit i) with e | e
    · have e' : y'.val.testBit i ≠ true := fun h => hne (e.trans h.symm)
      obtain ⟨j, k1, k2⟩ := hs ⟨i, hi⟩ y (by simpa using e) y' (by simpa using e')
      exact k2 ((h' _ _).1 k1)
    · have e' : y'.val.testBit i = true := by
        rcases Bool.eq_false_or_eq_true (y'.val.testBit i) with e' | e'
        · exact e'
        · exact absurd (e.trans e'.symm) hne
      obtain ⟨j, k1, k2⟩ := hs ⟨i, hi⟩ y' (by simpa using e') y (by simp [e])
      exact k2 ((h' _ _).2 k1)
  · have hp : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by have := y.2; omega),
      Nat.testBit_lt_two_pow (by have := y'.2; omega)]

/-! ## The enlarged graph -/

variable (G : BipGraph)

/-- `G` with `w` new vertices on the side `A`. The new vertex `z` is not adjacent to `y` exactly when
`z` is in `M y`. -/
abbrev enlarge (w : ℕ) (M : Fin G.b → Finset (Fin w)) : BipGraph :=
  ⟨G.a + w, G.b, Nat.add_pos_left G.a_pos w, G.b_pos,
    fun i y => Fin.addCases (motive := fun _ => Prop) (fun x => G.adj x y) (fun z => z ∉ M y) i⟩

variable {G} {w : ℕ} {M : Fin G.b → Finset (Fin w)}

theorem enlarge_old {x : Fin G.a} {y : Fin G.b} :
    (enlarge G w M).adj (Fin.castAdd w x) y ↔ G.adj x y := by
  simp

theorem enlarge_new {z : Fin w} {y : Fin G.b} :
    (enlarge G w M).adj (Fin.natAdd G.a z) y ↔ z ∉ M y := by
  simp

theorem deg_enlarge_old (x : Fin G.a) :
    (enlarge G w M).deg (Sum.inl (Fin.castAdd w x)) = G.deg (Sum.inl x) := by
  classical
  refine ((enlarge G w M).deg_inl' _).trans ((congrArg Finset.card ?_).trans (G.deg_inl' x).symm)
  ext y
  exact Finset.mem_filter.trans ((and_congr_right fun _ => enlarge_old).trans
    Finset.mem_filter.symm)

theorem deg_enlarge_new (z : Fin w) :
    (enlarge G w M).deg (Sum.inl (Fin.natAdd G.a z)) +
      (Finset.univ.filter fun y => z ∈ M y).card = G.b := by
  classical
  have h1 : (enlarge G w M).deg (Sum.inl (Fin.natAdd G.a z)) =
      (Finset.univ.filter fun y => ¬ z ∈ M y).card := by
    refine ((enlarge G w M).deg_inl' _).trans (congrArg Finset.card ?_)
    ext y
    exact Finset.mem_filter.trans ((and_congr_right fun _ => enlarge_new).trans
      (by simp))
  rw [h1, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

theorem deg_enlarge_right (y : Fin G.b) :
    (enlarge G w M).deg (Sum.inr y) + (M y).card = G.deg (Sum.inr y) + w := by
  classical
  have h1 : (enlarge G w M).deg (Sum.inr y) = G.deg (Sum.inr y) +
      (Finset.univ.filter fun z => ¬ z ∈ M y).card := by
    refine ((enlarge G w M).deg_inr' y).trans ?_
    rw [G.deg_inr', Finset.card_filter, Finset.card_filter, Finset.card_filter]
    refine (Fin.sum_univ_add _).trans (congrArg₂ _ ?_ ?_)
    · exact Finset.sum_congr rfl fun x _ => if_congr enlarge_old rfl rfl
    · exact Finset.sum_congr rfl fun x _ => if_congr enlarge_new rfl rfl
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
    fun z => z ∈ M y
  rw [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter] at h2
  omega

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
