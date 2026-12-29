/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Defs
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Toolkit.Arith

/-! # Three-dimensional matching is in NP

A certificate is the `q × q × q` table of a set of triples. The verifier looks for a chosen triple
in every row `x`, and compares all pairs of chosen triples.

The reader of `pairCode` is adapted from the package `TwoSidesColouringNumbersDeepen3` by the same
author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

/-! ## Reading a pair -/

/-- One step of the reader of `pairCode`. The state holds: whether the first word is complete,
whether the next bit belongs to the first word, and the two words read so far, reversed. -/
def unpairStep (s : (Bool × Bool) × List Bool × List Bool) (b : Bool) :
    (Bool × Bool) × List Bool × List Bool :=
  if s.1.1 = true then ((true, false), s.2.1, b :: s.2.2)
  else if s.1.2 = true then ((false, false), b :: s.2.1, s.2.2)
  else if b = true then ((false, true), s.2.1, s.2.2)
  else ((true, false), s.2.1, s.2.2)

/-- The reader run on a bit string. -/
def unpairRun (z : List Bool) : (Bool × Bool) × List Bool × List Bool :=
  z.foldl unpairStep ((false, false), [], [])

/-- Reads the two parts of `pairCode`. -/
def unpair (z : List Bool) : List Bool × List Bool :=
  ((unpairRun z).2.1.reverse, (unpairRun z).2.2.reverse)

theorem foldl_unpairStep_marked (x r acc : List Bool) :
    ((x.flatMap fun b => [true, b]) ++ r).foldl unpairStep ((false, false), acc, []) =
      r.foldl unpairStep ((false, false), x.reverse ++ acc, []) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    have h : ((List.flatMap (fun b => [true, b]) (b :: x)) ++ r).foldl unpairStep
        ((false, false), acc, []) =
        ((x.flatMap fun b => [true, b]) ++ r).foldl unpairStep
          ((false, false), b :: acc, []) := rfl
    rw [h, ih]
    simp

theorem foldl_unpairStep_rest (c x acc : List Bool) :
    c.foldl unpairStep ((true, false), x, acc) = ((true, false), x, c.reverse ++ acc) := by
  induction c generalizing acc with
  | nil => rfl
  | cons b c ih =>
    rw [List.foldl_cons, show unpairStep ((true, false), x, acc) b =
      ((true, false), x, b :: acc) from rfl, ih]
    simp

theorem unpair_pairCode (x c : List Bool) : unpair (pairCode x c) = (x, c) := by
  have h : unpairRun (pairCode x c) = ((true, false), x.reverse, c.reverse) := by
    rw [unpairRun, pairCode, foldl_unpairStep_marked, List.foldl_cons,
      show unpairStep ((false, false), x.reverse ++ [], []) false =
        ((true, false), x.reverse ++ [], []) from rfl, foldl_unpairStep_rest]
    simp
  rw [unpair, h]
  simp

@[fun_prop]
theorem polyTime_unpairRun : PolyTime unpairRun :=
  PolyTime.foldl (l := fun z : List Bool => z) (i := fun _ => ((false, false), [], []))
    (g := fun _ s b => unpairStep s b)
    (by unfold unpairStep; with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop) 20
    fun a s x => by
      have hb : ∀ b : Bool, size b = 5 := fun b => by cases b <;> rfl
      obtain ⟨⟨a1, a2⟩, l1, l2⟩ := s
      unfold unpairStep
      simp only [Polynomial.eval_ofNat]
      split_ifs <;> simp only [size_pair, size_cons, hb] <;> omega

@[fun_prop]
theorem polyTime_unpair : PolyTime unpair := by
  unfold unpair; with_reducible_and_instances fun_prop

/-! ## Reading a unary number and a table -/

/-- Number of leading `true` symbols. -/
def lead (z : List Bool) : ℕ := z.foldr (fun b n => if b = true then n + 1 else 0) 0

@[fun_prop]
theorem polyTime_lead : PolyTime lead :=
  PolyTime.foldr (l := fun z : List Bool => z) (i := fun _ => 0)
    (g := fun _ b n => if b = true then n + 1 else 0) (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) 13 fun a x s => by
      have h := size_add_le s 1
      have h1 : size (1 : ℕ) = 7 := by rw [size_nat]; simp
      have h0 : size (0 : ℕ) = 1 := by rw [size_nat]; simp
      simp only [Polynomial.eval_ofNat]
      split_ifs <;> omega

theorem lead_replicate (k : ℕ) (r : List Bool) :
    lead (List.replicate k true ++ false :: r) = k := by
  induction k with
  | zero => simp [lead]
  | succ k ih => simpa [lead, List.replicate_succ] using ih

theorem flatMap_rows {ι β : Type*} {n : ℕ} (r : ι → List β) (hr : ∀ i, (r i).length = n)
    (l : List ι) : ∀ i (hi : i < l.length), ∀ j < n,
      (l.flatMap r)[i * n + j]? = (r l[i])[j]? := by
  induction l with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a l ih =>
    intro i hi j hj
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hr]; omega)]
      simp
    | succ i =>
      have e : (i + 1) * n + j = n + (i * n + j) := by rw [Nat.succ_mul]; omega
      rw [List.getElem?_append_right (by rw [hr]; omega), hr, e, Nat.add_sub_cancel_left,
        ih i (by simpa using hi) j hj]
      rfl

theorem length_flatMap_const {ι β : Type*} {n : ℕ} (r : ι → List β) (hr : ∀ i, (r i).length = n)
    (l : List ι) : (l.flatMap r).length = l.length * n := by
  simp [List.length_flatMap, hr]

/-- The table of a set of triples, row by row. -/
def cube (q : ℕ) (p : Fin q → Fin q → Fin q → Bool) : List Bool :=
  (List.finRange q).flatMap fun x => (List.finRange q).flatMap fun y =>
    (List.finRange q).map fun z => p x y z

theorem length_cube (q : ℕ) (p : Fin q → Fin q → Fin q → Bool) :
    (cube q p).length = q * (q * q) := by
  rw [cube, length_flatMap_const (n := q * q) _ fun x => by
    rw [length_flatMap_const (n := q) _ fun y => by simp]; simp]
  simp

theorem getElem?_cube (q : ℕ) (p : Fin q → Fin q → Fin q → Bool) (x y z : Fin q) :
    (cube q p)[x.val * (q * q) + (y.val * q + z.val)]? = some (p x y z) := by
  have hyz : y.val * q + z.val < q * q := by
    have : (y.val + 1) * q ≤ q * q := Nat.mul_le_mul_right _ y.2
    rw [Nat.succ_mul] at this
    omega
  rw [cube, flatMap_rows (n := q * q) _ (fun x => by
      rw [length_flatMap_const (n := q) _ fun y => by simp]; simp) _ x (by simp) _ hyz,
    flatMap_rows (n := q) _ (fun y => by simp) _ y (by simp) _ z.2]
  simp

/-- The entry `(x, y, z)` of a `q × q × q` table. -/
def entry3 (q : ℕ) (t : List Bool) (x y z : ℕ) : Bool :=
  t.getD (x * (q * q) + (y * q + z)) false

theorem entry3_cube (q : ℕ) (p : Fin q → Fin q → Fin q → Bool) (x y z : Fin q) :
    entry3 q (cube q p) x y z = p x y z := by
  rw [entry3, List.getD_eq_getElem?_getD, getElem?_cube]; rfl

/-! ## The verifier -/

/-- The table of the instance with bit string `w`. -/
def table (w : List Bool) : List Bool := w.drop (lead w + 1)

/-- The triple `(x, y, z)` is given in the instance `w` and chosen in the certificate `c`. -/
def chosen (w c : List Bool) (x y z : ℕ) : Bool :=
  entry3 (lead w) (table w) x y z && entry3 (lead w) c x y z

/-- The numbers below `q`, for the instance `w`. -/
def idx (w : List Bool) : List ℕ := List.range (min (lead w) w.length)

/-- The verifier on the bit string of an instance and a certificate. -/
def check3 (w c : List Bool) : Bool :=
  ((idx w).all fun x => (idx w).any fun y => (idx w).any fun z => chosen w c x y z) &&
  ((idx w).all fun x => (idx w).all fun y => (idx w).all fun z =>
    (idx w).all fun x' => (idx w).all fun y' => (idx w).all fun z' =>
      !(chosen w c x y z) || (!(chosen w c x' y' z') ||
        ((!decide (x = x') && (!decide (y = y') && !decide (z = z'))) ||
          (decide (x = x') && (decide (y = y') && decide (z = z'))))))

@[fun_prop]
theorem polyTime_idx : PolyTime idx :=
  PolyTime.range (u := fun w : List Bool => Unary.mk (min (lead w) w.length))
    (PolyTime.mk_min polyTime_lead (PolyTime.mk_length PolyTime.id'))

theorem polyTime_check3 : PolyTime fun z : List Bool => check3 (unpair z).1 (unpair z).2 := by
  have hr : PolyTime fun z : List Bool => idx (unpair z).1 := by
    with_reducible_and_instances fun_prop
  unfold check3 chosen entry3 table
  refine PolyTime.and ?_ ?_
  · refine PolyTime.all hr (PolyTime.any (hr.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.any (hr.comp' (by with_reducible_and_instances fun_prop)) ?_))
    with_reducible_and_instances fun_prop
  · refine PolyTime.all hr (PolyTime.all (hr.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hr.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hr.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hr.comp' (by with_reducible_and_instances fun_prop))
      (PolyTime.all (hr.comp' (by with_reducible_and_instances fun_prop)) ?_)))))
    with_reducible_and_instances fun_prop

namespace TripleSystem
variable (S : TripleSystem)

open Classical in
theorem encode_eq : S.encode =
    List.replicate S.q true ++ false :: cube S.q fun x y z => decide (S.mem x y z) := rfl

theorem lead_encode : lead S.encode = S.q := lead_replicate _ _

theorem length_encode : S.encode.length = S.q + 1 + S.q * (S.q * S.q) := by
  rw [encode_eq, List.length_append, List.length_replicate, List.length_cons, length_cube]
  omega

theorem idx_encode : idx S.encode = List.range S.q := by
  rw [idx, lead_encode, length_encode]
  congr 1
  omega

open Classical in
theorem table_encode : table S.encode = cube S.q fun x y z => decide (S.mem x y z) := by
  rw [table, lead_encode, encode_eq]
  rw [show List.replicate S.q true ++ false :: cube S.q (fun x y z => decide (S.mem x y z)) =
    (List.replicate S.q true ++ [false]) ++ cube S.q fun x y z => decide (S.mem x y z) by simp]
  exact List.drop_left' (by simp)

theorem chosen_encode (c : List Bool) (x y z : Fin S.q) : chosen S.encode c x y z = true ↔
    S.mem x y z ∧ entry3 S.q c x y z = true := by
  classical
  rw [chosen, lead_encode, table_encode, entry3_cube]
  simp

theorem check3_encode (c : List Bool) : check3 S.encode c = true ↔
    (∀ x : Fin S.q, ∃ y z : Fin S.q, S.mem x y z ∧ entry3 S.q c x y z = true) ∧
    ∀ x y z x' y' z' : Fin S.q, S.mem x y z ∧ entry3 S.q c x y z = true →
      S.mem x' y' z' ∧ entry3 S.q c x' y' z' = true →
      (x ≠ x' ∧ y ≠ y' ∧ z ≠ z') ∨ (x = x' ∧ y = y' ∧ z = z') := by
  simp only [check3, idx_encode, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x y z x' y' z' h h' => ?_⟩
    · obtain ⟨y, hy, z, hz, h⟩ := h1 x x.2
      exact ⟨⟨y, hy⟩, ⟨z, hz⟩, (S.chosen_encode c x ⟨y, hy⟩ ⟨z, hz⟩).1 h⟩
    · have := h2 x x.2 y y.2 z z.2 x' x'.2 y' y'.2 z' z'.2
      rw [(S.chosen_encode c x y z).2 h, (S.chosen_encode c x' y' z').2 h'] at this
      simpa [Fin.ext_iff] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx y hy z hz x' hx' y' hy' z' hz' => ?_⟩
    · obtain ⟨y, z, h⟩ := h1 ⟨x, hx⟩
      exact ⟨y, y.2, z, z.2, (S.chosen_encode c ⟨x, hx⟩ y z).2 h⟩
    · by_cases h : chosen S.encode c x y z = true
      · by_cases h' : chosen S.encode c x' y' z' = true
        · have := h2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ ⟨z', hz'⟩
            ((S.chosen_encode c ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).1 h)
            ((S.chosen_encode c ⟨x', hx'⟩ ⟨y', hy'⟩ ⟨z', hz'⟩).1 h')
          right; right
          simpa [Fin.ext_iff] using this
        · right; left; simpa using h'
      · left; simpa using h

/-- Three-dimensional matching is in NP. -/
theorem inNP_hasMatching : InNP TripleSystem.encode TripleSystem.HasMatching := by
  classical
  refine ⟨.X, fun a => check3 (unpair (pairCode a.1.encode a.2)).1
    (unpair (pairCode a.1.encode a.2)).2, ?_, fun S => ?_⟩
  · exact PolyTime.computable (fun z => [check3 (unpair z).1 (unpair z).2])
      ((polyTime_check3.cons (PolyTime.const' [])).comp' PolyTime.val') fun a => rfl
  · simp only [unpair_pairCode, check3_encode]
    constructor
    · rintro ⟨M, hM, hmem, hdis⟩
      have hinj : Set.InjOn Prod.fst (M : Set (Fin S.q × Fin S.q × Fin S.q)) := by
        intro t ht u hu h
        by_contra hne
        exact (hdis t ht u hu hne).1 h
      have hall : M.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hM, Fintype.card_fin])
      refine ⟨cube S.q fun x y z => decide ((x, y, z) ∈ M), ?_, fun x => ?_,
        fun x y z x' y' z' h h' => ?_⟩
      · rw [length_cube, length_encode, Polynomial.eval_X]; omega
      · have hx : x ∈ M.image Prod.fst := hall ▸ Finset.mem_univ x
        obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨y, z, hmem _ ht, by rw [entry3_cube]; simpa using ht⟩
      · rw [entry3_cube, decide_eq_true_eq] at h h'
        by_cases he : ((x, y, z) : Fin S.q × Fin S.q × Fin S.q) = (x', y', z')
        · right; simpa using he
        · left; exact hdis _ h.2 _ h'.2 he
    · rintro ⟨c, -, h1, h2⟩
      choose y z h using h1
      have hi : Injective fun x => (x, y x, z x) := fun x x' he => congrArg Prod.fst he
      refine ⟨Finset.univ.image fun x => (x, y x, z x), ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
        rintro t x rfl
        exact (h x).1
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
        rintro t x rfl u x' rfl hne
        rcases h2 _ _ _ _ _ _ (h x) (h x') with h3 | h3
        · exact h3
        · exact absurd (by rw [h3.1]) hne

end TripleSystem

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
