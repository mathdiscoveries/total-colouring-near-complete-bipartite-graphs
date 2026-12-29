/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Toolkit.Feasible
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Polynomial-time arithmetic

Binary subtraction, comparison, multiplication and division of natural numbers.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

/-! ## Natural numbers -/

/-- One step of the full subtractor: minuend, subtrahend, borrow, digits so far. -/
def subStep (s : ℕ × ℕ × Bool × List Bool) : ℕ × ℕ × Bool × List Bool :=
  (s.1.div2, s.2.1.div2,
    ((s.2.1.bodd && s.2.2.1) || (!s.1.bodd && (s.2.1.bodd || s.2.2.1))),
    Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1 :: s.2.2.2)

theorem subStep_total (s : ℕ × ℕ × Bool × List Bool) :
    (s.1 : ℤ) - s.2.1 - s.2.2.1.toNat =
      2 * ((subStep s).1 - (subStep s).2.1 - (subStep s).2.2.1.toNat) +
        (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1).toNat := by
  obtain ⟨x, y, c, l⟩ := s
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  simp only [subStep]
  revert hx hy
  cases x.bodd <;> cases y.bodd <;> cases c <;> simp <;> omega

theorem foldl_subStep_le {β : Type*} (w : List β) : ∀ s : ℕ × ℕ × Bool × List Bool,
    s.1 < 2 ^ w.length → s.2.1 < 2 ^ w.length →
    ((w.foldl (fun s _ => subStep s) s).2.2.1 = false ↔ s.2.1 + s.2.2.1.toNat ≤ s.1) := by
  induction w with
  | nil =>
    rintro ⟨x, y, c, l⟩ h1 h2
    simp at h1 h2
    cases c <;> simp [h1, h2]
  | cons a w ih =>
    intro s h1 h2
    have ht := subStep_total s
    have hd := Bool.toNat_le (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1)
    rw [List.length_cons, pow_succ] at h1 h2
    rw [List.foldl_cons, ih (subStep s) (by simp only [subStep, Nat.div2_val]; omega)
      (by simp only [subStep, Nat.div2_val]; omega)]
    omega

theorem foldl_subStep_val {β : Type*} (w : List β) : ∀ s : ℕ × ℕ × Bool × List Bool,
    s.1 < 2 ^ w.length → s.2.1 + s.2.2.1.toNat ≤ s.1 →
    (w.foldl (fun s _ => subStep s) s).2.2.2.foldl (fun n b => Nat.bit b n) 0 =
      s.2.2.2.foldl (fun n b => Nat.bit b n) (s.1 - (s.2.1 + s.2.2.1.toNat)) := by
  induction w with
  | nil => intro s h1 h2; simp at h1; simp [h1]
  | cons a w ih =>
    intro s h1 h2
    have ht := subStep_total s
    have hd := Bool.toNat_le (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1)
    rw [List.length_cons, pow_succ] at h1
    rw [List.foldl_cons, ih (subStep s) (by simp only [subStep, Nat.div2_val]; omega) (by omega)]
    change List.foldl _ (Nat.bit (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1) _) _ = _
    congr 1
    rw [Nat.bit_val]
    omega

theorem lt_two_pow_digits (m n : ℕ) (h : m ≤ n) (w : List Bool) :
    m < 2 ^ (w ++ n.bits).length := by
  rw [List.length_append, Nat.size_eq_bits_len]
  exact (h.trans_lt n.lt_size_self).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

/-- One step of long division by `d`; the new digit is `b`. -/
def divStep (d : ℕ) (b : Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if d ≤ Nat.bit b s.2 then (Nat.bit true s.1, Nat.bit b s.2 - d)
  else (Nat.bit false s.1, Nat.bit b s.2)

theorem foldr_divStep {d : ℕ} (hd : 0 < d) (n : ℕ) :
    n.bits.foldr (divStep d) (0, 0) = (n / d, n % d) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.mod_lt n hd
    generalize n / d = q at *
    generalize n % d = r at *
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    have key : ∀ q' r', d * q' + r' = Nat.bit b n → r' < d →
        (q', r') = (Nat.bit b n / d, Nat.bit b n % d) := by
      intro q' r' h h'
      rw [← h, Nat.mul_add_div hd, Nat.div_eq_of_lt h', Nat.mul_add_mod, Nat.mod_eq_of_lt h']
      rfl
    unfold divStep
    simp only [Nat.bit_val] at *
    split_ifs with h
    · refine key _ _ ?_ ?_
      · simp only [Bool.toNat_true, mul_add, mul_one]
        rw [show d * (2 * q) = 2 * (d * q) by ring]; omega
      · omega
    · refine key _ _ ?_ ?_
      · simp only [Bool.toNat_false, add_zero]
        rw [show d * (2 * q) = 2 * (d * q) by ring]; omega
      · omega

namespace PolyTime
variable {α β γ : Type*} [Enc α] [Enc β] [Enc γ]

/-- The subtractor run on two functions. -/
theorem subFold {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a =>
    ((g a).bits ++ (f a).bits).foldl (fun s _ => subStep s) (f a, g a, false, []) :=
  foldl (g := fun (_ : α) s (_ : Bool) => subStep s)
    (by unfold subStep; with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop) 6 fun a s x => by
      have h1 := size_div2_le s.1
      have h2 := size_div2_le s.2.1
      simp [subStep, size_prod s, size_prod s.2, size_prod s.2.2]; omega

@[fun_prop]
theorem decide_le {f g : α → ℕ} {_ : ∀ a, Decidable (f a ≤ g a)} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => decide (f a ≤ g a) :=
  (subFold hg hf).snd.snd.fst.not.congr fun a => by
    have h := foldl_subStep_le ((f a).bits ++ (g a).bits) (g a, f a, false, [])
      (lt_two_pow_digits _ _ le_rfl _) (by
        have := lt_two_pow_digits (f a) (f a) le_rfl (g a).bits
        rwa [List.length_append, add_comm, ← List.length_append] at this)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', h]
    simp

@[fun_prop]
theorem decide_lt {f g : α → ℕ} {_ : ∀ a, Decidable (f a < g a)} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => decide (f a < g a) :=
  decide_congr (p := fun a => ¬ g a ≤ f a) (decide_le hg hf).decide_not fun a => by omega

@[fun_prop]
theorem sub {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a - g a := by
  refine (branch (p := fun a => g a ≤ f a)
      (by with_reducible_and_instances fun_prop) (subFold hf hg).snd.snd.snd.ofDigits'
    (const' 0)).congr fun a => ?_
  split_ifs with h
  · rw [ofDigits, foldl_subStep_val _ _ (lt_two_pow_digits _ _ le_rfl _) (by simpa using h)]
    simp
  · omega

@[fun_prop]
theorem nat_max {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => max (f a) (g a) :=
  (branch (p := fun a => f a ≤ g a)
      (by with_reducible_and_instances fun_prop) hg hf).congr fun a => max_def _ _

@[fun_prop]
theorem nat_min {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => min (f a) (g a) :=
  (branch (p := fun a => f a ≤ g a)
      (by with_reducible_and_instances fun_prop) hf hg).congr fun a => min_def _ _

@[fun_prop]
theorem mul {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a * g a := by
  obtain ⟨q, hq⟩ := hg.size_le
  refine (foldr (g := fun a b n => Nat.bit false n + if b = true then g a else 0)
    (i := fun _ => 0)
        (by with_reducible_and_instances fun_prop) hf.bits (const' 0) (q + 7)
        fun a x s => ?_).congr fun a => ?_
  · have h1 := size_bit_le false s
    have h2 := size_add_le (Nat.bit false s) (if x = true then g a else 0)
    have h3 := hq a
    have h4 : q.eval (size a) ≤ q.eval (size a + size x) := eval_le (by omega)
    have h5 : size (0 : ℕ) = 1 := rfl
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
    split_ifs at h2 ⊢ <;> omega
  · generalize f a = n
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn, List.foldr_cons, ← ih]
      cases b <;> simp [Nat.bit_val] <;> ring

/-- Quotient and remainder. -/
theorem divMod {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a / g a, f a % g a) := by
  have h : PolyTime fun a => (f a).bits.foldr (divStep (g a)) (0, 0) :=
    foldr (by unfold divStep; with_reducible_and_instances fun_prop) hf.bits (const' (0, 0)) 12
      fun a x s => by
      have h1 := size_bit_le true s.1
      have h2 := size_bit_le false s.1
      have h3 := size_bit_le x s.2
      have h4 := size_nat_mono (Nat.sub_le (Nat.bit x s.2) (g a))
      unfold divStep
      rw [size_prod s]
      split_ifs <;> simp only [size_pair, Polynomial.eval_ofNat] <;> omega
  refine (branch (p := fun a => g a = 0) (f := fun a => (0, f a))
      (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
    h).congr fun a => ?_
  split_ifs with h0
  · simp [h0]
  · rw [foldr_divStep (Nat.pos_of_ne_zero h0)]

@[fun_prop]
theorem div {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a / g a :=
  (divMod hf hg).fst

@[fun_prop]
theorem mod {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a % g a :=
  (divMod hf hg).snd

end PolyTime
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
