/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularBridge
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCore

/-! # From a balanced colouring to a matching of the triples

In the reduction the degree is `k = 2 q³ + 6 q + 1`. With `n` vertices on each side, a balanced
colouring with `n - k + 1` colours then has to save `2 q³ + 6 q` classes. The weights of the vertices
of the core allow no more than this, and only if every vertex of positive weight lies in a square
class. This forces a matching of the triples. In the theorems below the number of colours is `m`, with
`n = m + 2 q³ + 6 q`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace Regular
variable {q R : ℕ} {mem : Tri q → Prop} {dg : Core q → ℕ}

/-- The weight of a vertex, zero outside the core. -/
def wt' {k : ℕ} : Vert (Core q) R k → ℕ
  | (c, none) => wt c
  | (_, some _) => 0

theorem sum_wt' {k : ℕ} : ∑ u : Vert (Core q) R k, wt' u = 4 * (q * q * q) + 12 * q := by
  rw [Fintype.sum_prod_type, ← sum_wt]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_option]
  simp [wt']

section
variable {m k : ℕ} {f : Bool → Vert (Core q) R k → Fin m}

theorem Balanced.rel (h : Balanced (Adj mem) dg f) (e : Bool) {u w : Vert (Core q) R k}
    (huw : f e u = f (!e) w) : Rel (Adj mem) dg u w := by
  cases e
  · exact h.1 u w huw
  · exact rel_symm adj_symm _ _ (h.1 w u huw.symm)

theorem Balanced.card_eq (h : Balanced (Adj mem) dg f) (e : Bool) (c : Fin m) :
    (Finset.univ.filter fun u => f e u = c).card =
      (Finset.univ.filter fun u => f (!e) u = c).card := by
  cases e
  · exact h.2 c
  · exact (h.2 c).symm

/-- Two vertices on each side in one class form a square of the core. -/
theorem Balanced.core (h : Balanced (Adj mem) dg f) (e : Bool) {u u' w w' : Vert (Core q) R k}
    {c : Fin m} (h1 : f e u = c) (h2 : f e u' = c) (h3 : f (!e) w = c) (h4 : f (!e) w' = c)
    (hu : u ≠ u') (hw : w ≠ w') : ∃ a a' b b' : Core q, u = (a, none) ∧ u' = (a', none) ∧
      w = (b, none) ∧ w' = (b', none) ∧ a ≠ a' ∧ b ≠ b' ∧ Adj mem a b ∧ Adj mem a b' ∧
        Adj mem a' b ∧ Adj mem a' b' := by
  have r1 := h.rel e (h1.trans h3.symm)
  have r2 := h.rel e (h1.trans h4.symm)
  have r3 := h.rel e (h2.trans h3.symm)
  have r4 := h.rel e (h2.trans h4.symm)
  obtain ⟨g1, g2, g3, g4⟩ := rel_square adj_symm hu hw r1 r2 r3 r4
  obtain ⟨a, _⟩ := u
  obtain ⟨a', _⟩ := u'
  obtain ⟨b, _⟩ := w
  obtain ⟨b', _⟩ := w'
  cases g1; cases g2; cases g3; cases g4
  exact ⟨a, a', b, b', rfl, rfl, rfl, rfl, fun h => hu (by rw [h]), fun h => hw (by rw [h]),
    r1, r2, r3, r4⟩

/-- The weight of a class on one side. -/
def classWt (f : Bool → Vert (Core q) R k → Fin m) (e : Bool) (c : Fin m) : ℕ :=
  ∑ u ∈ Finset.univ.filter fun u => f e u = c, wt' u

theorem Balanced.card_le_two (h : Balanced (Adj mem) dg f) (c : Fin m) :
    (Finset.univ.filter fun u => f false u = c).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨u, h1, u', h2, _, _, h3, _, _⟩ := Finset.two_lt_card.1 hc
  have hc' := hc
  rw [h.card_eq] at hc'
  obtain ⟨w, k1, w', k2, w'', k3, k4, k5, k6⟩ := Finset.two_lt_card.1 hc'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 k1 k2 k3
  obtain ⟨a, a', b, b', rfl, rfl, rfl, rfl, l1, l2, r1, r2, r3, r4⟩ :=
    h.core false h1 h2 k1 k2 h3 k4
  obtain ⟨_, _, _, b'', e1, e2, e3, rfl, -, l3, -, r5, -, r6⟩ := h.core false h1 h2 k1 k3 h3 k5
  cases e1; cases e2; cases e3
  exact no_third l1 l2 l3 (fun h => k6 (by rw [h])) r1 r2 r3 r4 r5 r6

theorem Balanced.weight (h : Balanced (Adj mem) dg f) (c : Fin m) :
    4 * ((Finset.univ.filter fun u => f false u = c).card : ℤ) - 4 ≤
      (classWt f false c + classWt f true c : ℕ) := by
  have h2 := h.card_le_two c
  by_cases h1 : (Finset.univ.filter fun u => f false u = c).card = 2
  · have h1' := h1
    rw [h.card_eq] at h1'
    obtain ⟨u, u', hu, e1⟩ := Finset.card_eq_two.1 h1
    obtain ⟨w, w', hw, e2⟩ := Finset.card_eq_two.1 h1'
    have m1 : u ∈ ({u, u'} : Finset _) := by simp
    have m2 : u' ∈ ({u, u'} : Finset _) := by simp
    have m3 : w ∈ ({w, w'} : Finset _) := by simp
    have m4 : w' ∈ ({w, w'} : Finset _) := by simp
    rw [← e1, Finset.mem_filter] at m1 m2
    rw [← e2, Finset.mem_filter] at m3 m4
    obtain ⟨a, a', b, b', rfl, rfl, rfl, rfl, l1, l2, r1, r2, r3, r4⟩ :=
      h.core false m1.2 m2.2 m3.2 m4.2 hu hw
    have := square_wt l1 l2 r1 r2 r3 r4
    have e3 : classWt f false c = wt a + wt a' := by
      unfold classWt; rw [e1, Finset.sum_pair hu]; rfl
    have e4 : classWt f true c = wt b + wt b' := by
      unfold classWt; rw [show (Finset.univ.filter fun u => f true u = c) = _ from e2,
        Finset.sum_pair hw]; rfl
    rw [h1, e3, e4]
    push_cast
    omega
  · omega

/-- With `m` colours and `m + 2 q³ + 6 q` vertices on each side, the inequality between the number of
the vertices and the weight of a class is an equality for every class. -/
theorem Balanced.tight (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) (c : Fin m) :
    4 * ((Finset.univ.filter fun u => f false u = c).card : ℤ) - 4 =
      (classWt f false c + classWt f true c : ℕ) := by
  have key : ∑ c, (4 * ((Finset.univ.filter fun u => f false u = c).card : ℤ) - 4) =
      ∑ c, ((classWt f false c + classWt f true c : ℕ) : ℤ) := by
    have e1 : ∑ c, ((Finset.univ.filter fun u => f false u = c).card) =
        Fintype.card (Vert (Core q) R k) :=
      (Finset.card_eq_sum_card_fiberwise (f := f false) (s := Finset.univ) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _).symm
    have e2 : ∀ e, ∑ c, classWt f e c = 4 * (q * q * q) + 12 * q := fun e => by
      rw [← sum_wt' (R := R) (k := k)]
      exact Finset.sum_fiberwise _ _ _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, e1,
      Finset.sum_add_distrib, e2, e2, hm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  exact (Finset.sum_eq_sum_iff_of_le fun c _ => h.weight c).1 key c (Finset.mem_univ c)

/-- Every vertex `a` of the core with positive weight lies in a square class, whose other vertex on
the same side is `a'`. -/
theorem Balanced.partner (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) (e : Bool)
    {a : Core q} (ha : 0 < wt a) : ∃ a' b b' : Core q, a' ≠ a ∧ b ≠ b' ∧ Adj mem a b ∧
      Adj mem a b' ∧ Adj mem a' b ∧ Adj mem a' b' ∧ f e (a', none) = f e (a, none) ∧
      f (!e) (b, none) = f e (a, none) ∧ f (!e) (b', none) = f e (a, none) ∧
      ∀ x, f e (x, none) = f e (a, none) → x = a ∨ x = a' := by
  have h2 := h.card_le_two (f e (a, none))
  have h3 := h.tight hm (f e (a, none))
  have h4 : 0 < classWt f e (f e (a, none)) :=
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.2 ⟨(a, none), by simp, ha⟩
  have h5 : (Finset.univ.filter fun u => f false u = f e (a, none)).card = 2 := by
    cases e <;> push_cast at h3 <;> omega
  have h6 : (Finset.univ.filter fun u => f e u = f e (a, none)).card = 2 := by
    cases e
    · exact h5
    · exact (h.card_eq true _).trans h5
  have h7 := h6
  rw [h.card_eq] at h7
  obtain ⟨u, u', hu, e1⟩ := Finset.card_eq_two.1 h6
  obtain ⟨w, w', hw, e2⟩ := Finset.card_eq_two.1 h7
  have m1 : ∀ v, f e v = f e (a, none) ↔ v = u ∨ v = u' := fun v => by
    have := congrArg (v ∈ ·) e1; simpa using this
  have m3 : ∀ v, f (!e) v = f e (a, none) ↔ v = w ∨ v = w' := fun v => by
    have := congrArg (v ∈ ·) e2; simpa using this
  obtain ⟨u'', hne, hall⟩ : ∃ u'', u'' ≠ (a, none) ∧
      ∀ v, f e v = f e (a, none) ↔ v = (a, none) ∨ v = u'' := by
    rcases (m1 (a, none)).1 rfl with r | r
    · exact ⟨u', r ▸ hu.symm, r ▸ m1⟩
    · exact ⟨u, r ▸ hu, fun v => (m1 v).trans (by rw [r, or_comm])⟩
  obtain ⟨a₀, a', b, b', e3, rfl, rfl, rfl, l1, l2, r1, r2, r3, r4⟩ :=
    h.core e rfl ((hall u'').2 (Or.inr rfl)) ((m3 w).2 (Or.inl rfl)) ((m3 w').2 (Or.inr rfl))
      hne.symm hw
  cases e3
  refine ⟨a', b, b', l1.symm, l2, r1, r2, r3, r4, (hall _).2 (Or.inr rfl), (m3 _).2 (Or.inl rfl),
    (m3 _).2 (Or.inr rfl), fun x hx => ?_⟩
  rcases (hall _).1 hx with r | r
  · exact Or.inl (congrArg Prod.fst r)
  · exact Or.inr (congrArg Prod.fst r)

/-- The triple `t` is given, and `s t i` and `v i x` have the same colour on the side `e`, where `x` is
its coordinate `i`. In the balanced colourings below the square of `t` and `i` is then a class. -/
def Used (mem : Tri q → Prop) (f : Bool → Vert (Core q) R k → Fin m) (e : Bool) (t : Tri q)
    (i : Fin 4) : Prop := mem t ∧ f e (.s t i, none) = f e (.v i (coord t i), none)

theorem Balanced.exists_used (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) (e : Bool) (i : Fin 4)
    (x : Fin q) : ∃ t, coord t i = x ∧ Used mem f e t i := by
  obtain ⟨a', b, b', h1, h2, r1, r2, r3, r4, h3, -⟩ := h.partner hm e (a := .v i x) (by simp [wt])
  obtain ⟨t, ht, rfl, rfl⟩ := square_v h1 h2 r1 r2 r3 r4
  exact ⟨t, rfl, ht, h3⟩

theorem Balanced.used_unique (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) (e : Bool) (i : Fin 4)
    {t t' : Tri q} (h1 : Used mem f e t i) (h2 : Used mem f e t' i) (h3 : coord t i = coord t' i) :
    t = t' := by
  obtain ⟨a', b, b', -, -, -, -, -, -, -, -, -, hall⟩ :=
    h.partner hm e (a := .v i (coord t i)) (by simp [wt])
  have k1 := (hall _ h1.2).resolve_left (by simp)
  have k2 := (hall (.s t' i) (by rw [h2.2, h3])).resolve_left (by simp)
  have := k1.trans k2.symm
  simp only [Core.s.injEq] at this
  exact this.1

theorem Balanced.used_step (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) {e : Bool} {t : Tri q}
    {i j : Fin 4} (h1 : Used mem f e t i) (hij : (i.val + j.val) % 2 = 1) :
    Used mem f (!e) t j := by
  obtain ⟨a', b, b', k1, k2, r1, r2, r3, r4, k3, k4, k5, -⟩ :=
    h.partner hm (!e) (a := .s t j) (by simp [wt])
  rcases square_s k1 k2 r1 r2 r3 r4 with ⟨-, rfl⟩ | ⟨-, l, l', rfl, rfl, k6, k7⟩
  · exact ⟨h1.1, k3.symm⟩
  · exfalso
    rw [Bool.not_not] at k4 k5
    have hl : l ≠ l' := fun h => k2 (by rw [h])
    obtain ⟨a'', _, _, -, -, -, -, -, -, -, -, -, hall⟩ :=
      h.partner hm e (a := .s t i) (by simp [wt])
    have k8 := (hall _ h1.2.symm).resolve_left (by simp)
    have key : ∀ l'' : Fin 4, f e (.s t l'', none) = f e (.s t i, none) → l'' = i := by
      intro l'' h
      rcases hall _ h with h | h
      · simpa using h
      · rw [← k8] at h; cases h
    have : l = i ∨ l' = i := by omega
    rcases this with rfl | rfl
    · exact hl (key l' (k5.trans k4.symm)).symm
    · exact hl (key l (k4.trans k5.symm))

/-- A balanced colouring with `m` colours, for `m + 2 q³ + 6 q` vertices on each side, gives a matching
of the triples. -/
theorem Balanced.exists_matching (h : Balanced (Adj mem) dg f)
    (hm : Fintype.card (Vert (Core q) R k) = m + (2 * (q * q * q) + 6 * q)) :
    ∃ M : Finset (Tri q), M.card = q ∧ (∀ t ∈ M, mem t) ∧ ∀ t ∈ M, ∀ u ∈ M, t ≠ u →
      t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2 := by
  classical
  -- the side of `s t i` in the squares of the same component as `s t 0` on the side `A`
  have h0 : ∀ t, Used mem f false t 0 → Used mem f true t 1 ∧ Used mem f false t 2 := fun t ht =>
    ⟨h.used_step hm ht (by decide), h.used_step hm (h.used_step hm ht (j := 1) (by decide))
      (by decide)⟩
  let M : Finset (Tri q) := Finset.univ.filter fun t => Used mem f false t 0
  have hM : ∀ t, t ∈ M ↔ Used mem f false t 0 := fun t => by simp [M]
  have u0 : ∀ t ∈ M, ∀ u ∈ M, t.1 = u.1 → t = u := fun t ht u hu htu =>
    h.used_unique hm false 0 ((hM t).1 ht) ((hM u).1 hu) htu
  refine ⟨M, ?_, fun t ht => ((hM t).1 ht).1, fun t ht u hu hne => ⟨fun h' => hne (u0 t ht u hu h'),
    fun h' => hne ?_, fun h' => hne ?_⟩⟩
  · rw [← Finset.card_image_of_injOn fun t ht u hu htu => u0 t ht u hu htu]
    rw [show M.image (fun t => t.1) = Finset.univ from ?_, Finset.card_univ, Fintype.card_fin]
    refine Finset.eq_univ_iff_forall.2 fun x => ?_
    obtain ⟨t, h1, h2⟩ := h.exists_used hm false 0 x
    exact Finset.mem_image.2 ⟨t, (hM t).2 h2, h1⟩
  · exact h.used_unique hm true 1 (h0 t ((hM t).1 ht)).1 (h0 u ((hM u).1 hu)).1 h'
  · exact h.used_unique hm false 2 (h0 t ((hM t).1 ht)).2 (h0 u ((hM u).1 hu)).2 h'

end

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
