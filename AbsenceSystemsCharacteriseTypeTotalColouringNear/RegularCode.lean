/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GraphCode
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularBridge
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.RegularCore

/-! # Codes for the vertices of the regular graph

The vertices are written as tuples of natural numbers. The list of all of them and the adjacency
between two of them are computed in polynomial time from the bit string of a set of triples. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

namespace Regular

/-- Codes of vertices of the core: the kind, a triple of numbers, and two more numbers. -/
abbrev CoreCode : Type := ℕ × (ℕ × ℕ × ℕ) × ℕ × ℕ

/-- Codes of vertices: a code for the core, and the position in a copy if there is one. -/
abbrev Code : Type := CoreCode × Option (ℕ × ℕ × ℕ)

variable {q : ℕ}

/-- The numbers in a triple. -/
def triCode (t : Tri q) : ℕ × ℕ × ℕ := (t.1.val, t.2.1.val, t.2.2.val)

theorem triCode_inj {t t' : Tri q} : triCode t = triCode t' ↔ t = t' := by
  simp [triCode, Prod.ext_iff, Fin.ext_iff]

/-- The code of a vertex of the core. -/
def coreCode : Core q → CoreCode
  | .s t i => (0, triCode t, i.val, 0)
  | .v i x => (1, (x.val, 0, 0), i.val, 0)
  | .p t i b => (2, triCode t, i.val, b.val)
  | .d => (3, (0, 0, 0), 0, 0)

theorem coreCode_injective : Injective (coreCode (q := q)) := by
  intro c c' h
  cases c <;> cases c' <;> simp [coreCode, triCode_inj, Fin.val_inj] at h ⊢ <;>
    first | exact h | exact h.symm

/-- The code of a vertex. -/
def vertCode {R k : ℕ} : Vert (Core q) R k → Code
  | (c, none) => (coreCode c, none)
  | (c, some (j, X, Y)) => (coreCode c, some (j.val, X.val, Y.val))

theorem vertCode_injective {R k : ℕ} : Injective (vertCode (q := q) (R := R) (k := k)) := by
  rintro ⟨c, _ | ⟨j, X, Y⟩⟩ ⟨c', _ | ⟨j', X', Y'⟩⟩ h <;>
    simp only [vertCode, Prod.mk.injEq, coreCode_injective.eq_iff, Option.some.injEq, reduceCtorEq,
      and_false, and_true, Fin.val_inj] at h ⊢
  · exact h
  · exact h

/-! ## Lists of all codes -/

/-- All triples of numbers below `q`. -/
def tris (q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range q).flatMap fun x => (List.range q).flatMap fun y => (List.range q).map fun z =>
    (x, y, z)

/-- All codes of vertices of the core. -/
def coreList (q : ℕ) : List CoreCode :=
  ((tris q).flatMap fun t => (List.range 4).map fun i => (0, t, i, 0)) ++
    (((List.range 4).flatMap fun i => (List.range q).map fun x => (1, (x, 0, 0), i, 0)) ++
      (((tris q).flatMap fun t => (List.range 4).flatMap fun i => (List.range 2).map fun b =>
        (2, t, i, b)) ++ [(3, (0, 0, 0), 0, 0)]))

/-- All codes of vertices. -/
def vertList (q R k : ℕ) : List Code :=
  (coreList q).flatMap fun c => (c, none) :: (List.range R).flatMap fun j =>
    (List.range k).flatMap fun X => (List.range (k * k)).map fun Y => (c, some (j, X, Y))

theorem length_flatMap_eq {ι β : Type*} (n : ℕ) (r : ι → List β) (hr : ∀ i, (r i).length = n)
    (l : List ι) : (l.flatMap r).length = l.length * n := length_flatMap_const r hr l

theorem length_tris : (tris q).length = q * (q * q) := by
  rw [tris, length_flatMap_eq (q * q) _ fun x => by
    rw [length_flatMap_eq q _ fun y => by simp]; simp]
  simp

theorem length_coreList : (coreList q).length = Fintype.card (Core q) := by
  rw [card_core, coreList]
  simp only [List.length_append]
  rw [length_flatMap_eq 4 _ fun t => by simp, length_flatMap_eq q _ fun t => by simp,
    length_flatMap_eq 8 _ fun t => by rw [length_flatMap_eq 2 _ fun i => by simp]; simp,
    length_tris]
  simp only [List.length_range, List.length_singleton]
  ring

theorem length_vertList (R k : ℕ) : (vertList q R k).length = Fintype.card (Vert (Core q) R k) := by
  rw [vertList, length_flatMap_eq (R * (k * (k * k)) + 1) _ fun c => by
    rw [List.length_cons, length_flatMap_eq (k * (k * k)) _ fun j => by
      rw [length_flatMap_eq (k * k) _ fun X => by simp]; simp]; simp, length_coreList]
  simp

theorem mem_tris (t : ℕ × ℕ × ℕ) : t ∈ tris q ↔ ∃ t' : Tri q, triCode t' = t := by
  obtain ⟨x, y, z⟩ := t
  simp only [tris, List.mem_flatMap, List.mem_map, List.mem_range, triCode, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx, y', hy, z', hz, rfl, rfl, rfl⟩
    exact ⟨(⟨x', hx⟩, ⟨y', hy⟩, ⟨z', hz⟩), rfl, rfl, rfl⟩
  · rintro ⟨⟨x', y', z'⟩, rfl, rfl, rfl⟩
    exact ⟨x', x'.2, y', y'.2, z', z'.2, rfl, rfl, rfl⟩

theorem mem_coreList (w : CoreCode) : w ∈ coreList q ↔ ∃ c : Core q, coreCode c = w := by
  simp only [coreList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton, mem_tris]
  constructor
  · rintro (⟨_, ⟨t, rfl⟩, i, hi, rfl⟩ | ⟨i, hi, x, hx, rfl⟩ | ⟨_, ⟨t, rfl⟩, i, hi, b, hb, rfl⟩ | rfl)
    · exact ⟨.s t ⟨i, hi⟩, rfl⟩
    · exact ⟨.v ⟨i, hi⟩ ⟨x, hx⟩, rfl⟩
    · exact ⟨.p t ⟨i, hi⟩ ⟨b, hb⟩, rfl⟩
    · exact ⟨.d, rfl⟩
  · rintro ⟨t | _ | t | _, rfl⟩
    · exact Or.inl ⟨_, ⟨t, rfl⟩, _, Fin.is_lt _, rfl⟩
    · exact Or.inr (Or.inl ⟨_, Fin.is_lt _, _, Fin.is_lt _, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨t, rfl⟩, _, Fin.is_lt _, _, Fin.is_lt _, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem mem_vertList {R k : ℕ} (u : Vert (Core q) R k) : vertCode u ∈ vertList q R k := by
  obtain ⟨c, _ | ⟨j, X, Y⟩⟩ := u
  · exact List.mem_flatMap.2 ⟨coreCode c, (mem_coreList _).2 ⟨c, rfl⟩, List.mem_cons_self⟩
  · refine List.mem_flatMap.2 ⟨coreCode c, (mem_coreList _).2 ⟨c, rfl⟩, List.mem_cons_of_mem _ ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨j, j.2, X, X.2, Y, Y.2, rfl⟩

theorem nodup_coreList : (coreList q).Nodup := by
  have h : (coreList q).toFinset = Finset.univ.image (coreCode (q := q)) := by
    ext w
    simp [mem_coreList]
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup, Multiset.coe_card,
    length_coreList]
  exact (congrArg Finset.card h).trans (Finset.card_image_of_injective _ coreCode_injective)

/-- The vertices numbered by their positions in the list. -/
theorem exists_index {Ω W : Type} [Fintype Ω] [DecidableEq W] (L : List W) (code : Ω → W)
    (hc : Injective code) (hm : ∀ u, code u ∈ L) (hl : L.length = Fintype.card Ω) :
    ∃ e : Ω ≃ Fin L.length, ∀ u, L[e u] = code u := by
  let g : Ω → Fin L.length := fun u => ⟨L.idxOf (code u), List.idxOf_lt_length_iff.2 (hm u)⟩
  have hg : ∀ u, L[g u] = code u := fun u => List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hm u))
  have hi : Injective g := fun u u' h => hc (by rw [← hg, ← hg, h])
  exact ⟨Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hi, by rw [Fintype.card_fin, hl]⟩), hg⟩

/-! ## The adjacency on codes -/

/-- The coordinate `i` of a triple of numbers. -/
def coordCode (t : ℕ × ℕ × ℕ) (i : ℕ) : ℕ := if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

theorem coordCode_eq (t : Tri q) (i : Fin 4) : coordCode (triCode t) i.val = (coord t i).val := by
  unfold coordCode coord triCode
  have h0 : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
  have h1 : i.val = 1 ↔ i = 1 := by rw [Fin.ext_iff]; rfl
  simp only [h0, h1]
  split_ifs <;> rfl

/-- The triple `t` is given in the instance with the bit string `w`. -/
def given (w : List Bool) (t : ℕ × ℕ × ℕ) : Bool := entry3 (lead w) (table w) t.1 t.2.1 t.2.2

/-- The adjacency of a vertex `p t i b` and a vertex `v i x`. -/
def adjPV (w : List Bool) (a b : CoreCode) : Bool :=
  (decide (a.1 = 2) && decide (b.1 = 1)) && (decide (a.2.2.1 = b.2.2.1) && (given w a.2.1 &&
    decide (b.2.1.1 = coordCode a.2.1 a.2.2.1)))

/-- The adjacency of the core. -/
def adjCode (w : List Bool) (a b : CoreCode) : Bool :=
  ((decide (a.1 = 0) && decide (b.1 = 0)) && (decide (a.2.1 = b.2.1) &&
    decide ((a.2.2.1 + b.2.2.1) % 2 = 1))) ||
  ((((decide (a.1 = 0) && decide (b.1 = 2)) || (decide (a.1 = 2) && decide (b.1 = 0))) &&
    (decide (a.2.1 = b.2.1) && decide (a.2.2.1 = b.2.2.1))) ||
  (((decide (a.1 = 2) || decide (a.1 = 3)) && decide (a = b)) || (adjPV w a b || adjPV w b a)))

/-- The set of the given triples. -/
def memT (S : TripleSystem) (t : Tri S.q) : Prop := S.mem t.1 t.2.1 t.2.2

theorem given_encode (S : TripleSystem) (t : Tri S.q) :
    given S.encode (triCode t) = true ↔ memT S t := by
  classical
  rw [given, S.lead_encode, S.table_encode]
  exact (congrArg (· = true) (entry3_cube S.q _ t.1 t.2.1 t.2.2)).to_iff.trans decide_eq_true_iff

theorem adjCode_encode (S : TripleSystem) (c c' : Core S.q) :
    adjCode S.encode (coreCode c) (coreCode c') = true ↔ Adj (memT S) c c' := by
  have h3 : ∀ {a b : Core S.q}, (coreCode a = coreCode b) ↔ a = b := coreCode_injective.eq_iff
  cases c <;> cases c' <;>
    simp [adjCode, adjPV, coreCode, Adj, triCode_inj, given_encode, coordCode_eq, Fin.val_inj]
  exact fun _ => decide_eq_true_iff

/-- The degree of a vertex of the core. -/
def degCode (w : List Bool) (q : ℕ) (c : CoreCode) : ℕ :=
  ((coreList q).filter fun c' => adjCode w c c').length

theorem degCode_encode (S : TripleSystem) (c : Core S.q) :
    degCode S.encode S.q (coreCode c) = {c' | Adj (memT S) c c'}.ncard := by
  classical
  rw [degCode, ← List.toFinset_card_of_nodup (nodup_coreList.filter _),
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    ← Finset.card_image_of_injective _ coreCode_injective]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, mem_coreList, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c', rfl⟩, h⟩; exact ⟨c', (adjCode_encode S c c').1 h, rfl⟩
  · rintro ⟨c', h, rfl⟩; exact ⟨⟨c', rfl⟩, (adjCode_encode S c c').2 h⟩

/-- The position in a copy is `(0, 0)` and the copy is linked to the vertex `c` of the core. -/
def linkCode (w : List Bool) (q k : ℕ) (c : CoreCode) (j X Y : ℕ) : Bool :=
  (decide (X = 0) && decide (Y = 0)) && decide (j + degCode w q c < k)

/-- The adjacency between two vertices in the same copy. -/
def copyCode (w : List Bool) (q k : ℕ) (c : CoreCode) (j X Y X' Y' : ℕ) : Bool :=
  (decide (Y + Y' = X * X') || decide (Y + Y' = X * X' + k * k)) &&
    !((decide (X = 0) && decide (Y = 0)) && linkCode w q k c j X' Y')

/-- The adjacency of the regular graph. -/
def relCode (w : List Bool) (q k : ℕ) (a b : Code) : Bool :=
  bif a.2.isNone then
    (bif b.2.isNone then adjCode w a.1 b.1 else decide (a.1 = b.1) &&
      linkCode w q k a.1 (b.2.getD (0, 0, 0)).1 (b.2.getD (0, 0, 0)).2.1 (b.2.getD (0, 0, 0)).2.2)
  else (bif b.2.isNone then decide (a.1 = b.1) &&
      linkCode w q k a.1 (a.2.getD (0, 0, 0)).1 (a.2.getD (0, 0, 0)).2.1 (a.2.getD (0, 0, 0)).2.2
    else (decide (a.1 = b.1) && decide ((a.2.getD (0, 0, 0)).1 = (b.2.getD (0, 0, 0)).1)) &&
      copyCode w q k a.1 (a.2.getD (0, 0, 0)).1 (a.2.getD (0, 0, 0)).2.1 (a.2.getD (0, 0, 0)).2.2
        (b.2.getD (0, 0, 0)).2.1 (b.2.getD (0, 0, 0)).2.2)

theorem relCode_encode (S : TripleSystem) {R k : ℕ} (u u' : Vert (Core S.q) R k) :
    relCode S.encode S.q k (vertCode u) (vertCode u') = true ↔
      Rel (Adj (memT S)) (fun c => {c' | Adj (memT S) c c'}.ncard) u u' := by
  obtain ⟨c, _ | ⟨j, X, Y⟩⟩ := u <;> obtain ⟨c', _ | ⟨j', X', Y'⟩⟩ := u' <;>
    simp only [relCode, vertCode, Option.isNone_none, Option.isNone_some, Bool.cond_true, Bool.cond_false,
      Option.getD_some, adjCode_encode, linkCode, copyCode, degCode_encode, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, coreCode_injective.eq_iff, Rel,
      Inc, Fin.val_inj, ← Bool.not_eq_true, and_assoc]
  · exact and_congr Iff.rfl (and_congr decide_eq_true_iff (and_congr decide_eq_true_iff Iff.rfl))
  · exact and_congr Iff.rfl (and_congr decide_eq_true_iff (and_congr decide_eq_true_iff Iff.rfl))
  · exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (or_congr decide_eq_true_iff decide_eq_true_iff) (not_congr (and_congr decide_eq_true_iff
        (and_congr decide_eq_true_iff (and_congr decide_eq_true_iff
          (and_congr decide_eq_true_iff Iff.rfl)))))))

/-! ## Polynomial time -/

section
variable {α : Type} [Enc α]

theorem polyTime_tris {n : α → ℕ} (hn : PolyTime fun a => Unary.mk (n a)) :
    PolyTime fun a => tris (n a) := by
  have h : PolyTime fun a => List.range (n a) := PolyTime.range hn
  unfold tris
  refine PolyTime.flatMap h (PolyTime.flatMap (h.comp' (by with_reducible_and_instances fun_prop))
    (PolyTime.map (h.comp' (by with_reducible_and_instances fun_prop)) ?_))
  with_reducible_and_instances fun_prop

theorem polyTime_coreList {n : α → ℕ} (hn : PolyTime fun a => Unary.mk (n a)) :
    PolyTime fun a => coreList (n a) := by
  have h : PolyTime fun a => List.range (n a) := PolyTime.range hn
  have ht := polyTime_tris hn
  unfold coreList
  refine PolyTime.append (PolyTime.flatMap ht (PolyTime.map (PolyTime.const' _) ?_))
    (PolyTime.append (PolyTime.flatMap (PolyTime.const' _) (PolyTime.map
      (h.comp' (by with_reducible_and_instances fun_prop)) ?_)) (PolyTime.append
        (PolyTime.flatMap ht (PolyTime.flatMap (PolyTime.const' _)
          (PolyTime.map (PolyTime.const' _) ?_))) (PolyTime.const' _))) <;>
    with_reducible_and_instances fun_prop

theorem polyTime_vertList {n r k : α → ℕ} (hn : PolyTime fun a => Unary.mk (n a))
    (hr : PolyTime fun a => Unary.mk (r a)) (hk : PolyTime fun a => Unary.mk (k a)) :
    PolyTime fun a => vertList (n a) (r a) (k a) := by
  have h1 : PolyTime fun a => List.range (r a) := PolyTime.range hr
  have h2 : PolyTime fun a => List.range (k a) := PolyTime.range hk
  have h3 : PolyTime fun a => List.range (k a * k a) := PolyTime.range (PolyTime.mk_mul hk hk)
  unfold vertList
  refine PolyTime.flatMap (polyTime_coreList hn) (PolyTime.cons
    (by with_reducible_and_instances fun_prop) (PolyTime.flatMap
      (h1.comp' (by with_reducible_and_instances fun_prop)) (PolyTime.flatMap
        (h2.comp' (by with_reducible_and_instances fun_prop)) (PolyTime.map
          (h3.comp' (by with_reducible_and_instances fun_prop)) ?_))))
  with_reducible_and_instances fun_prop

@[fun_prop] theorem polyTime_adjCode {w : α → List Bool} {a b : α → CoreCode} (hw : PolyTime w)
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => adjCode (w x) (a x) (b x) := by
  unfold adjCode adjPV given entry3 table coordCode
  with_reducible_and_instances fun_prop

theorem polyTime_degCode {w : α → List Bool} {n : α → ℕ} {c : α → CoreCode} (hw : PolyTime w)
    (hn : PolyTime fun a => Unary.mk (n a)) (hc : PolyTime c) :
    PolyTime fun x => degCode (w x) (n x) (c x) := by
  unfold degCode
  refine PolyTime.length (PolyTime.filter (polyTime_coreList hn) ?_)
  with_reducible_and_instances fun_prop

theorem polyTime_linkCode {w : α → List Bool} {n k : α → ℕ} {c : α → CoreCode} {j X Y : α → ℕ}
    (hw : PolyTime w) (hn : PolyTime fun a => Unary.mk (n a)) (hk : PolyTime k) (hc : PolyTime c)
    (hj : PolyTime j) (hX : PolyTime X) (hY : PolyTime Y) :
    PolyTime fun x => linkCode (w x) (n x) (k x) (c x) (j x) (X x) (Y x) := by
  have := polyTime_degCode hw hn hc
  unfold linkCode
  with_reducible_and_instances fun_prop

theorem polyTime_relCode {w : α → List Bool} {n k : α → ℕ} {a b : α → Code} (hw : PolyTime w)
    (hn : PolyTime fun a => Unary.mk (n a)) (hk : PolyTime k) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => relCode (w x) (n x) (k x) (a x) (b x) := by
  have a1 : PolyTime fun x => (a x).1 := by with_reducible_and_instances fun_prop
  have a2 : PolyTime fun x => ((a x).2.getD (0, 0, 0)).1 := by with_reducible_and_instances fun_prop
  have a3 : PolyTime fun x => ((a x).2.getD (0, 0, 0)).2.1 := by
    with_reducible_and_instances fun_prop
  have a4 : PolyTime fun x => ((a x).2.getD (0, 0, 0)).2.2 := by
    with_reducible_and_instances fun_prop
  have b2 : PolyTime fun x => ((b x).2.getD (0, 0, 0)).1 := by with_reducible_and_instances fun_prop
  have b3 : PolyTime fun x => ((b x).2.getD (0, 0, 0)).2.1 := by
    with_reducible_and_instances fun_prop
  have b4 : PolyTime fun x => ((b x).2.getD (0, 0, 0)).2.2 := by
    with_reducible_and_instances fun_prop
  have l1 := polyTime_linkCode hw hn hk a1 b2 b3 b4
  have l2 := polyTime_linkCode hw hn hk a1 a2 a3 a4
  have l3 := polyTime_linkCode hw hn hk a1 a2 b3 b4
  unfold relCode copyCode
  refine PolyTime.cond (by with_reducible_and_instances fun_prop) (PolyTime.cond
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
    (PolyTime.and (by with_reducible_and_instances fun_prop) l1)) (PolyTime.cond
    (by with_reducible_and_instances fun_prop)
    (PolyTime.and (by with_reducible_and_instances fun_prop) l2)
    (PolyTime.and (by with_reducible_and_instances fun_prop) (PolyTime.and
      (by with_reducible_and_instances fun_prop) (PolyTime.not (PolyTime.and
        (by with_reducible_and_instances fun_prop) l3)))))

end

end Regular
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
