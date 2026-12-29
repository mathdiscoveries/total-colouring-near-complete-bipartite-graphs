/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.GraphCode
public import Mathlib.Data.List.ProdSigma

/-! # The reduction as a function on bit strings

The vertices of the graph of the reduction are named by five numbers, of which the first gives the
kind of the vertex. The lists of the names, the adjacency, and the numbers of leaves and of isolated
edges are functions of the calculus `PolyTime` of the bit string of the set of triples. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

/-- The names of vertices. -/
abbrev Code : Type := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The coordinate `i` of the triple `(x, y, z)`. -/
def coord (i x y z : ℕ) : ℕ := if i = 0 then x else if i = 1 then y else z

/-- The number of the triple `(x, y, z)` among the triples with the same coordinate `i`. -/
def number (q i x y z : ℕ) : ℕ :=
  if i = 0 then y * q + z else if i = 1 then x * q + z else x * q + y

/-- The edges of the gadget graph on the names, in one direction. -/
def arcB (q : ℕ) (p : ℕ → ℕ → ℕ → Bool) (c d : Code) : Bool :=
  (decide (c.1 = 0) && ((decide (d.1 = 1) || decide (d.1 = 2)) && decide (c.2 = d.2))) ||
  ((decide (c.1 = 0) && (decide (d.1 = 5) && (decide (c.2.1 = d.2.1) &&
    (p c.2.2.1 c.2.2.2.1 c.2.2.2.2 &&
      (decide (d.2.2.1 = coord c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) &&
        decide (d.2.2.2.1 = number q c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)))))) ||
  ((decide (c.1 = 3) && (decide (d.1 = 4) && decide (c.2 = d.2))) ||
  ((decide (c.1 = 3) && (decide (d.1 = 5) && (decide (c.2.1 = d.2.1) &&
    (decide (c.2.2.1 = d.2.2.1) &&
      (decide (d.2.2.2.1 = c.2.2.2.1) || decide (d.2.2.2.1 = c.2.2.2.1 + 1)))))) ||
  (decide (c.1 = 2) && (decide (d.1 = 2) && (decide (c.2.2 = d.2.2) &&
    (decide (c.2.1 = 1) && !decide (d.2.1 = 1))))))))

/-- The adjacency of the complement on the names. -/
def relB (q : ℕ) (p : ℕ → ℕ → ℕ → Bool) (c d : Code) : Bool :=
  (arcB q p c d || arcB q p d c) ||
  ((decide (c.1 = 6) && decide (d.1 = 7)) || ((decide (c.1 = 7) && decide (d.1 = 6)) ||
    (decide (c.1 = 8) && (decide (d.1 = 8) && decide (c.2.1 = d.2.1)))))

/-- The names of the vertices of the kind `t`, without the first number. -/
def body (q nx ni t : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if t < 3 then List.range 3 ×ˢ (List.range q ×ˢ (List.range q ×ˢ List.range q))
  else if t < 5 then List.range 3 ×ˢ (List.range q ×ˢ (List.range (q * q) ×ˢ [0]))
  else if t = 5 then List.range 3 ×ˢ (List.range q ×ˢ (List.range (q * q + 1) ×ˢ [0]))
  else if t = 6 then [(0, 0, 0, 0)]
  else if t = 7 then List.range nx ×ˢ [(0, 0, 0)]
  else List.range ni ×ˢ [(0, 0, 0)]

/-- The names of the vertices of the first `k` kinds. -/
def names (k q nx ni : ℕ) : List Code :=
  (List.range k).flatMap fun t => (body q nx ni t).map fun r => (t, r)

theorem mem_names {k q nx ni : ℕ} {c : Code} :
    c ∈ names k q nx ni ↔ c.1 < k ∧ c.2 ∈ body q nx ni c.1 := by
  obtain ⟨t, r⟩ := c
  simp only [names, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t', h1, r', h2, rfl, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨t, h1, r, h2, rfl, rfl⟩

theorem nodup_body (q nx ni t : ℕ) : (body q nx ni t).Nodup := by
  have h1 := @List.nodup_range
  have h2 : ∀ {α : Type} (a : α), [a].Nodup := List.nodup_singleton
  unfold body
  split_ifs
  · exact h1.product (h1.product (h1.product h1))
  · exact h1.product (h1.product (h1.product (h2 _)))
  · exact h1.product (h1.product (h1.product (h2 _)))
  · exact h2 _
  · exact h1.product (h2 _)
  · exact h1.product (h2 _)

theorem nodup_names (k q nx ni : ℕ) : (names k q nx ni).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun t _ => ?_, ?_⟩
  · exact (nodup_body q nx ni t).map fun r r' h => congrArg Prod.snd h
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun t _ t' _ hne => ?_
    intro c h1 h2
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨r', -, h⟩ := List.mem_map.1 h2
    exact hne (congrArg Prod.fst h).symm

/-- The number of all neighbours but one, summed over the vertices of the gadget graph. -/
def spareNum (q : ℕ) (p : ℕ → ℕ → ℕ → Bool) : ℕ :=
  ((names 6 q 0 0).flatMap fun c => ((names 6 q 0 0).filter (relB q p c)).tail).length

/-- The number of the leaves on one side. -/
def leafNum (q : ℕ) (p : ℕ → ℕ → ℕ → Bool) : ℕ :=
  2 * spareNum q p + min ((names 6 q 0 0).length / 3) (names 6 q 0 0).length + 1

/-- The names of the vertices of one side. -/
def side (n₀ q : ℕ) (p : ℕ → ℕ → ℕ → Bool) : List Code :=
  names 9 q (leafNum q p) (n₀ + 100000 * leafNum q p)

/-- The number `q`, read from the bit string of a set of triples. -/
def size3 (w : List Bool) : ℕ := min (lead w) w.length

/-- The table of the triples. -/
def given (w : List Bool) (x y z : ℕ) : Bool := entry3 (lead w) (table w) x y z

/-- The reduction on the bit strings. -/
def reduce (n₀ : ℕ) (w : List Bool) : List Bool :=
  listsCode (side n₀ (size3 w) (given w)) (side n₀ (size3 w) (given w))
    fun c d => !relB (size3 w) (given w) c d

/-! ## Polynomial time -/

section
variable {α β γ : Type*} [Enc α] [Enc β] [Enc γ]

theorem polyTime_product {l : α → List β} {m : α → List γ} (hl : PolyTime l) (hm : PolyTime m) :
    PolyTime fun a => l a ×ˢ m a := by
  change PolyTime fun a => (l a).flatMap fun b => (m a).map (Prod.mk b)
  exact PolyTime.flatMap hl (PolyTime.map (hm.comp' (by with_reducible_and_instances fun_prop))
    (by with_reducible_and_instances fun_prop))

theorem polyTime_range {f : α → ℕ} (h : PolyTime fun a => Unary.mk (f a)) :
    PolyTime fun a => List.range (f a) := PolyTime.range h

theorem polyTime_relB {w : α → List Bool} {c d : α → Code} (hw : PolyTime w) (hc : PolyTime c)
    (hd : PolyTime d) : PolyTime fun a => relB (size3 (w a)) (given (w a)) (c a) (d a) := by
  unfold relB arcB size3 given entry3 table coord number
  with_reducible_and_instances fun_prop

theorem mk_size3 {w : α → List Bool} (hw : PolyTime w) :
    PolyTime fun a => Unary.mk (size3 (w a)) := by
  unfold size3
  exact PolyTime.mk_min (by with_reducible_and_instances fun_prop) (PolyTime.mk_length hw)

theorem polyTime_body {q nx ni t : α → ℕ} (hq : PolyTime fun a => Unary.mk (q a))
    (hx : PolyTime fun a => Unary.mk (nx a)) (hi : PolyTime fun a => Unary.mk (ni a))
    (ht : PolyTime t) : PolyTime fun a => body (q a) (nx a) (ni a) (t a) := by
  have h3 : PolyTime fun _ : α => List.range 3 := PolyTime.const' _
  have h0 : PolyTime fun _ : α => [0] := PolyTime.const' _
  have h1 : PolyTime fun _ : α => [(0, 0, 0)] := PolyTime.const' _
  have rq := polyTime_range hq
  have rQ := polyTime_range (PolyTime.mk_mul hq hq)
  have rQ1 := polyTime_range (PolyTime.mk_add (PolyTime.mk_mul hq hq)
    (PolyTime.const' (Unary.mk 1)))
  unfold body
  refine PolyTime.branch (by with_reducible_and_instances fun_prop) (polyTime_product h3
    (polyTime_product rq (polyTime_product rq rq))) (PolyTime.branch
    (by with_reducible_and_instances fun_prop) (polyTime_product h3
    (polyTime_product rq (polyTime_product rQ h0))) (PolyTime.branch
    (by with_reducible_and_instances fun_prop) (polyTime_product h3
    (polyTime_product rq (polyTime_product rQ1 h0))) (PolyTime.branch
    (by with_reducible_and_instances fun_prop) (PolyTime.const' _) (PolyTime.branch
    (by with_reducible_and_instances fun_prop) (polyTime_product (polyTime_range hx) h1)
    (polyTime_product (polyTime_range hi) h1)))))

theorem polyTime_names (k : ℕ) {q nx ni : α → ℕ} (hq : PolyTime fun a => Unary.mk (q a))
    (hx : PolyTime fun a => Unary.mk (nx a)) (hi : PolyTime fun a => Unary.mk (ni a)) :
    PolyTime fun a => names k (q a) (nx a) (ni a) := by
  unfold names
  refine PolyTime.flatMap (PolyTime.const' _) (PolyTime.map (polyTime_body
    (hq.comp' (by with_reducible_and_instances fun_prop))
    (hx.comp' (by with_reducible_and_instances fun_prop))
    (hi.comp' (by with_reducible_and_instances fun_prop))
    (by with_reducible_and_instances fun_prop)) (by with_reducible_and_instances fun_prop))

theorem mk_leafNum {w : α → List Bool} (hw : PolyTime w) :
    PolyTime fun a => Unary.mk (leafNum (size3 (w a)) (given (w a))) := by
  have h0 : PolyTime fun _ : α => Unary.mk 0 := PolyTime.const' _
  have hn := polyTime_names 6 (mk_size3 hw) h0 h0
  have hs : PolyTime fun a => Unary.mk (spareNum (size3 (w a)) (given (w a))) := by
    unfold spareNum
    refine PolyTime.mk_length (PolyTime.flatMap hn (PolyTime.tail (PolyTime.filter
      (hn.comp' (by with_reducible_and_instances fun_prop)) ?_)))
    exact polyTime_relB (hw.comp' (by with_reducible_and_instances fun_prop))
      (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
  unfold leafNum
  refine PolyTime.mk_add (PolyTime.mk_add (PolyTime.mk_mul (PolyTime.const' _) hs)
    (PolyTime.mk_min ?_ (PolyTime.mk_length hn))) (PolyTime.const' _)
  exact PolyTime.div (PolyTime.length hn) (PolyTime.const' _)

end

theorem polyTime_reduce (n₀ : ℕ) : PolyTime (reduce n₀) := by
  have hl := mk_leafNum (PolyTime.id' (α := List Bool))
  have hs : PolyTime fun w : List Bool => side n₀ (size3 w) (given w) := by
    unfold side
    exact polyTime_names 9 (mk_size3 PolyTime.id') hl
      (PolyTime.mk_add (PolyTime.const' _) (PolyTime.mk_mul (PolyTime.const' _) hl))
  unfold reduce
  refine polyTime_listsCode hs hs (PolyTime.not ?_)
  exact polyTime_relB (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)

end Hardness
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
