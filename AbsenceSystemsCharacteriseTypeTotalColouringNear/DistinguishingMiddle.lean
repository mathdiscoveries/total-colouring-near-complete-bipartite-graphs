/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingDeal
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingSeparate
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingSwap

/-! # Distinguishing colourings: intermediate sizes

The case `|B| / 20 ≤ |A| < 0.995 |B|` of part (7). The side `A` is enlarged to the size of `B`, and a
few reserved colours are absent at all new vertices. They distinguish the vertices of `B`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

/-- Rows of prescribed sizes with the column sums of a cyclic deal, in which the singletons in `X`
are pairwise different and the rows in `K`, of size at least two, are pairwise different. -/
theorem exists_dealt_rows {I : Type*} [Fintype I] [DecidableEq I] {m M : ℕ} (hm : 0 < m)
    (r : I → ℕ) (X K : Finset I) (hM : ∀ i, r i ≤ M) (hX : ∀ i ∈ X, r i = 1)
    (hK : ∀ i ∈ K, 2 ≤ r i) (hXm : X.card ≤ m) (h : 4 * M + 4 * ((∑ i, r i) / m + 1) < m) :
    ∃ R : I → Finset (Fin m), (∀ i, (R i).card = r i) ∧
      (∀ c, (Finset.univ.filter fun i => c ∈ R i).card = dealt m 0 (∑ i, r i) c) ∧
      (∀ i ∈ X, ∀ j ∈ X, R i = R j → i = j) ∧ ∀ i ∈ K, ∀ j ∈ K, R i = R j → i = j := by
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_deal_singletons X hm r
    (fun i => (hM i).trans (by omega)) hX hXm
  have hKX : ∀ i ∈ K, i ∈ Xᶜ := fun i hi => Finset.mem_compl.2 fun h => by
    have := hX i h
    have := hK i hi
    omega
  by_cases hS : m ≤ ∑ i ∈ Xᶜ, r i
  · set S' := ∑ i ∈ Xᶜ, r i with hS'
    obtain ⟨R', k1, k2, k3, k4⟩ := exists_swapped R Xᶜ K (T := S' / m + 1)
      (T₀ := (∑ i, r i) / m + 1) (M := M) h4 (fun c => (h2 c).trans_le (dealt_le _ _ _ _))
      (fun i _ => (h1 i).trans_le (hM i)) (fun i _ hi => (hK i hi).trans_eq (h1 i).symm) (by
        rw [Finset.sum_congr rfl fun i _ => h1 i, ← hS']
        have e1 : S' / m * m ≤ S' := Nat.div_mul_le_self _ _
        have e2 : 1 ≤ S' / m := (Nat.one_le_div_iff hm).2 hS
        set T₀ := (∑ i, r i) / m + 1
        set t := S' / m
        calc 2 * M * (t + 1) + 2 * T₀ * (t + 1) = (2 * M + 2 * T₀) * (t + 1) := by ring
          _ ≤ (2 * M + 2 * T₀) * (2 * t) := Nat.mul_le_mul_left _ (by omega)
          _ = (4 * M + 4 * T₀) * t := by ring
          _ < m * t := Nat.mul_lt_mul_of_pos_right h e2
          _ ≤ S' := by rw [mul_comm]; exact e1)
    refine ⟨R', fun i => (k2 i).trans (h1 i),
      fun c => (k3 _ (Finset.subset_univ _) c).trans (h2 c), fun i hi j hj hij => ?_,
      fun i hi j hj hij => ?_⟩
    · rw [k1 i (by simpa using hi), k1 j (by simpa using hj)] at hij
      exact h3 i hi j hj hij
    · by_contra hne
      exact k4 i (hKX i hi) hi j hj hne hij
  · refine ⟨R, h1, h2, h3, fun i hi j hj hij => ?_⟩
    by_contra hne
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by have := hK i hi; have := h1 i; omega : 0 < (R i).card)
    have h5 := h4 c
    rw [Nat.div_eq_of_lt (by omega)] at h5
    have h6 : 1 < (Xᶜ.filter fun i => c ∈ R i).card := Finset.one_lt_card.2
      ⟨i, Finset.mem_filter.2 ⟨hKX i hi, hc⟩, j, Finset.mem_filter.2 ⟨hKX j hj, hij ▸ hc⟩, hne⟩
    omega

/-- A set of colours made up of reserved and of ordinary colours. -/
def glue {m k : ℕ} (U : Finset (Fin m)) (V : Finset (Fin k)) : Finset (Fin (m + k)) :=
  U.map (Fin.castAddEmb k) ∪ V.map (Fin.natAddEmb m)

theorem mem_glue_left {m k : ℕ} {U : Finset (Fin m)} {V : Finset (Fin k)} {c : Fin m} :
    Fin.castAdd k c ∈ glue U V ↔ c ∈ U := by
  unfold glue
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨d, hd, h⟩ | ⟨d, -, h⟩)
    · rwa [← Fin.castAdd_injective _ _ h]
    · have h1 : m + d.val = c.val := congrArg Fin.val h
      have := c.2
      omega
  · exact fun h => Or.inl ⟨c, h, rfl⟩

theorem mem_glue_right {m k : ℕ} {U : Finset (Fin m)} {V : Finset (Fin k)} {c : Fin k} :
    Fin.natAdd m c ∈ glue U V ↔ c ∈ V := by
  unfold glue
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨d, -, h⟩ | ⟨d, hd, h⟩)
    · have h1 : d.val = m + c.val := congrArg Fin.val h
      have := d.2
      omega
    · rwa [← Fin.natAdd_injective _ _ h]
  · exact fun h => Or.inr ⟨c, h, rfl⟩

theorem card_glue {m k : ℕ} (U : Finset (Fin m)) (V : Finset (Fin k)) :
    (glue U V).card = U.card + V.card := by
  unfold glue
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨e, -, h⟩ := Finset.mem_map.1 hx'
  have h1 : m + e.val = d.val := congrArg Fin.val h
  have := d.2
  omega

variable {G : BipGraph}

/-- The restriction to `G` of a realisation on the enlarged graph: `A` is distinguished by all its
absent colours, and `B` by the reserved colours, which are absent at all new vertices. -/
theorem distinguishing_of_enlarged {w m k : ℕ} {M : Fin G.b → Finset (Fin w)} (hk : 0 < m + k)
    {P : (enlarge G w M).V → Finset (Fin (m + k))}
    (hP : (enlarge G w M).RealisesAbsences (m + k) P)
    (hA : ∀ x x', P (Sum.inl (Fin.castAdd w x)) = P (Sum.inl (Fin.castAdd w x')) → x = x')
    (hnew : ∀ z c, Fin.castAdd k c ∈ P (Sum.inl (Fin.natAdd G.a z)))
    (hB : ∀ y y', (∀ c, Fin.castAdd k c ∈ P (Sum.inr y) ↔ Fin.castAdd k c ∈ P (Sum.inr y')) →
      y = y')
    (hdeg : ∀ x y, G.deg (Sum.inr y) < G.deg (Sum.inl x)) :
    HasDistinguishingColouring G.graph (m + k) := by
  classical
  obtain ⟨t, t1, t2, t3, t4⟩ := hP.table hk
  let c : Fin G.a → Fin G.b → Fin (m + k) := fun x y => t (Fin.castAdd w x) y
  let Q : G.V → Finset (Fin (m + k)) := Sum.elim (fun x => P (Sum.inl (Fin.castAdd w x)))
    fun y => Finset.univ.filter fun j => ∀ x, G.adj x y → c x y ≠ j
  have hQ : G.RealisesAbsences (m + k) Q := by
    refine realises_of_table c (fun x y y' h h' hne => ?_) (fun x x' y h h' hne => ?_)
      (fun x j => ?_) fun y j => ?_
    · exact t1 _ y y' (enlarge_old.2 h) (enlarge_old.2 h') hne
    · exact t2 _ _ y (enlarge_old.2 h) (enlarge_old.2 h') fun h =>
        hne (Fin.castAdd_injective _ _ h)
    · exact (t3 (Fin.castAdd w x) j).trans
        (forall_congr' fun y => imp_congr enlarge_old Iff.rfl)
    · simp [Q]
  refine distinguishing_of_realises hQ ?_
  have hne : ∀ x y, Q (Sum.inl x) ≠ Q (Sum.inr y) := fun x y h => by
    have h1 := card_compl_of_realises hQ hk (Sum.inl x)
    have h2 := card_compl_of_realises hQ hk (Sum.inr y)
    rw [h] at h1
    have := hdeg x y
    omega
  -- a reserved colour seen at `y` is seen on an edge of `G`
  have hres : ∀ y (j : Fin m), Fin.castAdd k j ∈ Q (Sum.inr y) ↔ Fin.castAdd k j ∈ P (Sum.inr y) := by
    intro y j
    rw [t4]
    have h1 : Fin.castAdd k j ∈ Q (Sum.inr y) ↔ ∀ x, G.adj x y → c x y ≠ Fin.castAdd k j := by
      simp [Q]
    rw [h1]
    constructor
    · intro h i
      refine Fin.addCases (fun x hx => h x (enlarge_old.1 hx)) (fun z hz => ?_) i
      exact (t3 _ _).1 (hnew z j) y hz
    · exact fun h x hx => h _ (enlarge_old.2 hx)
  rintro (x | y) (x' | y') h
  · rw [hA x x' h]
  · exact absurd h (hne x y')
  · exact absurd h.symm (hne x' y)
  · rw [hB y y' fun j => by rw [← hres, ← hres, h]]

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
