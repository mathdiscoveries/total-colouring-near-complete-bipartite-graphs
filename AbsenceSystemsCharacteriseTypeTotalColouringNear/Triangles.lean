/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Matching
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Defs

/-! # Removal of vertices before a triangle decomposition

A graph with three parts, in which every vertex has equally many neighbours in the two other parts.
If the non-neighbours are few, as `St.remove` asks, a vertex can be removed together with a perfect
matching between its two neighbourhoods, and the triangles that it forms with the matching edges are
saved. The cited theorem applies to the graph that is left (`St.finish`) if its parts have the same
size `m`, `m` is large enough, and every vertex has at least `0.968 m` neighbours in each other
part. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Triangles
open Function

variable {W : Type} [Fintype W] [DecidableEq W]

open Classical in
/-- The neighbours of `v` in the part `j`. -/
noncomputable def nb (H : SimpleGraph W) (p : W → Fin 3) (v : W) (j : Fin 3) : Finset W :=
  Finset.univ.filter fun u => p u = j ∧ H.Adj v u

omit [DecidableEq W] in
theorem mem_nb {H : SimpleGraph W} {p : W → Fin 3} {v u : W} {j : Fin 3} :
    u ∈ nb H p v j ↔ p u = j ∧ H.Adj v u := by simp [nb]

/-- Every vertex has equally many neighbours in the two other parts. -/
def Even3 (H : SimpleGraph W) (p : W → Fin 3) : Prop :=
  ∀ v j j', j ≠ p v → j' ≠ p v → (nb H p v j).card = (nb H p v j').card

/-- `H` has a decomposition into triangles. -/
def Dec (H : SimpleGraph W) : Prop := ∃ T, IsTriangleDecomposition H T

/-- For two different parts there is a third one, and only one. -/
theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by
  decide

theorem two_others : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ l, l ≠ i → l = j ∨ l = k := by
  decide

open Classical in
/-- The matching in the neighbourhood of `x`, as an involution. -/
theorem exists_partner {H : SimpleGraph W} {p : W → Fin 3} (hp : ∀ u v, H.Adj u v → p u ≠ p v)
    (hb : Even3 H p) (x : W)
    (hK : ∀ u j, H.Adj x u → j ≠ p u → j ≠ p x →
      2 * ((nb H p x j).filter fun v => ¬ H.Adj u v).card ≤ (nb H p x j).card) :
    ∃ m : W → W, ∀ u, H.Adj x u → H.Adj x (m u) ∧ H.Adj u (m u) ∧ m (m u) = u := by
  classical
  obtain ⟨j, k, hj, hk, hjk, hl⟩ := two_others (p x)
  have hc := hb x j k hj hk
  obtain ⟨e, he⟩ := exists_equiv_of_dense (fun u v => H.Adj u v) hc
    (fun u hu => by
      have hu := mem_nb.1 hu
      have := hK u k hu.2 (by rw [hu.1]; exact hjk.symm) hk
      rw [← hc] at this
      convert this)
    (fun v hv => by
      have hv := mem_nb.1 hv
      have := hK v j hv.2 (by rw [hv.1]; exact hjk) hj
      rw [hc] at this
      convert this using 5
      exact H.adj_comm _ _)
  let m : W → W := fun u => if h : u ∈ nb H p x j then (e ⟨u, h⟩ : W) else
    if h : u ∈ nb H p x k then (e.symm ⟨u, h⟩ : W) else u
  have hd : ∀ u, u ∈ nb H p x k → u ∉ nb H p x j := fun u h h' =>
    hjk ((mem_nb.1 h').1.symm.trans (mem_nb.1 h).1)
  have h1 : ∀ u (h : u ∈ nb H p x j), m u = (e ⟨u, h⟩ : W) := fun u h => by simp [m, h]
  have h2 : ∀ u (h : u ∈ nb H p x k), m u = (e.symm ⟨u, h⟩ : W) := fun u h => by
    simp [m, h, hd u h]
  refine ⟨m, fun u hu => ?_⟩
  rcases hl (p u) (hp _ _ hu).symm with h | h
  · have hu' : u ∈ nb H p x j := mem_nb.2 ⟨h, hu⟩
    rw [h1 u hu', h2 _ (e ⟨u, hu'⟩).2]
    exact ⟨(mem_nb.1 (e ⟨u, hu'⟩).2).2, he ⟨u, hu'⟩, by simp⟩
  · have hu' : u ∈ nb H p x k := mem_nb.2 ⟨h, hu⟩
    rw [h2 u hu', h1 _ (e.symm ⟨u, hu'⟩).2]
    have := he (e.symm ⟨u, hu'⟩)
    rw [e.apply_symm_apply] at this
    exact ⟨(mem_nb.1 (e.symm ⟨u, hu'⟩).2).2, this.symm, by simp⟩

/-- `H` without the edges at `x` and without the edges from `u` to `m u`, `u` a neighbour of
`x`. -/
def strip (H : SimpleGraph W) (x : W) (m : W → W)
    (hm : ∀ u, H.Adj x u → H.Adj x (m u) ∧ H.Adj u (m u) ∧ m (m u) = u) : SimpleGraph W where
  Adj u v := H.Adj u v ∧ u ≠ x ∧ v ≠ x ∧ ¬ (H.Adj x u ∧ v = m u)
  symm := ⟨fun u v ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3, h2, fun ⟨h5, h6⟩ =>
    h4 ⟨h6 ▸ (hm v h5).1, by rw [h6, (hm v h5).2.2]⟩⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

section strip
variable {H : SimpleGraph W} {p : W → Fin 3} (hp : ∀ u v, H.Adj u v → p u ≠ p v) {x : W} {m : W → W}
  (hm : ∀ u, H.Adj x u → H.Adj x (m u) ∧ H.Adj u (m u) ∧ m (m u) = u)

open Classical in
include hp in
theorem card_nb_strip (v : W) (j : Fin 3) (hj : j ≠ p v) : (nb (strip H x m hm) p v j).card +
    (if H.Adj x v then 1 else 0) = if v = x then 0 else (nb H p v j).card := by
  classical
  by_cases hv : v = x
  · subst hv
    rw [ite_eq_left rfl, ite_eq_right (H.loopless.irrefl v), add_zero, Finset.card_eq_zero]
    ext u
    simp [mem_nb, strip]
  rw [ite_eq_right hv]
  by_cases hx : H.Adj x v
  · rw [ite_eq_left hx]
    obtain ⟨m1, m2, m3⟩ := hm v hx
    have hpx := hp _ _ hx
    have key : ∃ z, z ∈ nb H p v j ∧ nb (strip H x m hm) p v j = (nb H p v j).erase z := by
      by_cases hjx : j = p x
      · refine ⟨x, mem_nb.2 ⟨hjx.symm, hx.symm⟩, ?_⟩
        ext u
        simp only [mem_nb, strip, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h4, h1, h2⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h2, h3, hv, h1, fun h4 => ?_⟩
          exact hp _ _ m1 (by rw [← h4.2, h2, hjx])
      · have hpm : p (m v) = j := by
          obtain ⟨k, -, -, hk⟩ := third (p x) (p v) hpx
          rw [hk _ (hp _ _ m1).symm (hp _ _ m2).symm, hk j hjx hj]
        refine ⟨m v, mem_nb.2 ⟨hpm, m2⟩, ?_⟩
        ext u
        simp only [mem_nb, strip, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          exact ⟨fun h => h5 ⟨hx, h⟩, h1, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, h3, hv, fun h => hjx (by rw [← h2, h]), fun h => h1 h.2⟩
    obtain ⟨z, hz, h⟩ := key
    rw [h, Finset.card_erase_add_one hz]
  · rw [ite_eq_right hx, add_zero]
    congr 1
    ext u
    simp only [mem_nb, strip]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hv, fun h => hx (h ▸ h2.symm), fun h => hx h.1⟩

include hp in
theorem even3_strip (hb : Even3 H p) : Even3 (strip H x m hm) p := by
  intro v j j' hj hj'
  have h1 := card_nb_strip hp hm v j hj
  have h2 := card_nb_strip hp hm v j' hj'
  have := hb v j j' hj hj'
  split_ifs at h1 h2 <;> omega

omit [Fintype W] in
/-- The saved triangles complete a decomposition of the smaller graph. -/
theorem dec_strip (h : Dec (strip H x m hm)) : Dec H := by
  classical
  obtain ⟨T, hT1, hT2⟩ := h
  have hadj : ∀ u v, (strip H x m hm).Adj u v ↔
    H.Adj u v ∧ u ≠ x ∧ v ≠ x ∧ ¬ (H.Adj x u ∧ v = m u) := fun _ _ => Iff.rfl
  -- a saved triangle is determined by any of its vertices other than `x`
  have hdet : ∀ w, H.Adj x w → ∀ u ∈ ({x, w, m w} : Finset W), u ≠ x →
      H.Adj x u ∧ ({x, w, m w} : Finset W) = {x, u, m u} := by
    intro w hw u hu hux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd rfl hux
    · exact ⟨hw, rfl⟩
    · refine ⟨(hm w hw).1, ?_⟩
      rw [(hm w hw).2.2, Finset.pair_comm]
  refine ⟨T ∪ {t | ∃ w, H.Adj x w ∧ t = {x, w, m w}}, ?_, fun u v huv => ?_⟩
  · rintro t (ht | ⟨w, hw, rfl⟩)
    · have h1 := (SimpleGraph.isNClique_iff _).1 (hT1 t ht)
      refine (SimpleGraph.isNClique_iff _).2 ⟨fun a ha b hb hab => ?_, h1.2⟩
      exact ((hadj _ _).1 (h1.1 ha hb hab)).1
    · exact SimpleGraph.is3Clique_triple_iff.2 ⟨hw, (hm w hw).1, (hm w hw).2.1⟩
  · have hclique : ∀ t ∈ T, u ∈ t → v ∈ t → (strip H x m hm).Adj u v := fun t ht hu hv =>
      ((SimpleGraph.isNClique_iff _).1 (hT1 t ht)).1 hu hv huv.ne
    by_cases hs : (strip H x m hm).Adj u v
    · obtain ⟨t, ⟨ht, hu, hv⟩, huniq⟩ := hT2 u v hs
      refine ⟨t, ⟨Or.inl ht, hu, hv⟩, ?_⟩
      rintro t' ⟨ht' | ⟨w, hw, rfl⟩, hu', hv'⟩
      · exact huniq t' ⟨ht', hu', hv'⟩
      · obtain ⟨h1, h2, h3, h4⟩ := (hadj _ _).1 hs
        obtain ⟨h5, h6⟩ := hdet w hw u hu' h2
        rw [h6] at hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with h7 | h7 | h7
        · exact absurd h7 h3
        · exact absurd h7.symm huv.ne
        · exact absurd ⟨h5, h7⟩ h4
    · -- the edge belongs to a saved triangle
      have hex : ∃ w, H.Adj x w ∧ (w = u ∨ w = v) ∧ u ∈ ({x, w, m w} : Finset W) ∧
          v ∈ ({x, w, m w} : Finset W) := by
        rw [hadj] at hs
        by_cases hu : u = x
        · subst hu
          exact ⟨v, huv, Or.inr rfl, by simp, by simp⟩
        by_cases hv : v = x
        · subst hv
          exact ⟨u, huv.symm, Or.inl rfl, by simp, by simp⟩
        have : H.Adj x u ∧ v = m u := by
          by_contra hn
          exact hs ⟨huv, hu, hv, hn⟩
        exact ⟨u, this.1, Or.inl rfl, by simp, by simp [this.2]⟩
      obtain ⟨w, hw, hwuv, hu, hv⟩ := hex
      refine ⟨{x, w, m w}, ⟨Or.inr ⟨w, hw, rfl⟩, hu, hv⟩, ?_⟩
      rintro t' ⟨ht' | ⟨w', hw', rfl⟩, hu', hv'⟩
      · exact absurd (hclique t' ht' hu' hv') hs
      · refine (hdet w' hw' w ?_ hw.ne').2
        rcases hwuv with rfl | rfl
        · exact hu'
        · exact hv'

end strip

open Classical in
/-- The number of non-neighbours of `v` in the part `j`, among the vertices of `S`. -/
noncomputable def miss (H : SimpleGraph W) (p : W → Fin 3) (S : Finset W) (v : W) (j : Fin 3) : ℕ :=
  (S.filter fun u => p u = j ∧ ¬ H.Adj v u).card

/-- The number of vertices outside `S` whose part is neither `j` nor that of `v`. -/
def gone (p : W → Fin 3) (S : Finset W) (v : W) (j : Fin 3) : ℕ :=
  (Finset.univ.filter fun w => w ∉ S ∧ p w ≠ j ∧ p w ≠ p v).card

/-- The state during the removal of vertices from `H₀`: the graph `H` on the remaining vertices
`S`. -/
structure St (H₀ : SimpleGraph W) (p : W → Fin 3) (H : SimpleGraph W) (S : Finset W) : Prop where
  le : H ≤ H₀
  supp : ∀ u v, H.Adj u v → u ∈ S
  even : Even3 H p
  miss_le : ∀ v ∈ S, ∀ j, j ≠ p v → miss H p S v j ≤ miss H₀ p Finset.univ v j + gone p S v j
  dec : Dec H → Dec H₀

theorem St.init {H₀ : SimpleGraph W} {p : W → Fin 3} (h : Even3 H₀ p) :
    St H₀ p H₀ Finset.univ :=
  ⟨le_rfl, fun _ _ _ => Finset.mem_univ _, h, fun _ _ _ _ => Nat.le_add_right _ _, id⟩

theorem gone_mono {p : W → Fin 3} {S F : Finset W} (h : F ⊆ S) (v : W) (j : Fin 3) :
    gone p S v j ≤ gone p F v j :=
  Finset.card_le_card fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨fun h' => hw.1 (h h'), hw.2⟩

/-- The neighbours and the non-neighbours in the part `j` make up this part. -/
theorem card_nb_add_miss {H₀ H : SimpleGraph W} {p : W → Fin 3} {S : Finset W} (h : St H₀ p H S)
    (v : W) (j : Fin 3) : (nb H p v j).card + miss H p S v j = (S.filter fun u => p u = j).card := by
  classical
  rw [miss, ← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union, mem_nb, Finset.mem_filter]
    constructor
    · rintro (h1 | h1)
      · exact ⟨h.supp _ _ h1.2.symm, h1.1⟩
      · exact ⟨h1.1, h1.2.1⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : H.Adj v u
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
  · rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.1 h2).2.2 (mem_nb.1 h1).2

/-- The removal of one vertex `x`, when non-neighbours are few compared to the degree of `x`. The
bounds refer to a set `F` of vertices that are never removed. -/
theorem St.remove {H₀ H : SimpleGraph W} {p : W → Fin 3} (hp : ∀ u v, H₀.Adj u v → p u ≠ p v)
    {S F : Finset W} (h : St H₀ p H S) (hF : F ⊆ S) {x : W} (hx : x ∈ S) (K : ℕ)
    (h1 : ∀ u ∈ S, ∀ j, H₀.Adj x u → j ≠ p u → j ≠ p x →
      miss H₀ p Finset.univ u j + gone p F u j ≤ K)
    (h2 : ∀ j, j ≠ p x → nb H₀ p x j = ∅ ∨
      2 * K + miss H₀ p Finset.univ x j + gone p F x j ≤ (F.filter fun u => p u = j).card) :
    ∃ H', St H₀ p H' (S.erase x) := by
  classical
  have hp' : ∀ u v, H.Adj u v → p u ≠ p v := fun u v huv => hp u v (h.le huv)
  obtain ⟨m, hm⟩ := exists_partner hp' h.even x fun u j hu hju hjx => by
    have huS := h.supp _ _ hu.symm
    rcases h2 j hjx with h3 | h3
    · have : nb H p x j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem] at h3 ⊢
        exact fun v hv => h3 v (mem_nb.2 ⟨(mem_nb.1 hv).1, h.le (mem_nb.1 hv).2⟩)
      simp [this]
    · have a1 : ((nb H p x j).filter fun v => ¬ H.Adj u v).card ≤ miss H p S u j :=
        Finset.card_le_card fun v hv => by
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
          obtain ⟨hv3, hv4⟩ := mem_nb.1 hv1
          exact Finset.mem_filter.2 ⟨h.supp _ _ hv4.symm, hv3, hv2⟩
      have a2 := h.miss_le u huS j hju
      have a3 := gone_mono (p := p) hF u j
      have a4 := h1 u huS j (h.le hu) hju hjx
      have a5 := card_nb_add_miss h x j
      have a6 := h.miss_le x hx j hjx
      have a7 := gone_mono (p := p) hF x j
      have a8 : (F.filter fun u => p u = j).card ≤ (S.filter fun u => p u = j).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF)
      omega
  have hadj : ∀ u v, (strip H x m hm).Adj u v ↔
    H.Adj u v ∧ u ≠ x ∧ v ≠ x ∧ ¬ (H.Adj x u ∧ v = m u) := fun _ _ => Iff.rfl
  refine ⟨strip H x m hm, ⟨fun u v huv => h.le huv.1, fun u v huv =>
    Finset.mem_erase.2 ⟨huv.2.1, h.supp _ _ huv.1⟩, even3_strip hp' hm h.even,
    fun v hv j hj => ?_, fun hd => h.dec (dec_strip hm hd)⟩⟩
  obtain ⟨hvx, hvS⟩ := Finset.mem_erase.1 hv
  have b1 := h.miss_le v hvS j hj
  -- at most one non-neighbour is new, and only when `x` is in the third part
  have b2 : miss (strip H x m hm) p (S.erase x) v j ≤ miss H p S v j +
      if p x ≠ j ∧ p x ≠ p v then 1 else 0 := by
    have c1 : (S.erase x).filter (fun u => p u = j ∧ ¬ (strip H x m hm).Adj v u) ⊆
        (S.filter fun u => p u = j ∧ ¬ H.Adj v u) ∪
          if p x ≠ j ∧ p x ≠ p v then {m v} else ∅ := by
      intro u hu
      obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      obtain ⟨hux, huS⟩ := Finset.mem_erase.1 hu1
      by_cases ha : H.Adj v u
      · have : H.Adj x v ∧ u = m v := by
          by_contra hn
          exact hu3 ⟨ha, hvx, hux, hn⟩
        have hcond : p x ≠ j ∧ p x ≠ p v :=
          ⟨fun e => hp' _ _ (hm v this.1).1 (by rw [← this.2, hu2, e]), hp' _ _ this.1⟩
        rw [ite_eq_left hcond, this.2]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huS, hu2, ha⟩)
    refine (Finset.card_le_card c1).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left ?_ _
    split_ifs <;> simp
  have b3 : gone p (S.erase x) v j = gone p S v j + if p x ≠ j ∧ p x ≠ p v then 1 else 0 := by
    unfold gone
    split_ifs with hc
    · rw [← Finset.card_insert_of_notMem (a := x)
        (s := Finset.univ.filter fun w => w ∉ S ∧ p w ≠ j ∧ p w ≠ p v) (by simp [hx])]
      congr 1
      ext w
      by_cases hw : w = x
      · subst hw; simpa using hc
      · simp [hw]
    · rw [add_zero]
      congr 1
      ext w
      by_cases hw : w = x
      · subst hw; simpa [hx] using hc
      · simp [hw]
  omega

/-- The removal of all vertices of `S` outside `F`. -/
theorem St.removeAll {H₀ : SimpleGraph W} {p : W → Fin 3} (hp : ∀ u v, H₀.Adj u v → p u ≠ p v)
    (F : Finset W) : ∀ (n : ℕ) (S : Finset W) (H : SimpleGraph W), (S \ F).card = n → F ⊆ S →
      St H₀ p H S → (∀ x ∈ S \ F, ∃ K : ℕ,
        (∀ u ∈ S, ∀ j, H₀.Adj x u → j ≠ p u → j ≠ p x →
          miss H₀ p Finset.univ u j + gone p F u j ≤ K) ∧
        ∀ j, j ≠ p x → nb H₀ p x j = ∅ ∨
          2 * K + miss H₀ p Finset.univ x j + gone p F x j ≤ (F.filter fun u => p u = j).card) →
      ∃ H', St H₀ p H' F := by
  intro n
  induction n with
  | zero =>
    intro S H hn hF h _
    have : S = F := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)).antisymm hF
    exact ⟨H, this ▸ h⟩
  | succ n ih =>
    intro S H hn hF h hK
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (S \ F).card)
    obtain ⟨K, h1, h2⟩ := hK x hx
    obtain ⟨hxS, hxF⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨H', h'⟩ := h.remove hp hF hxS K h1 h2
    have hs : S.erase x \ F = (S \ F).erase x := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    refine ih (S.erase x) H' ?_ (fun w hw => Finset.mem_erase.2 ⟨fun e => hxF (e ▸ hw), hF hw⟩) h' ?_
    · rw [hs, Finset.card_erase_of_mem hx, hn]; rfl
    · intro y hy
      rw [hs] at hy
      obtain ⟨K, k1, k2⟩ := hK y (Finset.mem_of_mem_erase hy)
      exact ⟨K, fun u hu => k1 u (Finset.mem_of_mem_erase hu), k2⟩

/-- The cited theorem, for the graph on the remaining vertices, when the three parts have the same
size. -/
theorem St.finish {H₀ H : SimpleGraph W} {p : W → Fin 3} (hp : ∀ u v, H₀.Adj u v → p u ≠ p v)
    {S : Finset W} (h : St H₀ p H S) {m : ℕ} (hm : ∀ j, (S.filter fun u => p u = j).card = m)
    (hT : ∀ H : SimpleGraph (Fin 3 × Fin m), (∀ u v, H.Adj u v → u.1 ≠ v.1) →
      (∀ v j j', j ≠ v.1 → j' ≠ v.1 → partDegree H v j = partDegree H v j') →
      (∀ v j, j ≠ v.1 → (24 / 25 + 0.008 : ℝ) * m ≤ partDegree H v j) →
      ∃ T, IsTriangleDecomposition H T)
    (hd : ∀ v ∈ S, ∀ j, j ≠ p v → (24 / 25 + 0.008 : ℝ) * m ≤ (nb H p v j).card) : Dec H₀ := by
  classical
  refine h.dec ?_
  let e : ∀ j, Fin m ≃ {u // u ∈ S.filter fun u => p u = j} := fun j =>
    (finCongr (hm j).symm).trans (S.filter fun u => p u = j).equivFin.symm
  let φ : Fin 3 × Fin m → W := fun v => (e v.1 v.2 : W)
  have hφ1 : ∀ v, p (φ v) = v.1 := fun v => (Finset.mem_filter.1 (e v.1 v.2).2).2
  have hφ2 : ∀ v, φ v ∈ S := fun v => (Finset.mem_filter.1 (e v.1 v.2).2).1
  have hφ3 : Injective φ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have : i = j := (hφ1 (i, x)).symm.trans ((congrArg p hxy).trans (hφ1 (j, y)))
    subst this
    exact congrArg _ ((e i).injective (Subtype.ext hxy))
  have hφ4 : ∀ u ∈ S, ∃ v, φ v = u := fun u hu =>
    ⟨(p u, (e (p u)).symm ⟨u, Finset.mem_filter.2 ⟨hu, rfl⟩⟩), by simp [φ]⟩
  have hdeg : ∀ v j, partDegree (H.comap φ) v j = (nb H p (φ v) j).card := by
    intro v j
    rw [partDegree, Set.ncard_eq_toFinset_card', ← Finset.card_map ⟨fun y => φ (j, y),
      fun y y' hy => congrArg Prod.snd (hφ3 hy)⟩]
    congr 1
    ext u
    simp only [Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq, SimpleGraph.comap_adj,
      mem_nb]
    constructor
    · rintro ⟨y, h1, rfl⟩
      exact ⟨hφ1 _, h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨i, y⟩, rfl⟩ := hφ4 u (h.supp _ _ h2.symm)
      have : i = j := (hφ1 (i, y)).symm.trans h1
      subst this
      exact ⟨y, h2, rfl⟩
  obtain ⟨T, hT1, hT2⟩ := hT (H.comap φ)
    (fun u v huv => by rw [← hφ1 u, ← hφ1 v]; exact hp _ _ (h.le huv))
    (fun v j j' hj hj' => by
      rw [hdeg, hdeg]
      exact h.even _ _ _ (by rwa [hφ1]) (by rwa [hφ1]))
    (fun v j hj => by
      rw [hdeg]
      exact hd _ (hφ2 v) j (by rwa [hφ1]))
  refine ⟨(fun t => t.map ⟨φ, hφ3⟩) '' T, ?_, fun u v huv => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := (SimpleGraph.isNClique_iff _).1 (hT1 t ht)
    refine (SimpleGraph.isNClique_iff _).2 ⟨?_, by simpa using h1.2⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact h1.1 ha hb fun e => hab (e ▸ rfl)
  · obtain ⟨u, rfl⟩ := hφ4 u (h.supp _ _ huv)
    obtain ⟨v, rfl⟩ := hφ4 v (h.supp _ _ huv.symm)
    obtain ⟨t, ⟨ht, hu, hv⟩, huniq⟩ := hT2 u v huv
    have hmem : ∀ (s : Finset (Fin 3 × Fin m)) w, φ w ∈ s.map ⟨φ, hφ3⟩ ↔ w ∈ s := fun s w =>
      Finset.mem_map' ⟨φ, hφ3⟩
    refine ⟨t.map ⟨φ, hφ3⟩, ⟨⟨t, ht, rfl⟩, (hmem _ _).2 hu, (hmem _ _).2 hv⟩, ?_⟩
    rintro _ ⟨⟨s, hs, rfl⟩, hu', hv'⟩
    exact congrArg _ (huniq s ⟨hs, (hmem _ _).1 hu', (hmem _ _).1 hv'⟩)

end Triangles
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
