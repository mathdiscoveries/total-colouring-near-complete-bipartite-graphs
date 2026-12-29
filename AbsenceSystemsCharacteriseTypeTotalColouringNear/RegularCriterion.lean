/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Classes

/-! # The partition criterion for a regular bipartite complement

Let `G` have equal sides of size `n ≥ n₀`, where `10¹² ≤ n₀` and `PaletteBound n₀` holds. If all
vertices of `J` have the same degree `k ≤ n / 100`, then no vertex has a unit. So `G` is Type 1
exactly if there is a proper vertex colouring with `n - k + 1` colours in which every class has
equally many vertices on the two sides, and the nonempty classes of such a colouring are the parts of
a partition into sets that induce a `K_{s,s}` in `J`. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open Function

namespace BipGraph
variable {G : BipGraph}

/-- A proper vertex colouring with `m` colours in which every class has equally many vertices on the
two sides. -/
def HasBalancedColouring (G : BipGraph) (m : ℕ) : Prop :=
  ∃ f : G.V → Fin m, (∀ x y, G.adj x y → f (Sum.inl x) ≠ f (Sum.inr y)) ∧
    ∀ c, G.ownA f c = G.ownB f c

theorem maxDeg_of_regular (hab : G.a = G.b) {k : ℕ} (hk : ∀ v, G.compl.deg v = k) :
    G.maxDeg = G.a - k ∧ k ≤ G.a ∧ ∀ v, G.deg v = G.a - k := by
  have h : ∀ v, G.deg v + k = G.a := by
    rintro (x | y)
    · have := G.compl_deg_inl x; rw [hk (Sum.inl x)] at this; omega
    · have := G.compl_deg_inr y; rw [hk (Sum.inr y)] at this; omega
  have h0 := h (Sum.inl ⟨0, G.a_pos⟩)
  have h1 : ∀ v, G.deg v = G.a - k := fun v => by have := h v; omega
  exact ⟨G.maxDeg_eq (fun v => (h1 v).le) _ (h1 (Sum.inl ⟨0, G.a_pos⟩)), by omega, h1⟩

/-- For a regular bipartite complement of small degree, Type 1 is equivalent to the existence of a
balanced colouring with `n - k + 1` colours. -/
theorem chi_eq_iff_balanced {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (hN : n₀ ≤ G.N)
    (hab : G.a = G.b) {k : ℕ} (hk : ∀ v, G.compl.deg v = k) (h : 100 * k ≤ G.a) :
    G.chi = G.a - k + 1 ↔ G.HasBalancedColouring (G.a - k + 1) := by
  classical
  obtain ⟨hD, hka, hdeg⟩ := maxDeg_of_regular hab hk
  have hNa : G.N = G.a := by unfold N; omega
  unfold HasBalancedColouring
  rw [← hD]
  constructor
  · intro h1
    obtain ⟨f, S, hf, -, hS, hb⟩ := (G.hasAbsenceSystem_of_chi h1).hasClassSystem hab
    have hS0 : ∀ v, S v = ∅ := fun v => by
      have := hS v
      have h0 : G.deficiency v = 0 := by unfold deficiency; rw [hdeg, hD, Nat.sub_self]
      exact Finset.card_eq_zero.1 (Nat.le_zero.1 (this.trans h0.le))
    refine ⟨f, proper_iff.1 hf, fun c => ?_⟩
    have := hb c
    simpa [holdA, holdB, hS0] using this
  · rintro ⟨f, hf, hb⟩
    have hA : ∀ c, G.ownA f c ≤ k := by
      intro c
      rcases Nat.eq_zero_or_pos (G.ownA f c) with h0 | h0
      · omega
      · rw [hb] at h0
        obtain ⟨y, hy⟩ := Finset.card_pos.1 h0
        rw [← hk (Sum.inr y), compl_deg_inr']
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
        exact fun ha => hf x y ha (hx.trans hy.symm)
    refine type_one_of_realised (P := fun v => {f v}) (f := f) (proper_iff.2 hf)
      (fun v => Finset.mem_singleton_self _) (hP G hN _ _ ?_)
    have eA : ∀ c, G.absentA (fun v => ({f v} : Finset (Fin (G.maxDeg + 1)))) c = G.ownA f c := by
      intro c
      unfold absentA ownA
      congr 1
      ext x
      simp [eq_comm]
    have eB : ∀ c, G.absentB (fun v => ({f v} : Finset (Fin (G.maxDeg + 1)))) c = G.ownB f c := by
      intro c
      unfold absentB ownB
      congr 1
      ext x
      simp [eq_comm]
    have q1 : ((G.a - k : ℕ) : ℚ) = G.a - k := by push_cast [hka]; ring
    have q2 : (100 * k : ℚ) ≤ G.a := by exact_mod_cast h
    have q3 : (10 ^ 12 : ℚ) ≤ G.a := by
      rw [← hNa]; exact_mod_cast hn.trans hN
    have q4 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have small : ∀ m : ℕ, m ≤ k → (m : ℚ) ≤ G.N / 70 := by
      intro m hm
      have : (m : ℚ) ≤ k := by exact_mod_cast hm
      rw [hNa]
      linarith
    refine ⟨fun v => ?_, by omega, ?_, fun v => ?_, fun c => ?_, ∅, ?_, fun c _ => ⟨?_, ?_⟩, ?_⟩
    · rw [hdeg, hNa, q1]; linarith
    · rw [hNa, hD, Nat.cast_add, q1]; push_cast; linarith
    · rw [Finset.card_singleton, hdeg, hD]; omega
    · rw [eA, eB, hb, hab]
    · rw [Finset.card_empty]; push_cast; rw [hNa]; linarith
    · rw [eA]; exact small _ (hA c)
    · rw [eB, ← hb]; exact small _ (hA c)
    · simp

/-! ## Partitions into sets that induce balanced complete bipartite graphs -/

/-- In `J` a set that induces some `K_{s,s}` with `s ≥ 1` has `s` vertices on each side, and all
pairs across the sides are edges of `J`. -/
theorem sides_of_iso {U : Finset G.V} {s : ℕ} (hs : 1 ≤ s)
    (φ : G.compl.graph.induce (U : Set G.V) ≃g completeBipartiteGraph (Fin s) (Fin s)) :
    (∀ x y, Sum.inl x ∈ U → Sum.inr y ∈ U → ¬ G.adj x y) ∧
      (Finset.univ.filter fun x : Fin G.a => Sum.inl x ∈ U).card = s ∧
      (Finset.univ.filter fun y : Fin G.b => Sum.inr y ∈ U).card = s := by
  classical
  let z : Fin s := ⟨0, hs⟩
  -- the side of a vertex of `U` is determined by its side in `K_{s,s}`
  let ψ : Fin s ⊕ Fin s → G.V := fun i => (φ.symm i).1
  have hψU : ∀ i, ψ i ∈ U := fun i => (φ.symm i).2
  have hψi : Injective ψ := fun i j h => φ.symm.injective (Subtype.ext h)
  have hψs : ∀ v ∈ U, ∃ i, ψ i = v := fun v hv => ⟨φ ⟨v, hv⟩, by simp [ψ]⟩
  have hadj : ∀ i j, G.compl.graph.Adj (ψ (Sum.inl i)) (ψ (Sum.inr j)) := fun i j => by
    have : (completeBipartiteGraph (Fin s) (Fin s)).Adj (Sum.inl i) (Sum.inr j) := by simp
    exact φ.symm.map_adj_iff.2 this
  have ne : ∀ u v : G.V, G.compl.graph.Adj u v → u.isLeft = !v.isLeft := by
    rintro (x | y) (x' | y') h
    · exact absurd h G.compl.graph_adj_ll
    · rfl
    · rfl
    · exact absurd h G.compl.graph_adj_rr
  have hr : ∀ j, (ψ (Sum.inr j)).isLeft = !(ψ (Sum.inl z)).isLeft := fun j => by
    rw [ne _ _ (hadj z j), Bool.not_not]
  have hl : ∀ i, (ψ (Sum.inl i)).isLeft = (ψ (Sum.inl z)).isLeft := fun i => by
    rw [ne _ _ (hadj i z), hr, Bool.not_not]
  have cardL : ∀ (g : Fin s → G.V), Injective g → (∀ v, v ∈ U ∧ v.isLeft = true ↔ ∃ i, g i = v) →
      (Finset.univ.filter fun x : Fin G.a => Sum.inl x ∈ U).card = s := by
    intro g hg h
    have : (Finset.univ.filter fun x : Fin G.a => Sum.inl x ∈ U).map ⟨Sum.inl, Sum.inl_injective⟩ =
        Finset.univ.map ⟨g, hg⟩ := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Embedding.coeFn_mk]
      rw [← h v]
      rcases v with x | y <;> simp
    have := congrArg Finset.card this
    simpa using this
  have cardR : ∀ (g : Fin s → G.V), Injective g → (∀ v, v ∈ U ∧ v.isLeft = false ↔ ∃ i, g i = v) →
      (Finset.univ.filter fun x : Fin G.b => Sum.inr x ∈ U).card = s := by
    intro g hg h
    have : (Finset.univ.filter fun x : Fin G.b => Sum.inr x ∈ U).map ⟨Sum.inr, Sum.inr_injective⟩ =
        Finset.univ.map ⟨g, hg⟩ := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Embedding.coeFn_mk]
      rw [← h v]
      rcases v with x | y <;> simp
    have := congrArg Finset.card this
    simpa using this
  have il : Injective fun i => ψ (Sum.inl i) := hψi.comp Sum.inl_injective
  have ir : Injective fun i => ψ (Sum.inr i) := hψi.comp Sum.inr_injective
  have cl : ∀ b, (ψ (Sum.inl z)).isLeft = b → ∀ v, v ∈ U ∧ v.isLeft = b ↔
      ∃ i, ψ (Sum.inl i) = v := by
    intro b hb v
    constructor
    · rintro ⟨hv, hv'⟩
      obtain ⟨i | i, rfl⟩ := hψs v hv
      · exact ⟨i, rfl⟩
      · rw [hr, hb] at hv'; cases b <;> simp at hv'
    · rintro ⟨i, rfl⟩
      exact ⟨hψU _, (hl i).trans hb⟩
  have cr : ∀ b, (ψ (Sum.inl z)).isLeft = !b → ∀ v, v ∈ U ∧ v.isLeft = b ↔
      ∃ i, ψ (Sum.inr i) = v := by
    intro b hb v
    constructor
    · rintro ⟨hv, hv'⟩
      obtain ⟨i | i, rfl⟩ := hψs v hv
      · rw [hl, hb] at hv'; cases b <;> simp at hv'
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hψU _, by rw [hr, hb, Bool.not_not]⟩
  refine ⟨fun x y hx hy => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hψs _ hx
    obtain ⟨j, hj⟩ := hψs _ hy
    have : G.compl.graph.Adj (Sum.inl x) (Sum.inr y) := by
      rcases i with i | i <;> rcases j with j | j
      · have h1 := hl i; have h2 := hl j; rw [hi] at h1; rw [hj, ← h1] at h2; simp at h2
      · exact hi ▸ hj ▸ hadj i j
      · exact hi ▸ hj ▸ (hadj j i).symm
      · have h1 := hr i; have h2 := hr j; rw [hi] at h1; rw [hj, ← h1] at h2; simp at h2
    exact G.compl.graph_adj_lr.1 this
  · cases hb : (ψ (Sum.inl z)).isLeft
    · exact cardL _ ir (cr true (by rw [hb]; rfl))
    · exact cardL _ il (cl true hb)
  · cases hb : (ψ (Sum.inl z)).isLeft
    · exact cardR _ il (cl false hb)
    · exact cardR _ ir (cr false (by rw [hb]; rfl))

/-- The fibres of a balanced colouring, and conversely the parts of a partition numbered by
different colours. -/
theorem hasBicliquePartition_iff (m : ℕ) :
    HasBicliquePartition G.compl.graph m ↔ G.HasBalancedColouring m := by
  classical
  constructor
  · rintro ⟨Q, hQ, hU⟩
    obtain ⟨e⟩ : Nonempty ({U // U ∈ Q.parts} ↪ Fin m) :=
      Embedding.nonempty_of_card_le (by simpa using hQ)
    let p : G.V → {U // U ∈ Q.parts} := fun v => ⟨Q.part v, Q.part_mem.2 (Finset.mem_univ v)⟩
    have hp : ∀ v (U : {U // U ∈ Q.parts}), p v = U ↔ v ∈ U.1 := by
      intro v U
      constructor
      · rintro rfl; exact Q.mem_part (Finset.mem_univ v)
      · exact fun h => Subtype.ext (Q.part_eq_of_mem U.2 h)
    refine ⟨fun v => e (p v), fun x y hxy h => ?_, fun c => ?_⟩
    · have h := e.injective h
      obtain ⟨s, hs, ⟨φ⟩⟩ := hU _ (p (Sum.inl x)).2
      exact (sides_of_iso (G := G) hs φ).1 x y ((hp _ _).1 rfl) ((hp _ _).1 h.symm) hxy
    · by_cases hc : ∃ U, e U = c
      · obtain ⟨U, rfl⟩ := hc
        obtain ⟨s, hs, ⟨φ⟩⟩ := hU _ U.2
        obtain ⟨-, h1, h2⟩ := sides_of_iso (G := G) hs φ
        simp only [ownA, ownB, e.injective.eq_iff, hp]
        convert h1.trans h2.symm <;> exact Iff.rfl
      · have h0 : ∀ U, e U ≠ c := fun U hU => hc ⟨U, hU⟩
        simp [ownA, ownB, h0]
  · rintro ⟨f, hf, hb⟩
    let fib : Fin m → Finset G.V := fun c => Finset.univ.filter fun v => f v = c
    let Q : Finpartition (Finset.univ : Finset G.V) := Finpartition.ofExistsUnique
      ((Finset.univ.image fib).erase ∅) (fun _ _ => Finset.subset_univ _) (fun v _ => by
        refine ⟨fib (f v), ⟨Finset.mem_erase.2 ⟨Finset.nonempty_iff_ne_empty.1 ⟨v, by simp [fib]⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp [fib]⟩, ?_⟩
        rintro U ⟨hU, hv⟩
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hU)
        rw [(Finset.mem_filter.1 hv).2]) (Finset.notMem_erase _ _)
    refine ⟨Q, ?_, fun U hU => ?_⟩
    · refine (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_image_le.trans ?_)
      simp
    · have hU' : U ∈ (Finset.univ.image fib).erase ∅ := hU
      obtain ⟨hne, hU'⟩ := Finset.mem_erase.1 hU'
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hU'
      have hc := hb c
      have eA : Fintype.card {x : Fin G.a // f (Sum.inl x) = c} = G.ownA f c :=
        Fintype.card_subtype _
      have eB : Fintype.card {x : Fin G.b // f (Sum.inr x) = c} = G.ownA f c :=
        (Fintype.card_subtype _).trans hc.symm
      have hpos : 1 ≤ G.ownA f c := by
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have hv := (Finset.mem_filter.1 hv).2
        rcases v with x | y
        · exact Finset.card_pos.2 ⟨x, by simpa using hv⟩
        · rw [hc]; exact Finset.card_pos.2 ⟨y, by simpa using hv⟩
      let eA' := Fintype.equivFinOfCardEq eA
      let eB' := Fintype.equivFinOfCardEq eB
      let split : {v // v ∈ ((fib c : Finset G.V) : Set G.V)} ≃
          {x : Fin G.a // f (Sum.inl x) = c} ⊕ {x : Fin G.b // f (Sum.inr x) = c} :=
        { toFun := fun v => match v with
            | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, (Finset.mem_filter.1 h).2⟩
            | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, (Finset.mem_filter.1 h).2⟩
          invFun := Sum.elim (fun x => ⟨Sum.inl x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩)
            fun y => ⟨Sum.inr y.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := by rintro ⟨x | y, h⟩ <;> rfl
          right_inv := by rintro (x | y) <;> rfl }
      refine ⟨G.ownA f c, hpos, ⟨⟨split.trans (Equiv.sumCongr eA' eB'), ?_⟩⟩⟩
      have cross : ∀ x y, f (Sum.inl x) = c → f (Sum.inr y) = c → ¬ G.adj x y :=
        fun x y hx hy ha => hf x y ha (hx.trans hy.symm)
      have hm : ∀ v, v ∈ ((fib c : Finset G.V) : Set G.V) → f v = c := fun v hv => by
        simpa [fib] using hv
      rintro ⟨x | y, h⟩ ⟨x' | y', h'⟩
      · refine iff_of_false ?_ fun h => G.compl.graph_adj_ll h
        change ¬ (completeBipartiteGraph _ _).Adj (Sum.inl _) (Sum.inl _)
        simp
      · refine iff_of_true ?_ (G.compl.graph_adj_lr.2 (cross x y' (hm _ h) (hm _ h')))
        change (completeBipartiteGraph _ _).Adj (Sum.inl _) (Sum.inr _)
        simp
      · refine iff_of_true ?_ (G.compl.graph_adj_rl.2 (cross x' y (hm _ h') (hm _ h)))
        change (completeBipartiteGraph _ _).Adj (Sum.inr _) (Sum.inl _)
        simp
      · refine iff_of_false ?_ fun h => G.compl.graph_adj_rr h
        change ¬ (completeBipartiteGraph _ _).Adj (Sum.inr _) (Sum.inr _)
        simp

/-- The first sentence of (6b). -/
theorem chi_eq_iff_partition {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph)
    (hN : n₀ ≤ G.N) (hab : G.a = G.b) (k : ℕ) (hk : ∀ v, G.compl.deg v = k)
    (h : (k : ℚ) ≤ G.a / 100) :
    G.chi = G.a - k + 1 ↔ HasBicliquePartition G.compl.graph (G.a - k + 1) := by
  rw [hasBicliquePartition_iff]
  refine chi_eq_iff_balanced hP hn hN hab hk ?_
  have : (100 * k : ℚ) ≤ G.a := by linarith
  exact_mod_cast this

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
