/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessClass
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.HardnessLabels
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Membership

/-! # NP-completeness for `D = n - 1`

Three-dimensional matching reduces to the question whether a graph of the class `SparseGapOne n₀` is
Type 1. Since this class lies in `FixedGap n₀ 1`, the same reduction serves for both classes. For the
class `SparseGapTwo n₀` the empty instance is first replaced by one with a single triple. -/
@[expose] public section
noncomputable section
open Function
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace Hardness

theorem side_ne_nil (n₀ q : ℕ) (p : ℕ → ℕ → ℕ → Bool) : side n₀ q p ≠ [] :=
  List.ne_nil_of_mem ((mem_names_nine (q := q) _ _ _).2 ⟨hub, rfl⟩)

/-- The graph of the reduction for the numbers below `q` and the given triples `p`. -/
def graphOf (n₀ q : ℕ) (p : ℕ → ℕ → ℕ → Bool) : BipGraph :=
  ofLists (side n₀ q p) (side n₀ q p) (side_ne_nil _ _ _) (side_ne_nil _ _ _)
    fun c d => !relB q p c d

variable (n₀ q : ℕ) (p : ℕ → ℕ → ℕ → Bool)

theorem exists_layout : Nonempty (Layout (graphOf n₀ q p) (tgad (q := q) p) (Fin (leafNum q p))
    (Fin (n₀ + 100000 * leafNum q p))) := by
  obtain ⟨e, he⟩ : ∃ e : Fin (side n₀ q p).length ≃ Lab (Vtx (Tr q) (Fin q) (q * q))
      (Fin (leafNum q p)) (Fin (n₀ + 100000 * leafNum q p)), ∀ i, code (e i) = (side n₀ q p)[i] :=
    exists_positions code_inj (nodup_names 9 q _ _) (mem_names_nine _ _)
  have key : ∀ x y : Fin (side n₀ q p).length,
      (!relB q p (side n₀ q p)[x] (side n₀ q p)[y]) = true ↔ ¬ rel (tgad p) (e x) (e y) := by
    intro x y
    have h := relB_iff p (e x) (e y)
    rw [he, he] at h
    rw [← h, Bool.not_eq_true', Bool.not_eq_true]
  exact ⟨⟨e, e, key⟩⟩

theorem edeg_pos (w : Vtx (Tr q) (Fin q) (q * q)) : 1 ≤ edeg (tgad p) w := by
  classical
  obtain ⟨w', hw'⟩ := exists_gad (π := tπ) (ι := tι) (mem := fun t : Tr q => p t.1 t.2.1 t.2.2 = true)
    (fun v => Nat.mul_pos v.pos v.pos) w
  exact Finset.card_pos.2 ⟨w', Finset.mem_filter.2 ⟨Finset.mem_univ _, hw'⟩⟩

instance : Nonempty (Fin (leafNum q p)) := ⟨⟨0, Nat.succ_pos _⟩⟩

theorem sparseGapOne_graphOf (hn : 10 ^ 12 ≤ n₀) : (graphOf n₀ q p).SparseGapOne n₀ := by
  classical
  obtain ⟨Λ⟩ := exists_layout n₀ q p
  have hcard := Λ.card_a
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  refine Λ.sparseGapOne gad_symm (edeg_pos q p) sd sd_ne
    (ten_le_card fun i => (bijective_tr i).1) (fun w => ?_) hn ?_ ?_
  · exact card_gad_le (fun i => (bijective_tr i).1) w
  · omega
  · rw [Fintype.card_fin]
    omega

theorem three_lt_leafNum {q : ℕ} (hq : 0 < q) (p : ℕ → ℕ → ℕ → Bool) : 3 < leafNum q p := by
  have h : 0 < q * (q * q) := Nat.mul_pos hq (Nat.mul_pos hq hq)
  rw [leafNum_eq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem sparseGapTwo_graphOf {n₀ q : ℕ} (p : ℕ → ℕ → ℕ → Bool) (hn : 10 ^ 12 ≤ n₀) (hq : 0 < q) :
    (graphOf n₀ q p).SparseGapTwo n₀ := by
  classical
  obtain ⟨Λ⟩ := exists_layout n₀ q p
  refine ⟨sparseGapOne_graphOf n₀ q p hn, Λ.ncard_hubs gad_symm (fun w => ?_) ?_⟩
  · exact card_gad_le (fun i => (bijective_tr i).1) w
  · rw [Fintype.card_fin]
    exact three_lt_leafNum hq p

/-- The graph of the reduction is Type 1 if and only if some given triples cover every element of
every coordinate exactly once. -/
theorem chi_graphOf (hn : 10 ^ 12 ≤ n₀) (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete →
    G.a = G.b → G.HasClassSystem → G.chi = G.maxDeg + 1) :
    (graphOf n₀ q p).chi = (graphOf n₀ q p).maxDeg + 1 ↔
      ∃ used : Tr q → Prop, (∀ t, used t → p t.1 t.2.1 t.2.2 = true) ∧
        ∀ i v, ∃! t, used t ∧ tπ i t = v := by
  classical
  obtain ⟨Λ⟩ := exists_layout n₀ q p
  have hG := sparseGapOne_graphOf n₀ q p hn
  have hX : Fintype.card (Fin (leafNum q p)) = _ := (Fintype.card_fin _).trans (leafNum_eq p)
  constructor
  · intro h
    obtain ⟨f, h1, h2⟩ := Λ.factor_of_classSystem gad_symm (edeg_pos q p) sd sd_ne
      (square_free_of_sets gad_symm (ten_le_card fun i => (bijective_tr i).1)) card_vtx hX
      (((graphOf n₀ q p).hasAbsenceSystem_of_chi h).hasClassSystem Λ.ab)
    exact triples_of_factor bijective_tr f h1 h2
  · rintro ⟨used, h1, h2⟩
    obtain ⟨f, z, k1, k2, k3⟩ := factor_of_triples (ι := tι) used h1 h2
    refine hC _ (hG.1.2.2.1.trans (le_max_left _ _)) hG.1.1 Λ.ab ?_
    exact Λ.classSystem_of_factor gad_symm (edeg_pos q p) f z k1 k2 k3 card_vtx hX

/-! ## Three-dimensional matching -/

theorem size3_encode (S : TripleSystem) : size3 S.encode = S.q := by
  rw [size3, S.lead_encode, S.length_encode, min_eq_left (by omega)]

theorem given_encode (S : TripleSystem) (x y z : Fin S.q) :
    given S.encode x y z = true ↔ S.mem x y z := by
  classical
  rw [given, S.lead_encode, S.table_encode, entry3_cube]
  simp

theorem hasMatching_iff (S : TripleSystem) : S.HasMatching ↔
    ∃ used : Tr S.q → Prop, (∀ t, used t → given S.encode t.1 t.2.1 t.2.2 = true) ∧
      ∀ i v, ∃! t, used t ∧ tπ i t = v := by
  classical
  simp only [given_encode]
  constructor
  · rintro ⟨M, hM, h1, h2⟩
    refine ⟨fun t => t ∈ M, h1, fun i => ?_⟩
    have hinj : Set.InjOn (tπ i) (M : Set (Tr S.q)) := by
      intro t ht u hu h
      by_contra hne
      obtain ⟨k1, k2, k3⟩ := h2 t ht u hu hne
      unfold tπ at h
      split_ifs at h
      · exact k1 h
      · exact k2 h
      · exact k3 h
    have himg : M.image (tπ i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hM, Fintype.card_fin])
    intro v
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ v)
    exact ⟨t, ⟨ht, rfl⟩, fun u hu => hinj hu.1 ht hu.2⟩
  · rintro ⟨used, h1, h2⟩
    have huniq : ∀ i t u, used t → used u → tπ i t = tπ i u → t = u := fun i t u ht hu h =>
      (h2 i (tπ i u)).unique ⟨ht, h⟩ ⟨hu, rfl⟩
    refine ⟨Finset.univ.filter used, ?_, fun t ht => h1 t (Finset.mem_filter.1 ht).2,
      fun t ht u hu hne => ?_⟩
    · have : (Finset.univ.filter used).card = (Finset.univ : Finset (Fin S.q)).card := by
        refine Finset.card_bij (fun t _ => tπ 0 t) (fun _ _ => Finset.mem_univ _)
          (fun t ht u hu h => ?_) fun v _ => ?_
        · exact huniq 0 t u (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 hu).2 h
        · obtain ⟨t, ht, -⟩ := h2 0 v
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.1⟩, ht.2⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
    · have ht := (Finset.mem_filter.1 ht).2
      have hu := (Finset.mem_filter.1 hu).2
      exact ⟨fun h => hne (huniq 0 t u ht hu (by simpa [tπ] using h)),
        fun h => hne (huniq 1 t u ht hu (by simpa [tπ] using h)),
        fun h => hne (huniq 2 t u ht hu (by simpa [tπ] using h))⟩

/-- The graph of the reduction for a set of triples. -/
def graphOfTriples (S : TripleSystem) : BipGraph := graphOf n₀ S.q (given S.encode)

theorem reduce_encode (S : TripleSystem) :
    reduce n₀ S.encode = (graphOfTriples n₀ S).encode := by
  rw [reduce, size3_encode]
  exact (encode_ofLists _ _ (side_ne_nil _ _ _) (side_ne_nil _ _ _) _).symm

/-! ## The reduction without the empty instance

For `q = 0` the hubs have only one leaf each, so no vertex has degree more than three in the
complement. The class `SparseGapTwo n₀` asks for exactly two such vertices. -/

/-- The instance with one element in each of the three sets and the one possible triple. -/
def oneTriple : TripleSystem := ⟨1, fun _ _ _ => True⟩

/-- An instance with nonempty sets and the same answer: the empty instance becomes `oneTriple`. -/
def nonemptyOf (S : TripleSystem) : TripleSystem := if S.q = 0 then oneTriple else S

theorem nonemptyOf_pos (S : TripleSystem) : 0 < (nonemptyOf S).q := by
  unfold nonemptyOf
  split_ifs with h
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero h

theorem hasMatching_nonemptyOf (S : TripleSystem) :
    S.HasMatching ↔ (nonemptyOf S).HasMatching := by
  unfold nonemptyOf
  split_ifs with h
  · refine iff_of_true ⟨∅, by simp [h], by simp, by simp⟩
      ⟨{((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))}, rfl, fun _ _ => trivial, ?_⟩
    intro t ht u hu hne
    exact absurd ((Finset.mem_singleton.1 ht).trans (Finset.mem_singleton.1 hu).symm) hne
  · exact Iff.rfl

/-- The reduction on the bit strings that treats the empty instance as `oneTriple`. -/
def reduceTwo (n₀ : ℕ) (w : List Bool) : List Bool :=
  if size3 w = 0 then reduce n₀ oneTriple.encode else reduce n₀ w

theorem polyTime_reduceTwo (n₀ : ℕ) : PolyTime (reduceTwo n₀) := by
  unfold reduceTwo
  refine PolyTime.branch ?_ (PolyTime.const' _) (polyTime_reduce n₀)
  unfold size3
  with_reducible_and_instances fun_prop

theorem reduceTwo_encode (n₀ : ℕ) (S : TripleSystem) :
    reduceTwo n₀ S.encode = (graphOfTriples n₀ (nonemptyOf S)).encode := by
  rw [reduceTwo, size3_encode, nonemptyOf]
  split_ifs
  · exact reduce_encode n₀ _
  · exact reduce_encode n₀ _

end Hardness

namespace BipGraph
open Hardness

/-- The reduction gives NP-hardness for every class of inputs that contains `SparseGapOne n₀`. -/
theorem npHard_of_le {n₀ : ℕ} (hn : 10 ^ 12 ≤ n₀) (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete →
    G.a = G.b → G.HasClassSystem → G.chi = G.maxDeg + 1) (hM : ThreeDimensionalMatchingHard)
    (K : BipGraph → Prop) (hK : ∀ G, SparseGapOne n₀ G → K G) :
    NPHard (encodeIn K) (TypeOneIn K) :=
  NPHard.reduce hM
    (fun S => ⟨graphOfTriples n₀ S, hK _ (sparseGapOne_graphOf n₀ S.q (given S.encode) hn)⟩)
    (reduce n₀) (polyTime_reduce n₀) (reduce_encode n₀) fun S =>
      (hasMatching_iff S).trans (chi_graphOf n₀ S.q (given S.encode) hn hC).symm

/-- The second clause of (5c): NP-completeness for `D = n - 1` with a complement of girth at least ten
in which at most two vertices have degree more than three. -/
theorem npComplete_sparseGapOne {n₀ : ℕ} (hn : 10 ^ 12 ≤ n₀)
    (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.HasClassSystem →
      G.chi = G.maxDeg + 1) (hM : ThreeDimensionalMatchingHard) :
    NPComplete (encodeIn (SparseGapOne n₀)) (TypeOneIn (SparseGapOne n₀)) :=
  ⟨inNP_typeOneIn _, npHard_of_le hn hC hM _ fun _ h => h⟩

/-- The third clause of (5c), in which exactly two vertices of the complement have degree more than
three. -/
theorem npComplete_sparseGapTwo {n₀ : ℕ} (hn : 10 ^ 12 ≤ n₀)
    (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.HasClassSystem →
      G.chi = G.maxDeg + 1) (hM : ThreeDimensionalMatchingHard) :
    NPComplete (encodeIn (SparseGapTwo n₀)) (TypeOneIn (SparseGapTwo n₀)) :=
  ⟨inNP_typeOneIn _, NPHard.reduce hM
    (fun S => ⟨graphOfTriples n₀ (nonemptyOf S), sparseGapTwo_graphOf _ hn (nonemptyOf_pos S)⟩)
    (reduceTwo n₀) (polyTime_reduceTwo n₀) (reduceTwo_encode n₀) fun S =>
      (hasMatching_nonemptyOf S).trans ((hasMatching_iff _).trans
        (chi_graphOf n₀ (nonemptyOf S).q (given (nonemptyOf S).encode) hn hC).symm)⟩

/-- The first clause of (5c): NP-completeness for `D = n - 1`. -/
theorem npComplete_fixedGapOne {n₀ : ℕ} (hn : 10 ^ 12 ≤ n₀)
    (hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.HasClassSystem →
      G.chi = G.maxDeg + 1) (hM : ThreeDimensionalMatchingHard) :
    NPComplete (encodeIn (FixedGap n₀ 1)) (TypeOneIn (FixedGap n₀ 1)) :=
  ⟨inNP_typeOneIn _, npHard_of_le hn hC hM _ fun _ h => h.1⟩

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
end
