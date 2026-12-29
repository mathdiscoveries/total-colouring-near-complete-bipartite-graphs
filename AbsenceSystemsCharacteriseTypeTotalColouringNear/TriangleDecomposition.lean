/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Defs
public import BKLOT.Thm11

/-! # The cited theorem on triangle decompositions, proved

`TripartiteTriangleDecomposition` follows from Corollary 1.6 of Barber, Kühn, Lo, Osthus and Taylor
for triangles, as stated in `BKLOT.cor16_ablp`. Theorem 1.3 of Allsop, Bowtell, Lesgourgues and
Petrova gives a positive margin below `0.769`. Traverso Gianini’s Lean proof in
`PartiteFractional/Numerics.lean` takes `η = 1/20000`, giving the bound `0.769 - 1/20000`
used in `BKLOT.cor16_ablp`. Its threshold is below `24/25`.
The graph on `Fin 3 × Fin m` has the parts `{i} × Fin m`, and a decomposition whose triangles
pairwise share at most one vertex has exactly one triangle through each edge. -/
@[expose] public section
open Finset
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
namespace TriangleDecomposition

variable {m : ℕ} (H : SimpleGraph (Fin 3 × Fin m)) [DecidableRel H.Adj]

/-- The neighbours of `v` in the part `j`, counted as a finset, are `partDegree H v j` many. -/
theorem card_part_eq (v : Fin 3 × Fin m) (j : Fin 3) :
    #{u | u.1 = j ∧ H.Adj v u} = partDegree H v j := by
  unfold partDegree
  rw [← Set.ncard_coe_finset]
  have : ((({u | u.1 = j ∧ H.Adj v u} : Finset (Fin 3 × Fin m))) : Set (Fin 3 × Fin m)) =
      Prod.mk j '' {y : Fin m | H.Adj v (j, y)} := by
    ext ⟨a, b⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨b, h, rfl, rfl⟩
    · rintro ⟨y, h, rfl, rfl⟩
      exact ⟨rfl, h⟩
  rw [this, Set.ncard_image_of_injective _ (Prod.mk_right_injective j)]

/-- The same count with the two conditions the other way round. -/
theorem degTo_eq (v : Fin 3 × Fin m) (j : Fin 3) :
    ABLP.degTo H Prod.fst v j = partDegree H v j := by
  rw [← card_part_eq]
  unfold ABLP.degTo
  congr 1
  ext u
  simp [and_comm]

/-- Each part has `m` vertices. -/
theorem card_part (i : Fin 3) : #{v : Fin 3 × Fin m | v.1 = i} = m := by
  have : ({v : Fin 3 × Fin m | v.1 = i} : Finset (Fin 3 × Fin m)) = {i} ×ˢ univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [this, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

theorem succ_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

theorem pred_ne (i : Fin 3) : i - 1 ≠ i := by
  fin_cases i <;> decide

/-- A decomposition in the sense of `BKLOT` is one in the sense of this package. -/
theorem isTriangleDecomposition_of {D : Finset (Finset (Fin 3 × Fin m))}
    (hD : BKLOT.IsTriangleDecomp H D) : IsTriangleDecomposition H (D : Set _) := by
  obtain ⟨hsub, hinter, hcover⟩ := hD
  refine ⟨fun t ht => (SimpleGraph.mem_cliqueFinset_iff.1 (hsub ht)), fun u v huv => ?_⟩
  have he : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
  obtain ⟨t, ht, hte⟩ := hcover _ he
  have hin : ∀ w ∈ s(u, v), w ∈ t := (Finset.mem_filter.1 hte).2
  have hu : u ∈ t := hin u (Sym2.mem_mk_left u v)
  have hv : v ∈ t := hin v (Sym2.mem_mk_right u v)
  refine ⟨t, ⟨ht, hu, hv⟩, ?_⟩
  rintro t' ⟨ht', hu', hv'⟩
  by_contra hne
  have h1 := hinter t' ht' t ht hne
  have h2 : ({u, v} : Finset _) ⊆ t' ∩ t := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.2 ⟨hu', hu⟩
    · exact mem_inter.2 ⟨hv', hv⟩
  have h3 := card_le_card h2
  rw [card_pair huv.ne] at h3
  omega

end TriangleDecomposition

open TriangleDecomposition in
/-- **The cited theorem on triangle decompositions**, from `BKLOT.cor16_ablp`. -/
theorem tripartiteTriangleDecomposition : TripartiteTriangleDecomposition := by
  intro γ hγ
  set ε : ℝ := 24 / 25 + γ - (769 / 1000 - 1 / 20000) with hε
  obtain ⟨n₀, hn₀⟩ := BKLOT.cor16_ablp ε (by rw [hε]; linarith)
  refine ⟨n₀, fun m hm H hpart hdeg hmin => ?_⟩
  classical
  have hδ : (769 / 1000 - 1 / 20000 : ℝ) + ε = 24 / 25 + γ := by rw [hε]; ring
  obtain ⟨D, hD⟩ := hn₀ (Fin 3 × Fin m) H Prod.fst m hm (by
    refine ⟨hpart, fun v => ?_, card_part, fun v i hi => ?_⟩
    · rw [degTo_eq, degTo_eq]
      exact hdeg v _ _ (succ_ne _) (pred_ne _)
    · rw [hδ, card_part_eq]
      exact hmin v i hi)
  exact ⟨_, isTriangleDecomposition_of H hD⟩

end AbsenceSystemsCharacteriseTypeTotalColouringNear
