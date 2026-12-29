/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Algorithm
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Counting
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DirectedExamples
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Equal
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Examples
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.ExamplesStars
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.FullDegreeHalf
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Gap
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Hardness
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Palette
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Regular
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.TriangleDecomposition
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.Unequal

/-! # The main results

The number `n₀` of the whole result is `max(10¹², 2 m_T(0.008))`, where `m_T(0.008)` is the least
number `m₀` with `TriangleThreshold 0.008 m₀`. The criterion (2) is put together from the cases of equal and of unequal sides, and the
clauses of parts (3) to (7) are taken from their modules. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear
open BipGraph

section
variable {n₀ : ℕ} (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀)
include hP hn

/-- Sufficiency in the criterion (2), for all side sizes. -/
theorem type_one_of_absence (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete)
    (h : G.HasAbsenceSystem) : G.chi = G.maxDeg + 1 := by
  rcases lt_trichotomy G.a G.b with hab | hab | hab
  · exact type_one_of_absence_lt hP hn G hN hG hab h
  · exact type_one_of_absence_equal hP hn G hN hG hab h
  · exact type_one_of_absence_gt hP hn G hN hG hab h

/-- The criterion (2) as an equivalence. -/
theorem type_one_iff (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete) :
    G.chi = G.maxDeg + 1 ↔ G.HasAbsenceSystem :=
  ⟨G.hasAbsenceSystem_of_chi, type_one_of_absence hP hn G hN hG⟩

/-- Part (4a). -/
theorem type_one_of_shortfall (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete)
    (hab : G.a = G.b) (h2 : G.maxDeg + 2 ≤ G.a) (h : G.a - G.maxDeg - 1 ≤ G.shortfall) :
    G.chi = G.maxDeg + 1 :=
  type_one_of_classSystem hP hn G hN hG hab (hasClassSystem_of_shortfall hab hG h2 h)

/-- Part (4c). -/
theorem type_one_iff_of_full_degree (G : BipGraph) (hN : n₀ ≤ G.N) (hG : G.NearComplete)
    (hab : G.a = G.b) (hD : G.maxDeg = G.a) :
    G.chi = G.a + 1 ↔ G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph := by
  constructor
  · intro h
    exact le_of_hasClassSystem hab hD
      ((G.hasAbsenceSystem_of_chi (h.trans (by rw [hD]))).hasClassSystem hab)
  · intro h
    exact (type_one_of_classSystem hP hn G hN hG hab
      (hasClassSystem_of_full_degree hab hG hD h)).trans (by rw [hD])

end

/-- The whole result: parts (1) to (7), with one number `n₀ = max(10¹², 2 m_T(0.008))`, where
`m_T(0.008)` is the least `m₀` with `TriangleThreshold 0.008 m₀`. The hypothesis `hM` is the cited
NP-hardness of three-dimensional matching. The cited theorem on triangle decompositions is proved,
as `tripartiteTriangleDecomposition`, from Corollary 1.6 of Barber, Kühn, Lo, Osthus and Taylor.
For a bipartite graph `G` with sides `A` and `B`: `G.a = |A|`, `G.b = |B|`, `G.N` is the larger of
the two, `G.maxDeg = D`, `G.chi = χ''(G)` and `G.compl = J`. -/
theorem near_complete_bipartite_colouring (hM : ThreeDimensionalMatchingHard) :
    ∃ n₀ : ℕ,
    -- The value of `n₀`, where `mT` is the number `m_T(0.008)`.
    (∃ mT : ℕ, IsLeast {m₀ : ℕ | TriangleThreshold 0.008 m₀} mT ∧ n₀ = max (10 ^ 12) (2 * mT)) ∧
    -- (1) The palette theorem.
    (∀ G : BipGraph, n₀ ≤ G.N → ∀ (q : ℕ) (P : G.V → Finset (Fin q)),
      G.PaletteHypotheses q P → G.RealisesAbsences q P) ∧
    -- (2) The criterion.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete →
      (G.HasAbsenceSystem → G.chi = G.maxDeg + 1) ∧
      (¬ G.HasAbsenceSystem → G.chi = G.maxDeg + 2)) ∧
    -- (3) Unequal sides: Type 1 outside the exceptional case, and the test by directed graphs.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a < G.b →
      (¬ (G.b = G.a + 1 ∧ G.maxDeg = G.a) → G.chi = G.maxDeg + 1) ∧
      (G.b = G.a + 1 → G.maxDeg = G.a → (∀ x, G.deg (Sum.inl x) = G.maxDeg) →
        (G.chi = G.maxDeg + 1 ↔ G.HasMissingDigraph))) ∧
    -- Both outcomes occur in this last case for arbitrarily large `N`.
    (∀ m : ℕ, ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 1) ∧
    (∀ m : ℕ, ∃ G : BipGraph, m ≤ G.N ∧ G.NearComplete ∧ G.b = G.a + 1 ∧ G.maxDeg = G.a ∧
      (∀ x, G.deg (Sum.inl x) = G.maxDeg) ∧ G.chi = G.maxDeg + 2) ∧
    -- (4) and (5a) Equal sides of size `n = G.a`.
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b →
      -- (4a)
      (G.maxDeg + 2 ≤ G.a → G.a - G.maxDeg - 1 ≤ G.shortfall → G.chi = G.maxDeg + 1) ∧
      -- (4b), the packing and the case without 4-cycles
      (G.maxDeg + 2 ≤ G.a → G.shortfall ≤ G.a - G.maxDeg - 2 → G.chi = G.maxDeg + 1 →
        HasBicliquePacking G.compl.graph (G.a - G.maxDeg - 1 - G.shortfall)) ∧
      (G.maxDeg + 2 ≤ G.a → SquareFree G.compl.graph →
        (G.chi = G.maxDeg + 1 ↔ G.a - G.maxDeg - 1 ≤ G.shortfall)) ∧
      -- (4c)
      (G.maxDeg = G.a →
        (G.chi = G.a + 1 ↔ G.a ≤ G.compl.edgeCount + matchingNumber G.compl.graph)) ∧
      -- (4d)
      (G.a ≤ G.shortfall → G.chi = G.maxDeg + 1) ∧
      -- (5a)
      (G.maxDeg + 1 = G.a → (∀ v, (G.deficiency v : ℚ) ≤ G.shortfall / 2) →
        G.chi = G.maxDeg + 1)) ∧
    -- (4b), the examples: for every `h ≥ 2` and all large `n`.
    (∀ h : ℕ, 2 ≤ h → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + h = n ∧ G.shortfall = h - 2 ∧
      SquareFree G.compl.graph ∧ G.chi = G.maxDeg + 2) ∧
    -- (5b) For every even `d ≥ 6` and all large `n`, and hence no constant above `1/2` suffices.
    (∀ d : ℕ, Even d → 6 ≤ d → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∃ v, G.deficiency v = d / 2 + 3 ∧ ∀ w, w ≠ v → G.deficiency w ≤ d / 2) ∧
      G.chi = G.maxDeg + 2) ∧
    (∀ c : ℝ, 1 / 2 < c → ∃ d n₁ : ℕ, 0 < d ∧ ∀ n : ℕ, n₁ ≤ n → ∃ G : BipGraph,
      G.NearComplete ∧ G.a = n ∧ G.b = n ∧ G.maxDeg + 1 = n ∧ G.shortfall = d ∧
      (∀ v, (G.deficiency v : ℝ) ≤ c * d) ∧ G.chi = G.maxDeg + 2) ∧
    -- (5c) `SparseGapOne` allows at most two vertices of degree more than 3 in `J`, and `SparseGapTwo`
    -- asks for exactly two.
    NPComplete (BipGraph.encodeIn (BipGraph.FixedGap n₀ 1))
      (BipGraph.TypeOneIn (BipGraph.FixedGap n₀ 1)) ∧
    NPComplete (BipGraph.encodeIn (BipGraph.SparseGapOne n₀))
      (BipGraph.TypeOneIn (BipGraph.SparseGapOne n₀)) ∧
    NPComplete (BipGraph.encodeIn (BipGraph.SparseGapTwo n₀))
      (BipGraph.TypeOneIn (BipGraph.SparseGapTwo n₀)) ∧
    -- (6a) The case `h = 1` is the first clause of (5c).
    (∀ h : ℕ, h ≠ 1 → InP (BipGraph.encodeIn (BipGraph.FixedGap n₀ h))
      (BipGraph.TypeOneIn (BipGraph.FixedGap n₀ h))) ∧
    -- (6b)
    (∀ G : BipGraph, n₀ ≤ G.N → G.a = G.b → ∀ k : ℕ, (∀ v, G.compl.deg v = k) →
      (k : ℚ) ≤ G.a / 100 →
      (G.chi = G.a - k + 1 ↔ HasBicliquePartition G.compl.graph (G.a - k + 1))) ∧
    (∀ t : ℝ, 0 < t → t < 1 → NPComplete (BipGraph.encodeIn (BipGraph.RegularComplement n₀ t))
      (BipGraph.TypeOneIn (BipGraph.RegularComplement n₀ t))) ∧
    -- (7)
    (∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → ∃ k : ℕ, G.IsCountingBound k ∧
      IsLeast {k : ℕ | HasDistinguishingColouring G.graph k} k ∧
      (2 ≤ G.a → (G.a : ℚ) < 995 / 1000 * G.b →
        (G.degreeCount G.maxDeg = 1 → k = G.maxDeg) ∧
        (G.degreeCount G.maxDeg ≠ 1 → k = G.maxDeg + 1))) := by
  have h0 := tripartiteTriangleDecomposition 0.008 (by norm_num)
  obtain ⟨mT, hmT⟩ : ∃ m, IsLeast {m₀ : ℕ | TriangleThreshold 0.008 m₀} m :=
    ⟨sInf _, Nat.sInf_mem h0, fun _ h => Nat.sInf_le h⟩
  have hP : PaletteBound (max (10 ^ 12) (2 * mT)) := paletteBound_of_threshold hmT.1
  have hn : 10 ^ 12 ≤ max (10 ^ 12) (2 * mT) := le_max_left _ _
  have hv : ∃ m : ℕ, IsLeast {m₀ : ℕ | TriangleThreshold 0.008 m₀} m ∧
      max (10 ^ 12) (2 * mT) = max (10 ^ 12) (2 * m) := ⟨mT, hmT, rfl⟩
  generalize max (10 ^ 12) (2 * mT) = n₀ at hP hn hv
  have hC : ∀ G : BipGraph, n₀ ≤ G.N → G.NearComplete → G.a = G.b → G.HasClassSystem →
      G.chi = G.maxDeg + 1 := fun G hN hG hab h => type_one_of_classSystem hP hn G hN hG hab h
  refine ⟨n₀, hv, hP, ?_, ?_, exists_directed_type_one hP hn, exists_directed_type_two,
    ?_, fun h hh => square_free_type_two_examples h hh, fun d hd h6 => half_deficiency_type_two_examples d hd h6, no_constant_above_half,
    npComplete_fixedGapOne hn hC hM, npComplete_sparseGapOne hn hC hM,
    npComplete_sparseGapTwo hn hC hM, ?_, ?_,
    fun t h0 h1 => npComplete_regularComplement hP hn hM t h0 h1,
    fun G hN hG => distinguishing hP hn G hN hG⟩
  · -- (2)
    intro G hN hG
    refine ⟨type_one_of_absence hP hn G hN hG, fun h => ?_⟩
    exact G.chi_eq_or.resolve_left fun h1 => h (G.hasAbsenceSystem_of_chi h1)
  · -- (3)
    intro G hN hG hab
    refine ⟨type_one_of_lt hP hn G hN hG hab, fun hb hD hA => ?_⟩
    rw [type_one_iff hP hn G hN hG, hasAbsenceSystem_iff_hasMissingDigraph G hb hD hA]
  · -- (4) and (5a)
    intro G hN hG hab
    refine ⟨type_one_of_shortfall hP hn G hN hG hab, fun _ _ h => packing_of_type_one G hab h,
      fun h2 hs => ⟨fun h => ?_, type_one_of_shortfall hP hn G hN hG hab h2⟩,
      type_one_iff_of_full_degree hP hn G hN hG hab, fun h => ?_, fun hD hh => ?_⟩
    · have := hs.packing_eq_zero (packing_of_type_one G hab h)
      omega
    · exact hC G hN hG hab (hasClassSystem_of_le_shortfall hab hG h)
    · exact hC G hN hG hab (hasClassSystem_of_half hab hD hh)
  · -- (6a)
    exact fun h hh => inP_typeOneIn hn hC (type_one_of_shortfall hP hn)
      (type_one_iff_of_full_degree hP hn) h hh
  · -- (6b), the criterion
    exact fun G hN hab k hk h => chi_eq_iff_partition hP hn G hN hab k hk h

/-! ## Statements without a cited theorem -/

/-- The total chromatic number of a bipartite graph is `D + 1` or `D + 2`. If it is `D + 1`, the
graph has an absence system. -/
theorem type_one_or_two (G : BipGraph) :
    (G.chi = G.maxDeg + 1 ∨ G.chi = G.maxDeg + 2) ∧
      (G.chi = G.maxDeg + 1 → G.HasAbsenceSystem) :=
  ⟨G.chi_eq_or, G.hasAbsenceSystem_of_chi⟩

/-- For equal sides of size `n`, the shortfall `d = nD - e(G)` is the sum of the deficiencies over
`A`, and also over `B`. -/
theorem shortfall_eq_sum (G : BipGraph) (h : G.a = G.b) :
    G.shortfall = ∑ x : Fin G.a, G.deficiency (Sum.inl x) ∧
      G.shortfall = ∑ y : Fin G.b, G.deficiency (Sum.inr y) :=
  G.shortfall_eq h

end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
