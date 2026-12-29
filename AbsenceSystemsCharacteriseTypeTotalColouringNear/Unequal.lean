/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalGap
public import AbsenceSystemsCharacteriseTypeTotalColouringNear.UnequalReserve

/-! # Unequal sides

Assume near-completeness, `10¹² ≤ n₀ ≤ N` and `PaletteBound n₀`. For `|A| < |B|` we prove
Type 1 except possibly when `|B| = |A| + 1` and `D = |A|`. For either ordering of unequal
sides, an absence system suffices for Type 1. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear

namespace BipGraph
variable {n₀ : ℕ}

/-- If some vertex of `B` has maximum degree, then `D ≤ |A|`. -/
theorem maxDeg_le_of_right {G : BipGraph} (h : ∃ y, G.deg (Sum.inr y) = G.maxDeg) :
    G.maxDeg ≤ G.a := by
  obtain ⟨y, hy⟩ := h
  have := G.compl_deg_inr y
  omega

/-- The unconditional part of (3): a large near-complete graph with `|A| < |B|` is Type 1, unless
`|B| = |A| + 1` and `D = |A|`. -/
theorem type_one_of_lt (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph) (hN : n₀ ≤ G.N)
    (hG : G.NearComplete) (hab : G.a < G.b) (hex : ¬ (G.b = G.a + 1 ∧ G.maxDeg = G.a)) :
    G.chi = G.maxDeg + 1 := by
  by_cases h : ∃ y, G.deg (Sum.inr y) = G.maxDeg
  · have hD := maxDeg_le_of_right h
    by_cases h2 : G.a + 2 ≤ G.b
    · exact type_one_of_gap_two hP hn hN hG h2 hD
    · exact type_one_of_gap_one hP hn hN hG (by omega) (by omega)
  · exact type_one_of_no_max_right fun y hy => h ⟨y, hy⟩

/-- Sufficiency in (2) for `|A| < |B|`. -/
theorem type_one_of_absence_lt (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph)
    (hN : n₀ ≤ G.N) (hG : G.NearComplete) (hab : G.a < G.b) (h : G.HasAbsenceSystem) :
    G.chi = G.maxDeg + 1 := by
  by_cases hex : G.b = G.a + 1 ∧ G.maxDeg = G.a
  · obtain ⟨h1, h2⟩ := hex
    by_cases hd : G.a ≤ 1000 * ∑ x, G.deficiency (Sum.inl x)
    · exact type_one_of_many_units hP hn hN hG h1 h2 hd
    · exact type_one_of_few_units hP hn hN hG h1 h2 (not_le.1 hd) h
  · exact type_one_of_lt hP hn G hN hG hab hex

/-- Sufficiency in (2) for `|B| < |A|`, by exchange of the sides. -/
theorem type_one_of_absence_gt (hP : PaletteBound n₀) (hn : 10 ^ 12 ≤ n₀) (G : BipGraph)
    (hN : n₀ ≤ G.N) (hG : G.NearComplete) (hab : G.b < G.a) (h : G.HasAbsenceSystem) :
    G.chi = G.maxDeg + 1 := by
  rw [← flip_chi, ← flip_maxDeg]
  exact type_one_of_absence_lt hP hn G.flip (hN.trans_eq G.flip_N.symm) hG.flip hab h.flip

end BipGraph
end AbsenceSystemsCharacteriseTypeTotalColouringNear
end
