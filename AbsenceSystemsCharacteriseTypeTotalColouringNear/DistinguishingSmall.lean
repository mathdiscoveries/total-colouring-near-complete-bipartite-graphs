/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AbsenceSystemsCharacteriseTypeTotalColouringNear.DistinguishingPotential

/-! # Distinguishing colourings: a small side

The case `|A| ≤ |B| / 20` of part (7). If `2 |A| ^ 2 ≤ |B|`, exchanges of two edges at one vertex of
`A` remove the pairs of vertices of `B` that see the same colours. Otherwise the potential of the
colouring row by row is too small for such a pair. -/
@[expose] public section
namespace AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
open Function BipGraph

section Exchange
variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [DecidableEq K]
  (adj : α → β → Prop) [∀ x y, Decidable (adj x y)]

/-- The colours in the column `y` of a table. -/
def column (c : α → β → K) (y : β) : Finset K :=
  (Finset.univ.filter fun x => adj x y).image fun x => c x y

variable {adj}

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem mem_column {c : α → β → K} {y : β} {k : K} :
    k ∈ column adj c y ↔ ∃ x, adj x y ∧ c x y = k := by
  simp [column]

variable (adj) in
/-- A proper table in which the row `x` uses exactly the colours of `Q x`. -/
def IsGood (Q : α → Finset K) (c : α → β → K) : Prop :=
  (∀ x, Set.BijOn (c x) {y | adj x y} (Q x)) ∧
    ∀ x x' y, adj x y → adj x' y → x ≠ x' → c x y ≠ c x' y

variable (adj) in
/-- The number of the ordered pairs of different columns with the same colours. -/
def clashes (c : α → β → K) : ℕ :=
  ((Finset.univ : Finset β).offDiag.filter fun p => column adj c p.1 = column adj c p.2).card

/-- One exchange of two edges at a vertex of `A` lowers the number of clashes. -/
theorem exists_exchange {Q : α → Finset K} {c : α → β → K} (hc : IsGood adj Q c)
    (h2 : ∀ y, 2 ≤ (column adj c y).card)
    (hQ : ∀ x, 3 * Fintype.card α + Fintype.card α ^ 2 < (Q x).card)
    {b₁ b₂ : β} (hb : b₁ ≠ b₂) (he : column adj c b₁ = column adj c b₂) :
    ∃ c', IsGood adj Q c' ∧ (∀ y, 2 ≤ (column adj c' y).card) ∧ clashes adj c' < clashes adj c := by
  classical
  have : Nonempty α := by
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (by have := h2 b₁; omega : 0 < (column adj c b₁).card)
    obtain ⟨x, -, -⟩ := mem_column.1 hk
    exact ⟨x⟩
  set n := Fintype.card α with hn
  -- a colour is seen in at most `n` columns, and a column has at most `n` colours
  have k1 : ∀ k, (Finset.univ.filter fun y => k ∈ column adj c y).card ≤ n := by
    intro k
    have h : ∀ y, ∃ x, k ∈ column adj c y → adj x y ∧ c x y = k := by
      intro y
      by_cases hk : k ∈ column adj c y
      · obtain ⟨x, hx⟩ := mem_column.1 hk
        exact ⟨x, fun _ => hx⟩
      · exact ⟨Classical.arbitrary α, fun h => absurd h hk⟩
    choose u hu using h
    refine (Finset.card_le_card_of_injOn u (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)) ?_).trans_eq Finset.card_univ
    intro y hy y' hy' e
    have e1 := hu y (Finset.mem_filter.1 hy).2
    have e2 := hu y' (Finset.mem_filter.1 hy').2
    rw [← e] at e2
    exact (hc.1 _).injOn e1.1 e2.1 (e1.2.trans e2.2.symm)
  have k2 : ∀ y, (column adj c y).card ≤ n := fun y =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by have := h2 b₁; omega : 0 < (column adj c b₁).card)
  obtain ⟨a, ha, hx⟩ := mem_column.1 hw
  obtain ⟨e, heT, hew⟩ := Finset.exists_mem_ne (h2 b₁) w
  have hinj := (hc.1 a).injOn
  -- the bad choices for the second edge
  let X := Finset.univ.filter fun y => adj a y
  have hXc : X.card = (Q a).card := by
    refine Finset.card_nbij (c a) (fun y hy => ?_) (fun y hy y' hy' h => ?_) fun k hk => ?_
    · exact (hc.1 a).mapsTo (by simpa [X] using hy)
    · exact hinj (by simpa [X] using hy) (by simpa [X] using hy') h
    · obtain ⟨y, hy, rfl⟩ := (hc.1 a).surjOn hk
      exact ⟨y, by simpa [X] using hy, rfl⟩
  let B₁ := X.filter fun y => c a y ∈ column adj c b₁
  let B₂ := Finset.univ.filter fun y => w ∈ column adj c y
  let B₃ := X.filter fun y => c a y ∉ column adj c b₁ ∧
    ∃ u, insert (c a y) ((column adj c b₁).erase w) = column adj c u
  let B₄ := Finset.univ.filter fun y => ∃ u, insert w ((column adj c y).erase (c a y)) =
    column adj c u
  have hB₁ : B₁.card ≤ n := by
    refine (Finset.card_le_card_of_injOn (c a) (fun y hy => ?_) fun y hy y' hy' h => ?_).trans (k2 b₁)
    · exact (Finset.mem_filter.1 hy).2
    · have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy').1).2
      exact hinj h1 h2 h
  have hB₃ : B₃.card ≤ n := by
    have h : ∀ y, ∃ u, y ∈ B₃ → insert (c a y) ((column adj c b₁).erase w) = column adj c u := by
      intro y
      by_cases hy : y ∈ B₃
      · obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hy).2.2
        exact ⟨u, fun _ => hu⟩
      · exact ⟨b₁, fun h => absurd h hy⟩
    choose u hu using h
    refine (Finset.card_le_card_of_injOn u (fun y hy => ?_) fun y hy y' hy' h => ?_).trans (k1 e)
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [← hu y hy]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hew, heT⟩)
    · have e1 := hu y hy
      have e2 := hu y' hy'
      rw [← h, ← e1] at e2
      have e3 : c a y ∈ insert (c a y') ((column adj c b₁).erase w) :=
        e2 ▸ Finset.mem_insert_self _ _
      have f1 := Finset.mem_filter.1 hy
      have f2 := Finset.mem_filter.1 hy'
      rcases Finset.mem_insert.1 e3 with e3 | e3
      · exact hinj (Finset.mem_filter.1 f1.1).2 (Finset.mem_filter.1 f2.1).2 e3
      · exact absurd (Finset.mem_of_mem_erase e3) f1.2.1
  have hB₄ : B₄.card ≤ n * n := by
    have h : ∀ u, ∃ k ∈ column adj c u, k ≠ w := fun u => Finset.exists_mem_ne (h2 u) w
    choose g hg hgw using h
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun u => w ∈ column adj c u).biUnion
      fun u => Finset.univ.filter fun y => g u ∈ column adj c y) fun y hy => ?_)
      ((Finset.card_biUnion_le_card_mul _ _ n fun u _ => k1 (g u)).trans
        (Nat.mul_le_mul_right _ (k1 w)))
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hy).2
    refine Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [← hu]; exact Finset.mem_insert_self _ _
    · have := hg u
      rw [← hu, Finset.mem_insert] at this
      exact Finset.mem_of_mem_erase (this.resolve_left (hgw u))
  obtain ⟨y, hyX, hy⟩ : ∃ y ∈ X, y ∉ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
    by_contra hcon
    push Not at hcon
    have l1 := Finset.card_le_card (fun y hy => hcon y hy : X ⊆ _)
    have l2 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
    have l3 := Finset.card_union_le (B₁ ∪ B₂) B₃
    have l4 := Finset.card_union_le B₁ B₂
    have l5 : B₂.card ≤ n := k1 w
    have l6 := hQ a
    rw [sq] at l6
    omega
  simp only [Finset.mem_union, not_or] at hy
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := hy
  have hay : adj a y := by simpa [X] using hyX
  have y1 : c a y ∉ column adj c b₁ := fun h => y1 (Finset.mem_filter.2 ⟨hyX, h⟩)
  have y2 : w ∉ column adj c y := fun h => y2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have y3 : ∀ u, insert (c a y) ((column adj c b₁).erase w) ≠ column adj c u := fun u h =>
    y3 (Finset.mem_filter.2 ⟨hyX, y1, u, h⟩)
  have y4 : ∀ u, insert w ((column adj c y).erase (c a y)) ≠ column adj c u := fun u h =>
    y4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, h⟩)
  have hyb : y ≠ b₁ := fun h => y2 (h ▸ hw)
  have hyb₂ : y ≠ b₂ := fun h => y2 (h ▸ he ▸ hw)
  -- the exchange
  let c' := update c a (c a ∘ Equiv.swap b₁ y)
  have r1 : c' a b₁ = c a y := by simp [c']
  have r2 : c' a y = w := by simp [c', hx]
  have r3 : ∀ z, z ≠ b₁ → z ≠ y → c' a z = c a z := fun z h h' => by
    simp [c', Equiv.swap_apply_of_ne_of_ne h h']
  have r4 : ∀ x, x ≠ a → c' x = c x := fun x h => by simp [c', h]
  have hcol : ∀ z, z ≠ b₁ → z ≠ y → column adj c' z = column adj c z := by
    intro z h h'
    ext k
    rw [mem_column, mem_column]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    by_cases hxa : x = a
    · subst hxa; rw [r3 z h h']
    · rw [r4 x hxa]
  have hcolb : column adj c' b₁ = insert (c a y) ((column adj c b₁).erase w) := by
    ext k
    rw [mem_column, Finset.mem_insert, Finset.mem_erase, mem_column]
    constructor
    · rintro ⟨x, hxb, rfl⟩
      by_cases hxa : x = a
      · subst hxa; exact Or.inl r1
      · rw [r4 x hxa]
        refine Or.inr ⟨fun h => hc.2 x a b₁ hxb ha hxa (h.trans hx.symm), x, hxb, rfl⟩
    · rintro (rfl | ⟨h, x, hxb, rfl⟩)
      · exact ⟨a, ha, r1⟩
      · have hxa : x ≠ a := fun h' => h (h' ▸ hx)
        exact ⟨x, hxb, by rw [r4 x hxa]⟩
  have hcoly : column adj c' y = insert w ((column adj c y).erase (c a y)) := by
    ext k
    rw [mem_column, Finset.mem_insert, Finset.mem_erase, mem_column]
    constructor
    · rintro ⟨x, hxb, rfl⟩
      by_cases hxa : x = a
      · subst hxa; exact Or.inl r2
      · rw [r4 x hxa]
        exact Or.inr ⟨hc.2 x a y hxb hay hxa, x, hxb, rfl⟩
    · rintro (rfl | ⟨h, x, hxb, rfl⟩)
      · exact ⟨a, hay, r2⟩
      · have hxa : x ≠ a := fun h' => h (h' ▸ rfl)
        exact ⟨x, hxb, by rw [r4 x hxa]⟩
  refine ⟨c', ⟨fun x => ?_, fun x x' z h h' hne => ?_⟩, fun z => ?_, ?_⟩
  · by_cases hxa : x = a
    · subst hxa
      have hs : Set.BijOn (Equiv.swap b₁ y) {z | adj x z} {z | adj x z} := by
        have : ∀ z, adj x z → adj x (Equiv.swap b₁ y z) := by
          intro z hz
          by_cases h : z = b₁
          · subst h; rwa [Equiv.swap_apply_left]
          by_cases h' : z = y
          · subst h'; rwa [Equiv.swap_apply_right]
          rwa [Equiv.swap_apply_of_ne_of_ne h h']
        refine ⟨this, (Equiv.injective _).injOn, fun z hz => ?_⟩
        exact ⟨_, this z hz, Equiv.swap_apply_self _ _ _⟩
      rw [show c' x = c x ∘ Equiv.swap b₁ y by simp [c']]
      exact (hc.1 x).comp hs
    · rw [r4 x hxa]; exact hc.1 x
  · -- properness in the column `z`
    have key : ∀ x, x ≠ a → adj x z → adj a z → c x z ≠ c' a z := by
      intro x hxa hxz haz
      by_cases h : z = b₁
      · subst h
        rw [r1]
        exact fun h => y1 (mem_column.2 ⟨x, hxz, h⟩)
      by_cases h' : z = y
      · subst h'
        rw [r2]
        exact fun h => y2 (mem_column.2 ⟨x, hxz, h⟩)
      rw [r3 z h h']
      exact hc.2 x a z hxz haz hxa
    by_cases hxa : x = a
    · subst hxa
      rw [r4 x' hne.symm]
      exact (key x' hne.symm h' h).symm
    by_cases hxa' : x' = a
    · subst hxa'
      rw [r4 x hxa]
      exact key x hxa h h'
    rw [r4 x hxa, r4 x' hxa']
    exact hc.2 x x' z h h' hne
  · by_cases h : z = b₁
    · subst h
      rw [hcolb, Finset.card_insert_of_notMem fun h => y1 (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hw]
      have := h2 z
      omega
    by_cases h' : z = y
    · subst h'
      rw [hcoly, Finset.card_insert_of_notMem fun h => y2 (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem (mem_column.2 ⟨a, hay, rfl⟩)]
      have := h2 z
      omega
    rw [hcol z h h']; exact h2 z
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun p hp => ?_, fun h => ?_⟩)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨u, v⟩ := p
      have huv : u ≠ v := (Finset.mem_offDiag.1 hp1).2.2
      have hwb : w ∉ column adj c' b₁ := by
        rw [hcolb, Finset.mem_insert, not_or]
        exact ⟨fun h => y1 (h ▸ hw), fun h => (Finset.mem_erase.1 h).1 rfl⟩
      have hwy : w ∈ column adj c' y := by rw [hcoly]; exact Finset.mem_insert_self _ _
      have key : ∀ u v, u ≠ v → column adj c' u = column adj c' v → u ≠ b₁ ∧ u ≠ y := by
        intro u v huv h
        constructor
        · rintro rfl
          by_cases hv : v = y
          · subst hv; exact hwb (h ▸ hwy)
          · rw [hcolb, hcol v huv.symm hv] at h
            exact y3 v h
        · rintro rfl
          by_cases hv : v = b₁
          · subst hv; exact hwb (h ▸ hwy)
          · rw [hcoly, hcol v hv huv.symm] at h
            exact y4 v h
      have f1 := key u v huv hp2
      have f2 := key v u huv.symm hp2.symm
      refine Finset.mem_filter.2 ⟨hp1, ?_⟩
      have hp2 : column adj c' u = column adj c' v := hp2
      rwa [hcol u f1.1 f1.2, hcol v f2.1 f2.2] at hp2
    · have hm : (b₁, b₂) ∈ (Finset.univ : Finset β).offDiag.filter fun p =>
          column adj c p.1 = column adj c p.2 :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hb⟩, he⟩
      rw [← h] at hm
      have h3 : column adj c' b₁ = column adj c' b₂ := (Finset.mem_filter.1 hm).2
      rw [hcolb, hcol b₂ hb.symm hyb₂.symm] at h3
      exact y3 b₂ h3

/-- Exchanges remove all clashes. -/
theorem exists_injective_columns {Q : α → Finset K}
    (hQ : ∀ x, 3 * Fintype.card α + Fintype.card α ^ 2 < (Q x).card) (m : ℕ) :
    ∀ c : α → β → K, IsGood adj Q c → (∀ y, 2 ≤ (column adj c y).card) → clashes adj c = m →
      ∃ c', IsGood adj Q c' ∧ Injective (column adj c') := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc h2 hm
    by_cases h : Injective (column adj c)
    · exact ⟨c, hc, h⟩
    · unfold Injective at h
      push Not at h
      obtain ⟨b₁, b₂, he, hb⟩ := h
      obtain ⟨c', h1, h3, h4⟩ := exists_exchange hc h2 hQ hb he
      exact ih _ (hm ▸ h4) c' h1 h3 rfl

end Exchange

theorem pow_bound {n N s : ℕ} (hn : 700000 ≤ n) (hN : N < 2 * n ^ 2) (hs : 100000 * s ≤ n) :
    27 ^ n * N ^ 2 < 20 ^ n * 2 ^ (n - s) := by
  let u := n / 40
  have hu : 17000 ≤ u ∧ 40 * u ≤ n ∧ n ≤ 41 * u := by simp only [u]; omega
  have h1 : N ^ 2 < 2 ^ (10 * u) := by
    have h2 : u < 2 ^ u := Nat.lt_two_pow_self
    calc N ^ 2 ≤ (2 * n ^ 2) ^ 2 := Nat.pow_le_pow_left hN.le 2
      _ ≤ (2 * (41 * u) ^ 2) ^ 2 := by gcongr; exact hu.2.2
      _ = 4 * 41 ^ 4 * u ^ 4 := by ring
      _ ≤ u ^ 6 * u ^ 4 := by
        refine Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hu.1 6))
      _ = u ^ 10 := by ring
      _ < (2 ^ u) ^ 10 := Nat.pow_lt_pow_left h2 (by norm_num)
      _ = _ := by rw [← pow_mul, mul_comm]
  -- `27 ^ 2 ≤ 2 * 20 ^ 2`
  let v := n / 2
  have hv : n = 2 * v ∨ n = 2 * v + 1 := by simp only [v]; omega
  have h3 : 27 ^ n ≤ 20 ^ n * 2 ^ (v + 1) := by
    have h4 : 27 ^ (2 * v) ≤ 20 ^ (2 * v) * 2 ^ v := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) v
    rcases hv with h | h
    · rw [h]
      exact h4.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rw [h, pow_succ, pow_succ 20, pow_succ 2]
      calc _ ≤ 20 ^ (2 * v) * 2 ^ v * (20 * 2) := Nat.mul_le_mul h4 (by norm_num)
        _ = _ := by ring
  calc 27 ^ n * N ^ 2 < 27 ^ n * 2 ^ (10 * u) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ ≤ 20 ^ n * 2 ^ (v + 1) * 2 ^ (10 * u) := Nat.mul_le_mul_right _ h3
    _ = 20 ^ n * 2 ^ (v + 1 + 10 * u) := by rw [mul_assoc, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

variable {G : BipGraph}

/-- The case `|A| ≤ |B| / 20`. -/
theorem small (hG : G.NearComplete) (ha : 2 ≤ G.a) (hab : 20 * G.a ≤ G.b) (hN : 10 ^ 12 ≤ G.b)
    {k : ℕ} (hk : G.IsCountingBound k) : HasDistinguishingColouring G.graph k := by
  classical
  have hcount : ∀ j, (Finset.univ.filter fun x : Fin G.a => G.deg (Sum.inl x) = j).card ≤
      k.choose j := by
    intro j
    refine le_trans ?_ (hk.1 j)
    rw [degreeCount_eq]
    refine Finset.card_le_card_of_injOn Sum.inl (fun x hx => ?_) Sum.inl_injective.injOn
    simpa using hx
  obtain ⟨Q, hQ, hQi⟩ := exists_distinct_sets k (fun x : Fin G.a => G.deg (Sum.inl x)) hcount
  have hdeg : ∀ x : Fin G.a, 99999 * G.b ≤ 100000 * (Q x).card := by
    intro x
    have h1 := G.compl_deg_inl x
    have h2 := hG.inl x
    have h3 := hQ x
    omega
  have hk0 : 0 < k := by
    have := maxDeg_le_of_counts hk.1
    have := le_maxDeg hG
    omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  obtain ⟨c, S, h1, h2, h3, h4⟩ := exists_rows G.adj Q
    (fun x => by rw [hQ, ← deg_inl'])
    (fun x => by have := hdeg x; omega) G.a le_rfl
  have hc : IsGood G.adj Q c := ⟨fun x => h1 x x.2, fun x x' y h h' hne => h2 x x' x.2 x'.2 y h h' hne⟩
  have hS : ∀ y, column G.adj c y = S y := by
    intro y
    ext k
    rw [mem_column, h3]
    exact exists_congr fun x => ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have hcard : ∀ c, IsGood G.adj Q c → ∀ y, (column G.adj c y).card = G.deg (Sum.inr y) := by
    intro c hc y
    rw [deg_inr', column, Finset.card_image_of_injOn]
    intro x hx x' hx' h
    by_contra hne
    exact hc.2 x x' y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 hne h
  have h5 : ∀ c, IsGood G.adj Q c → ∀ y, 2 ≤ (column G.adj c y).card := fun c hc y => by
    rw [hcard c hc]; exact two_le_deg hG ha (by omega) _
  obtain ⟨c, hc, hi⟩ : ∃ c, IsGood G.adj Q c ∧ Injective (column G.adj c) := by
    by_cases hs : 2 * G.a ^ 2 ≤ G.b
    · refine exists_injective_columns (fun x => ?_) _ c hc (h5 c hc) rfl
      rw [Fintype.card_fin]
      have := hdeg x
      omega
    · refine ⟨c, hc, fun y y' h => ?_⟩
      by_contra hne
      have h6 : 2 ^ G.deg (Sum.inr y) ≤ potential S := by
        have h7 := Finset.single_le_sum (f := fun p : Fin G.b × Fin G.b => 2 ^ (S p.1 ∩ S p.2).card)
          (s := (Finset.univ : Finset (Fin G.b)).offDiag) (fun _ _ => Nat.zero_le _)
          (a := (y, y')) (Finset.mem_offDiag.2 ⟨Finset.mem_univ y, Finset.mem_univ y', hne⟩)
        rw [hS, hS] at h
        have h7 : 2 ^ (S y ∩ S y').card ≤ potential S := h7
        rw [← h, Finset.inter_self, ← hS, hcard c hc] at h7
        exact h7
      have h8 := G.compl_deg_inr y
      have h9 := hG.inr y
      have hn : 700000 ≤ G.a := by
        by_contra hlt
        have : G.a ^ 2 ≤ 700000 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have h10 := pow_bound (N := G.b) hn (by omega) h9
      rw [show G.a - G.compl.deg (Sum.inr y) = G.deg (Sum.inr y) by omega] at h10
      rw [Fintype.card_fin] at h4
      exact absurd (h10.trans_le (Nat.mul_le_mul_left _ h6)) (not_lt.2 h4)
  refine distinguishing_of_table c (fun x y y' h h' hne e => hne ((hc.1 x).injOn h h' e)) hc.2 ?_
  have e1 : ∀ x, entries G c (Sum.inl x) = (Q x : Set (Fin k)) := by
    intro x
    exact (hc.1 x).image_eq
  have e2 : ∀ y, entries G c (Sum.inr y) = (column G.adj c y : Set (Fin k)) := by
    intro y
    ext j
    exact mem_column.symm
  have h11 : ∀ x y, Q x ≠ column G.adj c y := by
    intro x y h
    have h12 := congrArg Finset.card h
    rw [hcard c hc] at h12
    have := hdeg x
    have := deg_inr_le y
    omega
  rintro (x | y) (x' | y') h
  · rw [e1, e1] at h; rw [hQi (Finset.coe_injective h)]
  · rw [e1, e2] at h; exact absurd (Finset.coe_injective h) (h11 _ _)
  · rw [e1, e2] at h; exact absurd (Finset.coe_injective h).symm (h11 _ _)
  · rw [e2, e2] at h; rw [hi (Finset.coe_injective h)]

end AbsenceSystemsCharacteriseTypeTotalColouringNear.Distinguishing
end
