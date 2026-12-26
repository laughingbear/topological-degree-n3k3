import LeanShapes.Blocks

/-!
# Theorem of P672: (2C) holds if and only if (LOW*) holds
-/
open Finset Filter Topology Asymptotics

namespace Shapes

/-- A linear function that gives different ratios `z/f` to the vectors of a configuration. -/
lemma exists_generic_ratio {X : Finset V5} (hX : Config X) {f : V5 →ₗ[ℝ] ℝ} (hf : ∀ x ∈ X, 0 < f x) :
    ∃ z : V5 →ₗ[ℝ] ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → z x / f x ≠ z y / f y := by
  obtain ⟨z, hz⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : X.offDiag => f p.1.2 • p.1.1 - f p.1.1 • p.1.2) (by
      rintro ⟨⟨x, y⟩, hp⟩
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp
      simp only
      intro h
      have hi := hX.indep {x, y} (by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (card_le_two.trans (by norm_num))
      rw [coe_insert, coe_singleton, LinearIndepOn.pair_iff _ hne] at hi
      have := hi (f y) (-f x) (by simpa [sub_eq_add_neg] using h)
      exact (hf y hy).ne' this.1)
  refine ⟨z, fun x hx y hy hne e => hz ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩⟩ ?_⟩
  rw [div_eq_div_iff (hf x hx).ne' (hf y hy).ne'] at e
  simp only [map_sub, map_smul, smul_eq_mul]
  linarith

lemma pair_indep_of_ratio {f z : V5 →ₗ[ℝ] ℝ} {x y : V5} (hx : 0 < f x) (hy : 0 < f y)
    (h : z x / f x ≠ z y / f y) : LinearIndependent ℝ ![z, f] := by
  rw [LinearIndependent.pair_iff]
  intro p q e
  have e1 : p * z x + q * f x = 0 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x) e
  have e2 : p * z y + q * f y = 0 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l y) e
  have hp : p = 0 := by
    by_contra hp
    apply h
    rw [div_eq_div_iff hx.ne' hy.ne']
    have : p * (z x * f y - z y * f x) = 0 := by linear_combination f y * e1 - f x * e2
    have := (mul_eq_zero.mp this).resolve_left hp
    linarith
  refine ⟨hp, ?_⟩
  rw [hp, zero_mul, zero_add] at e1
  exact (mul_eq_zero.mp e1).resolve_right hx.ne'

set_option maxHeartbeats 2000000 in
/-- Counting step of the theorem, in whole numbers: blocks of at most `q` vectors, `K` blocks, `n < K q`. -/
lemma card_le_of_blocks {O₁ O₂ : Set V5} {M : ℕ} (hM : Lemma1Bound O₁ O₂ (5 / 7) M) {n K q : ℕ} (hq : 0 < q)
    (hnq : n < K * q) {X : Finset V5} {T : Finset (Finset V5)} (hX : Config X) (hn : X.card ≤ n)
    (hT : LinFam X T) : T.card ≤ K * q.choose 2 + 2 * K * q ^ 2 + K ^ 3 * (M * lam2 O₁ O₂ n) := by
  classical
  obtain ⟨f, hf⟩ := hX.half
  obtain ⟨z, hz⟩ := exists_generic_ratio hX hf
  set t : V5 → ℝ := fun x => z x / f x with ht
  -- rank of a vector on the line, and its block
  let rk : V5 → ℕ := fun x => (X.filter fun y => t y < t x).card
  let ix : V5 → ℕ := fun x => rk x / q
  have rk_lt : ∀ x ∈ X, rk x < n := fun x hx =>
    lt_of_lt_of_le (card_lt_card ((filter_ssubset).mpr ⟨x, hx, lt_irrefl _⟩)) hn
  have rk_mono : ∀ x y, t x ≤ t y → rk x ≤ rk y := fun x y h =>
    card_le_card fun w hw => by
      rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans_le h⟩
  have rk_strict : ∀ x ∈ X, ∀ y, t x < t y → rk x < rk y := fun x hx y h =>
    card_lt_card ((ssubset_iff_of_subset fun w hw => by
      rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans h⟩).mpr
        ⟨x, mem_filter.mpr ⟨hx, h⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩)
  have rk_inj : Set.InjOn rk (X : Set V5) := fun x hx y hy e => by
    by_contra hne
    rcases lt_or_gt_of_ne (hz x hx y hy hne) with h | h
    · exact (rk_strict x hx y h).ne e
    · exact (rk_strict y hy x h).ne e.symm
  have ix_lt : ∀ x ∈ X, ix x < K := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul hq]; exact (rk_lt x hx).trans hnq
  have ix_t : ∀ x y, ix x < ix y → t x < t y := fun x y h => by
    by_contra! h'
    exact absurd (Nat.div_le_div_right (c := q) (rk_mono y x h')) (not_le.mpr h)
  let bl : ℕ → Finset V5 := fun i => X.filter fun x => ix x = i
  have mem_bl : ∀ {x i}, x ∈ bl i ↔ x ∈ X ∧ ix x = i := fun {x i} => mem_filter
  have bl_sub : ∀ i, bl i ⊆ X := fun i => filter_subset _ _
  have bl_card : ∀ i, (bl i).card ≤ q := fun i => by
    have : (bl i).card ≤ (Ico (i * q) (i * q + q)).card := by
      refine card_le_card_of_injOn rk (fun x hx => ?_) (rk_inj.mono (bl_sub i))
      have hx := (mem_bl.mp hx).2
      have h1 := Nat.div_add_mod (rk x) q
      have h2 := Nat.mod_lt (rk x) hq
      change rk x / q = i at hx
      rw [hx, mul_comm] at h1
      rw [mem_coe, mem_Ico]; omega
    simpa using this
  let I := X.image ix
  have I_card : I.card ≤ K := by
    have : I ⊆ range K := fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi; exact mem_range.mpr (ix_lt x hx)
    simpa using card_le_card this
  have ends : ∀ i ∈ I, ∃ a b, a ∈ bl i ∧ b ∈ bl i ∧ ∀ x ∈ bl i, t a ≤ t x ∧ t x ≤ t b := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := mem_image.mp hi
    have hne : (bl i).Nonempty := ⟨x, mem_bl.mpr ⟨hx, hxi⟩⟩
    obtain ⟨a, ha, ha'⟩ := exists_min_image (bl i) t hne
    obtain ⟨b, hb, hb'⟩ := exists_max_image (bl i) t hne
    exact ⟨a, b, ha, hb, fun x hx => ⟨ha' x hx, hb' x hx⟩⟩
  choose! a b ha hb hab using ends
  set lo : ℕ → ℝ := fun i => t (a i) with hlo
  set hi : ℕ → ℝ := fun i => t (b i) with hhi
  have hle : ∀ i ∈ I, lo i ≤ hi i := fun i h => (hab i h (a i) (ha i h)).2
  have hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → hi i < lo j := fun i h j h' hij =>
    ix_t _ _ (by rw [(mem_bl.mp (hb i h)).2, (mem_bl.mp (ha j h')).2]; exact hij)
  have in_bl : ∀ x ∈ X, x ∈ bl (ix x) := fun x hx => mem_bl.mpr ⟨hx, rfl⟩
  have in_I : ∀ x ∈ X, ix x ∈ I := fun x hx => mem_image_of_mem _ hx
  -- the three kinds of members
  let P1 : Finset (Finset V5) := I.biUnion fun i => (bl i).powersetCard 2
  let BP := (I ×ˢ I).filter fun p => p.1 < p.2 ∧ Bad lo hi p.1 p.2
  let P2 : Finset (Finset V5) := BP.biUnion fun p => (bl p.1 ×ˢ bl p.2).image fun w => {w.1, w.2}
  have P1_card : P1.card ≤ K * q.choose 2 := calc
    P1.card ≤ ∑ i ∈ I, ((bl i).powersetCard 2).card := card_biUnion_le
    _ ≤ ∑ i ∈ I, q.choose 2 := sum_le_sum fun i _ => by
      rw [card_powersetCard]; exact Nat.choose_le_choose 2 (bl_card i)
    _ = I.card * q.choose 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ I_card
  have P2_card : P2.card ≤ 2 * K * q ^ 2 := calc
    P2.card ≤ ∑ p ∈ BP, ((bl p.1 ×ˢ bl p.2).image fun w => ({w.1, w.2} : Finset V5)).card := card_biUnion_le
    _ ≤ ∑ p ∈ BP, q ^ 2 := sum_le_sum fun p _ => card_image_le.trans (by
      rw [card_product, sq]; exact Nat.mul_le_mul (bl_card _) (bl_card _))
    _ = BP.card * q ^ 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_bad_le hsep).trans (Nat.mul_le_mul_left 2 I_card))
  let T1 := T.filter fun s => ∃ p ∈ P1, p ⊆ s ∧ p.card = 2
  let T2 := T.filter fun s => ∃ p ∈ P2, p ⊆ s ∧ p.card = 2
  have T1_card : T1.card ≤ K * q.choose 2 :=
    (hT.card_le_pairs (filter_subset _ _) P1 fun s hs => (mem_filter.mp hs).2).trans P1_card
  have T2_card : T2.card ≤ 2 * K * q ^ 2 :=
    (hT.card_le_pairs (filter_subset _ _) P2 fun s hs => (mem_filter.mp hs).2).trans P2_card
  -- members in three different blocks, by the triple of blocks
  let T3 : ℕ × ℕ × ℕ → Finset (Finset V5) := fun p => T.filter fun s =>
    (∃ x ∈ bl p.1, ∃ y ∈ bl p.2.1, ∃ w ∈ bl p.2.2, s = {x, y, w}) ∧ p.1 ∈ I ∧ p.2.1 ∈ I ∧ p.2.2 ∈ I ∧
      p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ ¬ Bad lo hi p.1 p.2.1 ∧ ¬ Bad lo hi p.2.1 p.2.2 ∧ ¬ Bad lo hi p.1 p.2.2
  have T3_card : ∀ p, (T3 p).card ≤ M * lam2 O₁ O₂ n := by
    rintro ⟨i, j, k⟩
    rcases (T3 (i, j, k)).eq_empty_or_nonempty with he | ⟨s0, hs0⟩
    · rw [he]; simp
    obtain ⟨_, ⟨x0, hx0, y0, hy0, w0, hw0, _⟩, i1, i2, i3, hij, hjk, g1, g2, g3⟩ := mem_filter.mp hs0
    simp only at hx0 hy0 hw0 i1 i2 i3 hij hjk g1 g2 g3
    have hzf : LinearIndependent ℝ ![z, f] :=
      pair_indep_of_ratio (hf x0 (bl_sub _ hx0)) (hf y0 (bl_sub _ hy0))
        (ix_t x0 y0 (by rw [(mem_bl.mp hx0).2, (mem_bl.mp hy0).2]; exact hij)).ne
    have s1 := hsep i i1 j i2 hij
    have s2 := hsep j i2 k i3 hjk
    have l1 := hle i i1
    have l2 := hle j i2
    have l3 := hle k i3
    have hT3 : LinFam X (T3 (i, j, k)) := hT.mono subset_rfl (filter_subset _ _) fun s hs =>
      (hT.face s (mem_filter.mp hs).1).1
    rcases good_triple hle hsep i1 i2 i3 hij hjk g1 g2 g3 with h | h
    · refine separated hM (S := bl j ∪ bl k) (Y := bl i) (y0 := lo i) (y1 := hi i) (x0 := lo j) (x1 := hi k)
        hX hn (union_subset (bl_sub _) (bl_sub _)) (bl_sub _) hT3 ?_ hf hzf (hab i i1) ?_ s1 h
      · intro s hs
        obtain ⟨_, ⟨x, hx, y, hy, w, hw, rfl⟩, _⟩ := mem_filter.mp hs
        exact ⟨y, mem_union_left _ hy, w, mem_union_right _ hw, x, hx, by
          ext v; simp only [mem_insert, mem_singleton]; tauto⟩
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact ⟨(hab j i2 x hx).1, (hab j i2 x hx).2.trans (by linarith)⟩
        · exact ⟨le_trans (by linarith) (hab k i3 x hx).1, (hab k i3 x hx).2⟩
    · refine separated' hM (S := bl i ∪ bl j) (Y := bl k) (y0 := lo k) (y1 := hi k) (x0 := lo i) (x1 := hi j)
        hX hn (union_subset (bl_sub _) (bl_sub _)) (bl_sub _) hT3 ?_ hf hzf (hab k i3) ?_ s2 h
      · intro s hs
        obtain ⟨_, ⟨x, hx, y, hy, w, hw, rfl⟩, _⟩ := mem_filter.mp hs
        exact ⟨x, mem_union_left _ hx, y, mem_union_right _ hy, w, hw, rfl⟩
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact ⟨(hab i i1 x hx).1, (hab i i1 x hx).2.trans (by linarith)⟩
        · exact ⟨le_trans (by linarith) (hab j i2 x hx).1, (hab j i2 x hx).2⟩
  -- every member is of one of the three kinds
  have bad_mem : ∀ s ∈ T, ∀ x ∈ s, ∀ y ∈ s, ix x < ix y → Bad lo hi (ix x) (ix y) → s ∈ T2 := by
    intro s hs x hx y hy h1 h2
    have hxX := (hT.face s hs).1 hx
    have hyX := (hT.face s hs).1 hy
    have hne : x ≠ y := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    refine mem_filter.mpr ⟨hs, {x, y}, mem_biUnion.mpr ⟨(ix x, ix y), mem_filter.mpr
      ⟨mem_product.mpr ⟨in_I x hxX, in_I y hyX⟩, h1, h2⟩, mem_image.mpr ⟨(x, y),
        mem_product.mpr ⟨in_bl x hxX, in_bl y hyX⟩, rfl⟩⟩, ?_, card_pair hne⟩
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have cover : T ⊆ (T1 ∪ T2) ∪ (range K ×ˢ range K ×ˢ range K).biUnion T3 := by
    intro s hs
    by_cases h1 : s ∈ T1
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : s ∈ T2
    · exact mem_union_left _ (mem_union_right _ h2)
    refine mem_union_right _ ?_
    obtain ⟨hsX, hs3, _⟩ := hT.face s hs
    have hinj : Set.InjOn ix (s : Set V5) := by
      intro x hx y hy e
      by_contra hne
      apply h1
      refine mem_filter.mpr ⟨hs, {x, y}, mem_biUnion.mpr ⟨ix x, in_I x (hsX hx), mem_powersetCard.mpr
        ⟨?_, card_pair hne⟩⟩, ?_, card_pair hne⟩
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact in_bl _ (hsX hx)
        · rw [e]; exact in_bl _ (hsX hy)
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
    -- sort the three corners by their blocks
    have sorted : ∃ x ∈ s, ∃ y ∈ s, ∃ w ∈ s, s = {x, y, w} ∧ ix x < ix y ∧ ix y < ix w := by
      obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := card_eq_three.mp hs3
      have mx : x ∈ ({x, y, w} : Finset V5) := by simp
      have my : y ∈ ({x, y, w} : Finset V5) := by simp
      have mw : w ∈ ({x, y, w} : Finset V5) := by simp
      have n1 : ix x ≠ ix y := fun e => hxy (hinj mx my e)
      have n2 : ix x ≠ ix w := fun e => hxw (hinj mx mw e)
      have n3 : ix y ≠ ix w := fun e => hyw (hinj my mw e)
      rcases lt_or_gt_of_ne n1 with c1 | c1 <;> rcases lt_or_gt_of_ne n2 with c2 | c2 <;>
        rcases lt_or_gt_of_ne n3 with c3 | c3
      · exact ⟨x, mx, y, my, w, mw, rfl, c1, c3⟩
      · exact ⟨x, mx, w, mw, y, my, by ext v; simp only [mem_insert, mem_singleton]; tauto, c2, c3⟩
      · omega
      · exact ⟨w, mw, x, mx, y, my, by ext v; simp only [mem_insert, mem_singleton]; tauto, c2, c1⟩
      · exact ⟨y, my, x, mx, w, mw, by ext v; simp only [mem_insert, mem_singleton]; tauto, c1, c2⟩
      · omega
      · exact ⟨y, my, w, mw, x, mx, by ext v; simp only [mem_insert, mem_singleton]; tauto, c3, c2⟩
      · exact ⟨w, mw, y, my, x, mx, by ext v; simp only [mem_insert, mem_singleton]; tauto, c3, c1⟩
    obtain ⟨x, hx, y, hy, w, hw, e, h12, h23⟩ := sorted
    refine mem_biUnion.mpr ⟨(ix x, ix y, ix w), ?_, mem_filter.mpr ⟨hs, ⟨x, in_bl _ (hsX hx), y, in_bl _ (hsX hy),
      w, in_bl _ (hsX hw), e⟩, in_I _ (hsX hx), in_I _ (hsX hy), in_I _ (hsX hw), h12, h23,
      fun hb => h2 (bad_mem s hs x hx y hy h12 hb), fun hb => h2 (bad_mem s hs y hy w hw h23 hb),
      fun hb => h2 (bad_mem s hs x hx w hw (h12.trans h23) hb)⟩⟩
    simp only [mem_product, mem_range]
    exact ⟨ix_lt _ (hsX hx), ix_lt _ (hsX hy), ix_lt _ (hsX hw)⟩
  calc T.card ≤ ((T1 ∪ T2) ∪ (range K ×ˢ range K ×ˢ range K).biUnion T3).card := card_le_card cover
    _ ≤ (T1 ∪ T2).card + ((range K ×ˢ range K ×ˢ range K).biUnion T3).card := card_union_le _ _
    _ ≤ (T1.card + T2.card) + ∑ p ∈ range K ×ˢ range K ×ˢ range K, (T3 p).card :=
      add_le_add (card_union_le _ _) card_biUnion_le
    _ ≤ (K * q.choose 2 + 2 * K * q ^ 2) + ∑ p ∈ range K ×ˢ range K ×ˢ range K, M * lam2 O₁ O₂ n :=
      add_le_add (add_le_add T1_card T2_card) (sum_le_sum fun p _ => T3_card p)
    _ = _ := by rw [sum_const, card_product, card_product, card_range, smul_eq_mul]; ring

/-- **Theorem of P672, the explicit inequality.**  For every pair of neighbourhoods of `e1`, `e2` there is a number
`C0` such that for all `n` and all `K ≥ 1`
`L(n) ≤ K (n/K + 1)²/2 + 2 K (n/K + 1)² + K³ C0 lam2(n)`. -/
theorem L_le_blocks {O₁ O₂ : Set V5} (hO₁ : O₁ ∈ 𝓝 e1) (hO₂ : O₂ ∈ 𝓝 e2) :
    ∃ C0 : ℕ, ∀ n K : ℕ, 1 ≤ K → (L n : ℝ) ≤ K * ((n : ℝ) / K + 1) ^ 2 / 2 + 2 * K * ((n : ℝ) / K + 1) ^ 2
      + (K : ℝ) ^ 3 * C0 * lam2 O₁ O₂ n := by
  obtain ⟨M, hM⟩ := lemma1 hO₁ hO₂ (k0 := 5 / 7) (by norm_num) (by norm_num)
  refine ⟨M, fun n K hK => ?_⟩
  obtain ⟨X, T, hX, hn, hT, hTL⟩ := L_mem n
  have h := card_le_of_blocks (O₁ := O₁) (O₂ := O₂) hM (n := n) (K := K) (q := n / K + 1) (Nat.succ_pos _)
    (by rw [mul_add, mul_one]; have := Nat.div_add_mod n K; have := Nat.mod_lt n hK; omega) hX hn hT
  rw [hTL] at h
  have hq : ((n / K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / K + 1 := by push_cast; gcongr; exact Nat.cast_div_le
  have hq0 : (0 : ℝ) ≤ ((n / K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : (((n / K + 1).choose 2 : ℕ) : ℝ) ≤ ((n : ℝ) / K + 1) ^ 2 / 2 := by
    have h2 : (((n / K + 1).choose 2 : ℕ) : ℝ) ≤ ((n / K + 1 : ℕ) : ℝ) ^ 2 / 2 := by
      have := Nat.choose_le_pow_div (α := ℝ) 2 (n / K + 1)
      simpa using this
    exact h2.trans (by gcongr)
  have h' : (L n : ℝ) ≤ K * ((n / K + 1).choose 2 : ℕ) + 2 * K * ((n / K + 1 : ℕ) : ℝ) ^ 2
      + K ^ 3 * (M * lam2 O₁ O₂ n) := by exact_mod_cast h
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  calc (L n : ℝ) ≤ _ := h'
    _ ≤ K * (((n : ℝ) / K + 1) ^ 2 / 2) + 2 * K * ((n : ℝ) / K + 1) ^ 2 + K ^ 3 * (M * lam2 O₁ O₂ n) := by gcongr
    _ = _ := by ring

/-- One direction: if `lam2` is `o(n²)` for one pair of neighbourhoods, then (LOW\*). -/
theorem lowstar_of_lam2 {O₁ O₂ : Set V5} (hO₁ : O₁ ∈ 𝓝 e1) (hO₂ : O₂ ∈ 𝓝 e2)
    (h : (fun n : ℕ => (lam2 O₁ O₂ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ 2) : LOWstar := by
  obtain ⟨C0, hC⟩ := L_le_blocks hO₁ hO₂
  rw [LOWstar, isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (20 / ε)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  have hc : 0 < ε / (2 * (K ^ 3 * C0 + 1)) := by positivity
  filter_upwards [isLittleO_iff.mp h hc, eventually_ge_atTop K] with n hn hnK
  have hnK' : (K : ℝ) ≤ n := by exact_mod_cast hnK
  have hn0 : (0 : ℝ) < n := hK0.trans_le hnK'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn ⊢
  have h1 : (n : ℝ) / K + 1 ≤ 2 * (n / K) := by
    have : 1 ≤ (n : ℝ) / K := (one_le_div hK0).mpr hnK'
    linarith
  have h2 : ((n : ℝ) / K + 1) ^ 2 ≤ 4 * (n ^ 2 / K ^ 2) := by
    calc ((n : ℝ) / K + 1) ^ 2 ≤ (2 * (n / K)) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : (K : ℝ) * ((n : ℝ) / K + 1) ^ 2 ≤ 4 * (n ^ 2 / K) := by
    calc (K : ℝ) * ((n : ℝ) / K + 1) ^ 2 ≤ K * (4 * (n ^ 2 / K ^ 2)) := by gcongr
      _ = _ := by field_simp
  have h4 : (n : ℝ) ^ 2 / K ≤ ε / 20 * n ^ 2 := by
    rw [div_le_iff₀ hK0]
    have : 20 < K * ε := by rwa [div_lt_iff₀ hε] at hK
    nlinarith [sq_nonneg (n : ℝ)]
  have h5 : (K : ℝ) ^ 3 * C0 * lam2 O₁ O₂ n ≤ ε / 2 * n ^ 2 := by
    calc (K : ℝ) ^ 3 * C0 * lam2 O₁ O₂ n ≤ (K ^ 3 * C0 + 1) * (ε / (2 * (K ^ 3 * C0 + 1)) * n ^ 2) := by
          gcongr; linarith
      _ = _ := by field_simp
  have := hC n K hK1
  linarith

/-- **Theorem of P672: (2C) holds if and only if (LOW\*) holds.** -/
theorem twoC_iff_lowstar : TwoC ↔ LOWstar := by
  constructor
  · rintro ⟨O₁, h1, O₂, h2, h⟩
    exact lowstar_of_lam2 h1 h2 h
  · intro h
    refine ⟨Set.univ, univ_mem, Set.univ, univ_mem, IsLittleO.of_bound fun c hc => ?_⟩
    filter_upwards [isLittleO_iff.mp h hc] with n hn
    refine le_trans ?_ hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast lam2_le_L _ _ n

/-- (2C) for SOME pair of neighbourhoods is the same as (2C) for ALL pairs of neighbourhoods. -/
theorem twoC_all (h : TwoC) (O₁ O₂ : Set V5) :
    (fun n : ℕ => (lam2 O₁ O₂ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [isLittleO_iff.mp (twoC_iff_lowstar.mp h) hc] with n hn
  refine le_trans ?_ hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast lam2_le_L _ _ n

end Shapes
