import JThm.Count4
import JThm.Geo
import JThm.Reduce

/-!
# Theorem J in one chart: the numbers. `n = u^60` with a real number `u ≥ 1`.
-/
open Finset
set_option linter.constructorNameAsVariable false
namespace Shapes.JThm
open Shapes.Curve
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] {K : Conf P Q X} {M : Finset (P × Q × X)} {v : P × Q × X → ℝ × ℝ}

omit [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
lemma Fam.sub (F : Fam K M v) {T : Finset (P × Q × X)} (h : T ⊆ M) : Fam K T v := ⟨F.up, fun m hm => F.at' m (h hm), fun m hm m' hm' => F.dis m (h hm) m' (h hm')⟩

lemma pw_le {u : ℝ} (hu : 1 ≤ u) {a b : ℕ} (h : a ≤ b) : u ^ a ≤ u ^ b := pow_le_pow_right₀ hu h

lemma ceil (x : ℝ) (h : 0 < x) : ∃ w : ℕ, 0 < w ∧ x ≤ w ∧ (w : ℝ) ≤ x + 1 := ⟨⌈x⌉₊, Nat.ceil_pos.mpr h, Nat.le_ceil _, (Nat.ceil_lt_add_one h.le).le⟩

/-- families sorted by `b`: at most `70 u^105`, that is `70 n^(7/4)` -/
lemma sortedU [Nonempty Q] (F : Fam K M v) (S : Sorted M v) {n : ℕ} (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) {u : ℝ} (hu : 1 ≤ u) (hn : (n : ℝ) = u ^ 60) :
    (M.card : ℝ) ≤ 70 * u ^ 105 := by
  obtain ⟨T3, T4, h1, h2, h3, h4, h5⟩ := sorted4 F S n hP hQ hX
  have u0 : 0 < u := by linarith
  rw [hn] at h3 h4 h5
  have a3 : T3 ≤ 6 * u ^ 100 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h4.trans ?_)
    have : (0 : ℝ) < u ^ 300 := by positivity
    calc _ = 160 * u ^ 300 := by ring
      _ ≤ 216 * u ^ 300 := by linarith
      _ = _ := by ring
  have a4 : T4 ≤ 4 * u ^ 105 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h5.trans ?_)
    have : (0 : ℝ) < u ^ 420 := by positivity
    calc _ = 120 * u ^ 420 := by ring
      _ ≤ 256 * u ^ 420 := by linarith
      _ = _ := by ring
  have b1 := pw_le hu (show 60 ≤ 105 by norm_num)
  have b2 := pw_le hu (show 100 ≤ 105 by norm_num)
  linarith

/-- a rising set of members with interior `b`'s: at most `770 u^115` -/
lemma risingU [Nonempty Q] (F : Fam K M v) {τ : P × Q × X → ℝ} {σ : Q → ℝ} (O : Ord M τ σ) (R : Rising M τ σ) (st : ∀ T ⊆ M, SortedBy T τ → Sorted T v)
    {n : ℕ} (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) {u : ℝ} (hu : 1 ≤ u) (hn : (n : ℝ) = u ^ 60) : (M.card : ℝ) ≤ 770 * u ^ 115 := by
  have u0 : 0 < u := by linarith
  have c0 : (0 : ℝ) < 152 * u ^ 105 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 152 * u ^ 105 := ⟨_, rfl⟩
  rw [← hx] at c0
  obtain ⟨w, w0, w1, w2'⟩ := ceil x c0
  rw [hx] at w1 w2'
  have w2 : (w : ℝ) ≤ 153 * u ^ 105 := by
    have := one_le_pow₀ hu (n := 105)
    linarith
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have t := O.windows R n w w0 hP hQ hX (70 * u ^ 105) (fun T' hT' hs => sortedU (F.sub hT') (st T' hT' hs) hP hQ hX hu hn) (1 / u ^ 5) (by positivity)
  rw [hn] at t
  have b1 := pw_le hu (show 60 ≤ 105 by norm_num)
  have b2 := pw_le hu (show 105 ≤ 115 by norm_num)
  have e1 : 2 * (w : ℝ) / (1 / u ^ 5) ^ 2 ≤ 306 * u ^ 115 := by
    have : 2 * (w : ℝ) / (1 / u ^ 5) ^ 2 = 2 * w * u ^ 10 := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right w2 (show 0 ≤ 2 * u ^ 10 by positivity)
    calc _ = (w : ℝ) * (2 * u ^ 10) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have e2 : 3 * (1 / u ^ 5) * (u ^ 60) ^ 2 = 3 * u ^ 115 := by field_simp
  have e3 : ((M.card : ℝ) / w + 1) * (70 * u ^ 105 + 6 * u ^ 60) ≤ M.card / 2 + 76 * u ^ 105 := by
    have a : ((M.card : ℝ) / w + 1) * (70 * u ^ 105 + 6 * u ^ 60) ≤ ((M.card : ℝ) / w + 1) * (76 * u ^ 105) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b : (M.card : ℝ) / w * (76 * u ^ 105) ≤ M.card / 2 := by
      have : (M.card : ℝ) / w * (76 * u ^ 105) ≤ (M.card : ℝ) / w * (w / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_); field_simp
    linarith
  rw [e2] at t
  linarith

/-- the order properties of members with interior `b`'s -/
lemma ordOf [Nonempty Q] (F : Fam K M v) (reach : ∀ m ∈ M, ∀ m' ∈ M, ∃ y, Cell K m.2.1 (y, (v m').2)) : Ord M (fun m => (v m).2) fun j => (K.q j).1 where
  dis := F.dis
  inj := F.inj
  sl m hm m' hm' h := by
    by_contra hn
    obtain ⟨y, hy⟩ := reach m' hm' m hm
    have a := (F.at' m hm).up0 (Ne.symm hn) hy h.le
    have b := (F.at' m hm).down0 (Ne.symm hn) hy h.ge
    exact lt_asymm a b
  ret b hb z hz c hc e o1 o2 h := ret F.up (F.at' b hb) (F.at' z hz) (F.at' c hc) e o1 o2 h.1 h.2 (reach b hb c hc) (reach c hc b hb)
  lev a ha b hb c hc d hd e o1 o2 h := lev F.up (F.at' a ha) (F.at' b hb) (F.at' c hc) e o1 o2 h.1 h.2.1 h.2.2 (reach d hd a ha) (reach d hd c hc)

/-- **case I**: members with interior `b`'s: at most `1540 u^115` -/
lemma interiorU [Nonempty Q] (F : Fam K M v) (reach : ∀ m ∈ M, ∀ m' ∈ M, ∃ y, Cell K m.2.1 (y, (v m').2))
    {n : ℕ} (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) {u : ℝ} (hu : 1 ≤ u) (hn : (n : ℝ) = u ^ 60) : (M.card : ℝ) ≤ 1540 * u ^ 115 := by
  have O := ordOf F reach
  obtain ⟨T, hT, h2, h⟩ := O.half
  have : (M.card : ℝ) ≤ 2 * T.card := by exact_mod_cast h2
  rcases h with h | h
  · have := risingU (F.sub hT) (O.sub hT) h (fun T' _ hs => hs) hP hQ hX hu hn; linarith
  · have := risingU (F.sub hT) (O.sub hT).neg h (fun T' _ hs => hs.neg) hP hQ hX hu hn; linarith

/-- **Theorem J in one chart**: at most `16000 u^119`, that is `16000 n^(2 - 1/60)` -/
theorem chartU [Nonempty Q] (F : Fam K M v) {n : ℕ} (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) {u : ℝ} (hu : 1 ≤ u) (hn : (n : ℝ) = u ^ 60) :
    (M.card : ℝ) ≤ 16000 * u ^ 119 := by
  classical
  have u0 : 0 < u := by linarith
  have c0 : (0 : ℝ) < 3080 * u ^ 115 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 3080 * u ^ 115 := ⟨_, rfl⟩
  rw [← hx] at c0
  obtain ⟨s, s0, s1, s2'⟩ := ceil x c0
  rw [hx] at s1 s2'
  have s2 : (s : ℝ) ≤ 3081 * u ^ 115 := by
    have := one_le_pow₀ hu (n := 115)
    linarith
  have s0' : (0 : ℝ) < s := by exact_mod_cast s0
  obtain ⟨b, _, b1, b2'⟩ := ceil (u ^ 56) (by positivity)
  have b2 : (b : ℝ) ≤ 2 * u ^ 56 := by
    have := one_le_pow₀ hu (n := 56)
    linarith
  have inj := F.inj
  obtain ⟨κ, k1, k2, k3⟩ := cut M (fun m => (v m).2) inj s s0
  have before : ∀ {m m'}, m ∈ M → m' ∈ M → κ m < κ m' → (v m).2 < (v m').2 := fun {m m'} h h' o => by
    by_contra hh; exact absurd (k1 m' h' m h (not_lt.mp hh)) (not_le.mpr o)
  set r := M.card / s + 1 with hr
  let In := M.filter fun m => (∃ m' ∈ M, m'.2.1 = m.2.1 ∧ κ m' < κ m) ∧ ∃ m' ∈ M, m'.2.1 = m.2.1 ∧ κ m < κ m'
  let No := M.filter fun m => ¬ ((∃ m' ∈ M, m'.2.1 = m.2.1 ∧ κ m' < κ m) ∧ ∃ m' ∈ M, m'.2.1 = m.2.1 ∧ κ m < κ m')
  have split : (M.card : ℝ) = In.card + No.card := by exact_mod_cast (card_filter_add_card_filter_not (s := M) _).symm
  -- interior members, piece by piece
  have hIn : (In.card : ℝ) ≤ M.card / 2 + 1540 * u ^ 115 := by
    have each : ∀ k, ((In.filter fun m => κ m = k).card : ℝ) ≤ 1540 * u ^ 115 := fun k => by
      refine interiorU (F.sub ((filter_subset _ _).trans (filter_subset _ _))) (fun m hm m' hm' => ?_) hP hQ hX hu hn
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      obtain ⟨_, ⟨c, hc, ec, oc⟩, d, hd, ed, od⟩ := mem_filter.mp a1
      obtain ⟨a1', a2'⟩ := mem_filter.mp hm'
      have hm'M := (mem_filter.mp a1').1
      have o1 := before hc hm'M (by rw [a2', ← a2]; exact oc)
      have o2 := before hm'M hd (by rw [a2', ← a2]; exact od)
      obtain ⟨α, β, l1, l2, _⟩ := line (o1.trans o2) (v c).1 (v d).1
      have := Cell.conv o1 o2 (by rw [l1]; exact (F.at' c hc).cell) (by rw [l2, ec, ← ed]; exact (F.at' d hd).cell : Cell K c.2.1 (pt α β (v d).2))
      rw [ec] at this
      exact ⟨_, this⟩
    have : In.card = ∑ k ∈ range r, (In.filter fun m => κ m = k).card :=
      card_eq_sum_card_fiberwise fun m hm => mem_coe.mpr (mem_range.mpr (k3 m (mem_filter.mp hm).1))
    have t : (In.card : ℝ) ≤ r * (1540 * u ^ 115) := by
      rw [this]; push_cast
      refine (sum_le_sum fun k _ => each k).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
    have rr : (r : ℝ) ≤ M.card / s + 1 := by
      rw [hr]; push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := M.card) (n := s)]
    have t2 := mul_le_mul_of_nonneg_right rr (show 0 ≤ 1540 * u ^ 115 by positivity)
    have t3 : (M.card : ℝ) / s * (1540 * u ^ 115) ≤ M.card / 2 := by
      have : (M.card : ℝ) / s * (1540 * u ^ 115) ≤ (M.card : ℝ) / s * (s / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_); field_simp
    linarith
  -- the others: at most `2n` slots
  let Sl := No.image fun m => (m.2.1, κ m)
  have slots : Sl.card ≤ 2 * n := by
    have : Sl.card ≤ Fintype.card (Q × Bool) := by
      let ty : Q × ℕ → Q × Bool := fun f => (f.1, decide (∃ m' ∈ M, m'.2.1 = f.1 ∧ κ m' < f.2))
      refine (card_le_card_of_injOn ty (fun _ _ => mem_coe.mpr (mem_univ _)) fun f hf g hg e => ?_).trans card_univ.le
      obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_coe.mp hf)
      obtain ⟨m', hm', rfl⟩ := mem_image.mp (mem_coe.mp hg)
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      obtain ⟨b1, b2⟩ := mem_filter.mp hm'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      dsimp only at e1 e2
      rw [decide_eq_decide] at e2
      refine Prod.ext e1 ?_
      show κ m = κ m'
      by_cases h : ∃ m1 ∈ M, m1.2.1 = m.2.1 ∧ κ m1 < κ m
      · have h' := e2.mp h
        rcases lt_trichotomy (κ m) (κ m') with o | o | o
        · exact absurd ⟨h, m', b1, e1.symm, o⟩ a2
        · exact o
        · exact absurd ⟨h', m, a1, e1, o⟩ b2
      · have h' := fun x => h (e2.mpr x)
        rcases lt_trichotomy (κ m) (κ m') with o | o | o
        · exact absurd ⟨m, a1, e1, o⟩ h'
        · exact o
        · exact absurd ⟨m', b1, e1.symm, o⟩ h
    rw [Fintype.card_prod, Fintype.card_bool] at this
    omega
  let A : ℕ → Finset Q := fun k => (No.filter fun m => κ m = k).image fun m => m.2.1
  have Asum : ∑ k ∈ range r, (A k).card ≤ 2 * n := by
    refine le_trans (le_of_eq ?_) slots
    have : Sl.card = ∑ k ∈ range r, (Sl.filter fun f => f.2 = k).card := card_eq_sum_card_fiberwise fun f hf => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_coe.mp hf)
      exact mem_coe.mpr (mem_range.mpr (k3 m (mem_filter.mp hm).1))
    rw [this]
    refine sum_congr rfl fun k _ => ?_
    refine card_bij' (fun q _ => (q, k)) (fun f _ => f.1) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨m, h1, by rw [h2]⟩, rfl⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      obtain ⟨m, hm, rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, h2⟩, rfl⟩
    · intro q _; rfl
    · intro f hf; exact Prod.ext rfl (mem_filter.mp hf).2.symm
  -- pieces with many of them
  let Hv := (range r).filter fun k => b < (A k).card
  have hHv : (Hv.card : ℝ) ≤ 2 * u ^ 4 := by
    have : Hv.card * b ≤ 2 * n := by
      refine le_trans ?_ Asum
      calc _ = ∑ _k ∈ Hv, b := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ Hv, (A k).card := sum_le_sum fun k hk => (mem_filter.mp hk).2.le
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have t : (Hv.card : ℝ) * b ≤ 2 * n := by exact_mod_cast this
    rw [hn] at t
    have t2 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) Hv.card)
    refine le_of_mul_le_mul_right ?_ (show 0 < u ^ 56 by positivity)
    calc _ ≤ 2 * u ^ 60 := t2.trans t
      _ = _ := by ring
  let N1 := No.filter fun m => κ m ∈ Hv
  let N2 := No.filter fun m => κ m ∉ Hv
  have split2 : (No.card : ℝ) = N1.card + N2.card := by exact_mod_cast (card_filter_add_card_filter_not (s := No) _).symm
  have h1 : (N1.card : ℝ) ≤ 6162 * u ^ 119 := by
    have : N1.card ≤ s * Hv.card := by
      refine (card_le_mul_card_image N1 s fun k _ => (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans (filter_subset _ _)))).trans (k2 k)).trans ?_
      refine Nat.mul_le_mul_left _ (card_le_card fun k hk => ?_)
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      exact (mem_filter.mp hm).2
    calc (N1.card : ℝ) ≤ s * Hv.card := by exact_mod_cast this
      _ ≤ 3081 * u ^ 115 * (2 * u ^ 4) := mul_le_mul s2 hHv (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  -- the other pieces
  have N2M : N2 ⊆ M := (filter_subset _ _).trans (filter_subset _ _)
  have h2 : (N2.card : ℝ) ≤ 138 * u ^ 119 := by
    obtain ⟨T3, T4, _, _, g3, g4, g5⟩ := lemma4 (F.sub N2M) (κ := κ) (fun m1 h1 m2 h2 m3 h3 o1 o2 e => by
        have a := k1 m1 (N2M h1) m2 (N2M h2) o1.le
        have b := k1 m2 (N2M h2) m3 (N2M h3) o2.le
        omega) n (2 * n) b hP hX ((card_le_card (image_subset_image (filter_subset _ _))).trans slots) (fun c => by
        by_cases hc : ((N2.filter fun m => κ m = c).image fun m => m.2.1).Nonempty
        · obtain ⟨q, hq⟩ := hc
          obtain ⟨m, hm, _⟩ := mem_image.mp hq
          obtain ⟨m1, m2⟩ := mem_filter.mp hm
          obtain ⟨m3, m4⟩ := mem_filter.mp m1
          have : (A c).card ≤ b := by
            by_contra hh; push Not at hh
            exact m4 (mem_filter.mpr ⟨mem_range.mpr (k3 m (N2M m1)), by rw [m2]; exact hh⟩)
          exact (card_le_card (image_subset_image (filter_subset_filter _ (filter_subset _ _)))).trans this
        · rw [not_nonempty_iff_eq_empty.mp hc]; simp)
    push_cast at g3 g4 g5
    rw [hn] at g3 g4 g5
    have a3 : T3 ≤ 11 * u ^ 119 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (g4.trans ?_)
      calc 160 * (2 * u ^ 60) ^ 2 * (b : ℝ) * (u ^ 60) ^ 3 ≤ 160 * (2 * u ^ 60) ^ 2 * (2 * u ^ 56) * (u ^ 60) ^ 3 := by gcongr
        _ = 1280 * u ^ 356 := by ring
        _ ≤ 1331 * u ^ 357 := by
          have := pw_le hu (show 356 ≤ 357 by norm_num)
          have : 0 < u ^ 356 := by positivity
          linarith
        _ = _ := by ring
    have a4 : T4 ≤ 7 * u ^ 119 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (g5.trans ?_)
      calc 120 * (2 * u ^ 60) ^ 3 * (b : ℝ) * (u ^ 60) ^ 4 ≤ 120 * (2 * u ^ 60) ^ 3 * (2 * u ^ 56) * (u ^ 60) ^ 4 := by gcongr
        _ = 1920 * u ^ 476 := by ring
        _ ≤ 2401 * u ^ 476 := by have : 0 < u ^ 476 := by positivity
                                 linarith
        _ = _ := by ring
    have := pw_le hu (show 60 ≤ 119 by norm_num)
    linarith
  have := pw_le hu (show 115 ≤ 119 by norm_num)
  linarith
end Shapes.JThm
#print axioms Shapes.JThm.chartU
