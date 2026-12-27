import LeanShapes.Lemma1

/-!
# Lemma 2 (blocks on a line) and Lemma 3 (two separated sets on a line are two groups) of P672
-/
open Finset Filter Topology

namespace Shapes

/-- Blocks `[lo i, hi i]`, `i ∈ I`, one after the other on the line.  A pair `i < j` is BAD if both blocks are
longer than their distance. -/
def Bad (lo hi : ℕ → ℝ) (i j : ℕ) : Prop := lo j - hi i < hi i - lo i ∧ lo j - hi i < hi j - lo j

section
variable {I : Finset ℕ} {lo hi : ℕ → ℝ} (hle : ∀ i ∈ I, lo i ≤ hi i)
  (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → hi i < lo j)
include hle hsep

open Classical in
omit hle in
/-- **Lemma 2(a)**: at most `2|I|` pairs are bad. -/
lemma card_bad_le : ((I ×ˢ I).filter fun p => p.1 < p.2 ∧ Bad lo hi p.1 p.2).card ≤ 2 * I.card := by
  have h2 : (I ×ˢ (univ : Finset Bool)).card = 2 * I.card := by simp [mul_comm]
  rw [← h2]
  refine card_le_card_of_injOn
    (fun p => if hi p.1 - lo p.1 ≤ hi p.2 - lo p.2 then (p.1, true) else (p.2, false)) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    dsimp only
    split_ifs <;> simp [hp.1.1, hp.1.2]
  · intro p hp p' hp' e
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hp
    obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := hp'
    dsimp only at e
    split_ifs at e with c c' c'
    · simp only [Prod.mk.injEq, and_true] at e
      refine Prod.ext e ?_
      rw [← e] at h3' h4' h5' h1' c'
      rcases lt_trichotomy p.2 p'.2 with h | h | h
      · have := hsep _ h2 _ h2' h
        have := hsep _ h1 _ h2 h3
        linarith
      · exact h
      · have := hsep _ h2' _ h2 h
        have := hsep _ h1 _ h2' h3'
        linarith
    · simp at e
    · simp at e
    · simp only [Prod.mk.injEq, and_true] at e
      refine Prod.ext ?_ e
      rw [← e] at h3' h4' h5' h2' c'
      rcases lt_trichotomy p.1 p'.1 with h | h | h
      · have := hsep _ h1 _ h1' h
        have := hsep _ h1' _ h2 h3'
        push Not at c c'
        linarith
      · exact h
      · have := hsep _ h1' _ h1 h
        have := hsep _ h1 _ h2 h3
        push Not at c c'
        linarith

/-- **Lemma 2(b)**: in a triple of blocks with three good pairs, one END block is separated from the union of the
other two by a gap `g` such that one of the two sides has length at most `5g`. -/
lemma good_triple {i j k : ℕ} (hi' : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hij : i < j) (hjk : j < k)
    (g1 : ¬ Bad lo hi i j) (g2 : ¬ Bad lo hi j k) (g3 : ¬ Bad lo hi i k) :
    (hi i - lo i ≤ 5 * (lo j - hi i) ∨ hi k - lo j ≤ 5 * (lo j - hi i)) ∨
    (hi k - lo k ≤ 5 * (lo k - hi j) ∨ hi j - lo i ≤ 5 * (lo k - hi j)) := by
  have a1 := hsep _ hi' _ hj hij
  have a2 := hsep _ hj _ hk hjk
  have b1 := hle _ hi'
  have b2 := hle _ hj
  have b3 := hle _ hk
  unfold Bad at g1 g2 g3
  by_contra! hh
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hh
  have d1 : hi j - lo j ≤ lo j - hi i := by
    by_contra! h; exact g1 ⟨by linarith, h⟩
  have d2 : hi j - lo j ≤ lo k - hi j := by
    by_contra! h; exact g2 ⟨h, by linarith⟩
  by_cases h : lo k - hi i < hi i - lo i
  · have h' : hi k - lo k ≤ lo k - hi i := by
      by_contra! h'; exact g3 ⟨h, h'⟩
    rcases le_total (lo j - hi i) (lo k - hi j) with h6 | h6 <;> linarith
  · push Not at h
    rcases le_total (lo j - hi i) (lo k - hi j) with h6 | h6 <;> linarith

end

/-- What Lemma 1 gives for one fixed bound `M` (used with `k0 = 5/7`). -/
def Lemma1Bound (O₁ O₂ : Set V5) (k0 : ℝ) (M : ℕ) : Prop :=
  ∀ (n : ℕ) (X A B : Finset V5) (T : Finset (Finset V5)) (u v : V5 →ₗ[ℝ] ℝ), Config X →
      X.card ≤ n → A ⊆ X → B ⊆ X → Disjoint A B → LinFam X T → (∀ t ∈ T, TwoOne A B t) →
      LinearIndependent ℝ ![u, v] → (∀ a ∈ A, 0 < u a) → (∀ b ∈ B, 0 < v b) →
      (∀ a ∈ A, ∀ b ∈ B, |v a| * |u b| ≤ k0 * (u a * v b)) → T.card ≤ M * lam2 O₁ O₂ n

/-- **Lemma 3 of P672** (joined with Lemma 1).  The vectors are placed on a line by `t = z/f`.  If the set `Y` lies in
`[y0, y1]`, the set `S` in `[x0, x1]`, with gap `g = x0 - y1 > 0`, and one of the two intervals has length at most
`5g`, then faces with two corners in `S` and one in `Y` are few. -/
lemma separated {O₁ O₂ : Set V5} {M : ℕ} (hM : Lemma1Bound O₁ O₂ (5 / 7) M) {n : ℕ} {X S Y : Finset V5}
    {T : Finset (Finset V5)} {f z : V5 →ₗ[ℝ] ℝ} (hX : Config X) (hn : X.card ≤ n) (hS : S ⊆ X) (hY : Y ⊆ X)
    (hT : LinFam X T) (h21 : ∀ t ∈ T, TwoOne S Y t) (hf : ∀ x ∈ X, 0 < f x)
    (hzf : LinearIndependent ℝ ![z, f]) {y0 y1 x0 x1 : ℝ} (hy : ∀ y ∈ Y, y0 ≤ z y / f y ∧ z y / f y ≤ y1)
    (hx : ∀ x ∈ S, x0 ≤ z x / f x ∧ z x / f x ≤ x1) (hg : y1 < x0)
    (h5 : y1 - y0 ≤ 5 * (x0 - y1) ∨ x1 - x0 ≤ 5 * (x0 - y1)) : T.card ≤ M * lam2 O₁ O₂ n := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simp
  obtain ⟨s0, hs0, _, _, b0, hb0, _⟩ := h21 t0 ht0
  have h01 : y0 ≤ y1 := (hy b0 hb0).1.trans (hy b0 hb0).2
  have h02 : x0 ≤ x1 := (hx s0 hs0).1.trans (hx s0 hs0).2
  have hdis : Disjoint S Y := disjoint_left.mpr fun x h1 h2 => by
    linarith [(hx x h1).1, (hy x h2).2]
  have key : ∀ x ∈ X, z x = z x / f x * f x := fun x h => (div_mul_cancel₀ _ (hf x h).ne').symm
  rw [LinearIndependent.pair_iff] at hzf
  rcases h5 with h5 | h5
  · set m := (y0 + y1) / 2 with hm
    refine hM n X S Y T (z - m • f) f hX hn hS hY hdis hT h21 ?_ ?_ (fun b hb => hf b (hY hb)) ?_
    · rw [LinearIndependent.pair_iff]
      intro p q h
      have := hzf p (q - p * m) (by rw [← h]; module)
      refine ⟨this.1, ?_⟩
      have h3 := this.2
      rwa [this.1, zero_mul, sub_zero] at h3
    · intro a ha
      have : (z - m • f) a = (z a / f a - m) * f a := by
        rw [sub_mul, ← key a (hS ha)]; rfl
      rw [this]
      exact mul_pos (by linarith [(hx a ha).1]) (hf a (hS ha))
    · intro a ha b hb
      have e1 : (z - m • f) a = (z a / f a - m) * f a := by
        rw [sub_mul, ← key a (hS ha)]; rfl
      have e2 : (z - m • f) b = (z b / f b - m) * f b := by
        rw [sub_mul, ← key b (hY hb)]; rfl
      have p1 := hf a (hS ha)
      have p2 := hf b (hY hb)
      rw [e1, e2, abs_mul, abs_of_pos p1, abs_of_pos p2]
      have : |z b / f b - m| ≤ 5 / 7 * (z a / f a - m) := by
        rw [abs_le]
        constructor <;> linarith [(hx a ha).1, (hy b hb).1, (hy b hb).2]
      calc f a * (|z b / f b - m| * f b) = |z b / f b - m| * (f a * f b) := by ring
        _ ≤ 5 / 7 * (z a / f a - m) * (f a * f b) := mul_le_mul_of_nonneg_right this (mul_pos p1 p2).le
        _ = _ := by ring
  · set m := (x0 + x1) / 2 with hm
    refine hM n X S Y T f (m • f - z) hX hn hS hY hdis hT h21 ?_ (fun a ha => hf a (hS ha)) ?_ ?_
    · rw [LinearIndependent.pair_iff]
      intro p q h
      have := hzf (-q) (p + q * m) (by rw [← h]; module)
      have h1 : q = 0 := neg_eq_zero.mp this.1
      refine ⟨?_, h1⟩
      have h3 := this.2
      rwa [h1, zero_mul, add_zero] at h3
    · intro a ha
      have : (m • f - z) a = (m - z a / f a) * f a := by
        rw [sub_mul, ← key a (hY ha)]; rfl
      rw [this]
      exact mul_pos (by linarith [(hy a ha).2]) (hf a (hY ha))
    · intro a ha b hb
      have e1 : (m • f - z) a = (m - z a / f a) * f a := by
        rw [sub_mul, ← key a (hS ha)]; rfl
      have e2 : (m • f - z) b = (m - z b / f b) * f b := by
        rw [sub_mul, ← key b (hY hb)]; rfl
      have p1 := hf a (hS ha)
      have p2 := hf b (hY hb)
      rw [e1, e2, abs_mul, abs_of_pos p1, abs_of_pos p2]
      have : |m - z a / f a| ≤ 5 / 7 * (m - z b / f b) := by
        rw [abs_le]
        constructor <;> linarith [(hx a ha).1, (hx a ha).2, (hy b hb).2]
      calc |m - z a / f a| * f a * f b = |m - z a / f a| * (f a * f b) := by ring
        _ ≤ 5 / 7 * (m - z b / f b) * (f a * f b) := mul_le_mul_of_nonneg_right this (mul_pos p1 p2).le
        _ = _ := by ring

/-- The mirror image of `separated`: `S` to the left of `Y`. -/
lemma separated' {O₁ O₂ : Set V5} {M : ℕ} (hM : Lemma1Bound O₁ O₂ (5 / 7) M) {n : ℕ} {X S Y : Finset V5}
    {T : Finset (Finset V5)} {f z : V5 →ₗ[ℝ] ℝ} (hX : Config X) (hn : X.card ≤ n) (hS : S ⊆ X) (hY : Y ⊆ X)
    (hT : LinFam X T) (h21 : ∀ t ∈ T, TwoOne S Y t) (hf : ∀ x ∈ X, 0 < f x)
    (hzf : LinearIndependent ℝ ![z, f]) {y0 y1 x0 x1 : ℝ} (hy : ∀ y ∈ Y, y0 ≤ z y / f y ∧ z y / f y ≤ y1)
    (hx : ∀ x ∈ S, x0 ≤ z x / f x ∧ z x / f x ≤ x1) (hg : x1 < y0)
    (h5 : y1 - y0 ≤ 5 * (y0 - x1) ∨ x1 - x0 ≤ 5 * (y0 - x1)) : T.card ≤ M * lam2 O₁ O₂ n := by
  refine separated hM (z := -z) (f := f) (y0 := -y1) (y1 := -y0) (x0 := -x1) (x1 := -x0) hX hn hS hY hT h21 hf
    ?_ ?_ ?_ (by linarith) ?_
  · rw [LinearIndependent.pair_iff] at hzf ⊢
    intro p q h
    have := hzf (-p) q (by rw [← h]; module)
    exact ⟨neg_eq_zero.mp this.1, this.2⟩
  · intro y h; simp only [LinearMap.neg_apply, neg_div]
    exact ⟨neg_le_neg (hy y h).2, neg_le_neg (hy y h).1⟩
  · intro y h; simp only [LinearMap.neg_apply, neg_div]
    exact ⟨neg_le_neg (hx y h).2, neg_le_neg (hx y h).1⟩
  · rcases h5 with h | h
    · left; linarith
    · right; linarith

end Shapes
