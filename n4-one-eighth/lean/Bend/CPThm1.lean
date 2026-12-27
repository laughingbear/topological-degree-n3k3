import Bend.CPOne

/-!
# Theorem 1 of P1083 for every strictly convex polygon (no general position)
-/
open Finset Filter Topology
namespace Shapes.CP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the start heights, moved a little -/
def mv (pos : ι → ℕ) (s : ι → ℝ) (ε : ℝ) (c : ι) : ℝ := s c + ε ^ (pos c + 1)

lemma low_stable {pos : ι → ℕ} {z : ι → Pl} {s d : ι → ℝ} {t : ℝ} {S : Finset ι} {a x b : ι} (o : orient (z a) (z x) (z b) ≠ 0)
    (h : Low z (ht s d t) S a x b) : ∀ᶠ ε in 𝓝 (0 : ℝ), Low z (ht (mv pos s ε) d t) S a x b := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h
  have o1 : orient (z x) (z a) (z b) ≠ 0 := by
    have : orient (z x) (z a) (z b) = - orient (z a) (z x) (z b) := by unfold orient; ring
    rw [this]; exact neg_ne_zero.mpr o
  have o3 : orient (z a) (z b) (z x) ≠ 0 := by
    have : orient (z a) (z b) (z x) = - orient (z a) (z x) (z b) := by unfold orient; ring
    rw [this]; exact neg_ne_zero.mpr o
  let gg : ℝ → Aff := fun ε => g + ((ε ^ (pos a + 1) / orient (z x) (z a) (z b)) • lin (z x) (z b) + ((ε ^ (pos x + 1) / orient (z a) (z x) (z b)) • lin (z a) (z b)
    + (ε ^ (pos b + 1) / orient (z a) (z b) (z x)) • lin (z a) (z x)))
  have eg : ∀ ε p, ev (gg ε) p = ev g p + (ε ^ (pos a + 1) / orient (z x) (z a) (z b) * orient (z x) p (z b) + (ε ^ (pos x + 1) / orient (z a) (z x) (z b) * orient (z a) p (z b)
    + ε ^ (pos b + 1) / orient (z a) (z b) (z x) * orient (z a) p (z x))) := fun ε p => by
    simp only [gg, ev_add, ev_smul, ev_lin]
  have z1 : ∀ p q : Pl, orient p p q = 0 := fun p q => by unfold orient; ring
  have z2 : ∀ p q : Pl, orient p q q = 0 := fun p q => by unfold orient; ring
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c ∈ S, c ≠ a → c ≠ x → c ≠ b → ev (gg ε) (z c) < ht (mv pos s ε) d t c := by
    rw [Filter.eventually_all_finset]
    intro c hc
    by_cases h : c ≠ a ∧ c ≠ x ∧ c ≠ b
    · have l := g4 c hc h.1 h.2.1 h.2.2
      have ct : ContinuousAt (fun ε => ht (mv pos s ε) d t c - ev (gg ε) (z c)) 0 := by
        simp only [eg, ht, mv]
        fun_prop
      have p0 : 0 < (fun ε => ht (mv pos s ε) d t c - ev (gg ε) (z c)) 0 := by
        simp only [eg, ht, mv]
        unfold ht at l
        simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero]
        linarith
      filter_upwards [ct.eventually (lt_mem_nhds p0)] with ε hε _ _ _
      linarith
    · filter_upwards with ε h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ h
  filter_upwards [ev1] with ε hε
  refine ⟨gg ε, ?_, ?_, ?_, hε⟩
  · rw [eg, g1, z1, z1, div_mul_cancel₀ _ o1]; unfold ht mv; ring
  · rw [eg, g2, z1, z2, div_mul_cancel₀ _ o]; unfold ht mv; ring
  · rw [eg, g3, z2, z2, div_mul_cancel₀ _ o3]; unfold ht mv; ring

lemma gen_ev {pos : ι → ℕ} {z : ι → Pl} (hz : Conv pos z) (s d : ι → ℝ) (t : ℝ) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Gen pos z (ht (mv pos s ε) d t) := by
  have key : ∀ p q r u : ι, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), pos p < pos q → pos q < pos r → pos r < pos u → ∀ g : Aff,
      ¬ (ev g (z p) = ht (mv pos s ε) d t p ∧ ev g (z q) = ht (mv pos s ε) d t q ∧ ev g (z r) = ht (mv pos s ε) d t r ∧ ev g (z u) = ht (mv pos s ε) d t u) := by
    intro p q r u
    by_cases h : pos p < pos q ∧ pos q < pos r ∧ pos r < pos u
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨w1, e1⟩ : ∃ w, w = orient (z q) (z r) (z u) := ⟨_, rfl⟩
      obtain ⟨w2, e2⟩ : ∃ w, w = orient (z p) (z r) (z u) := ⟨_, rfl⟩
      obtain ⟨w3, e3⟩ : ∃ w, w = orient (z p) (z q) (z u) := ⟨_, rfl⟩
      obtain ⟨w4, e4⟩ : ∃ w, w = orient (z p) (z q) (z r) := ⟨_, rfl⟩
      have w0 : w1 ≠ 0 := by rw [e1]; exact (hz _ _ _ h2 h3).ne'
      let P : Polynomial ℝ := Polynomial.C (w1 * ht s d t p + w3 * ht s d t r - w2 * ht s d t q - w4 * ht s d t u) + (Polynomial.C w1 * Polynomial.X ^ (pos p + 1)
        + Polynomial.C w3 * Polynomial.X ^ (pos r + 1) - Polynomial.C w2 * Polynomial.X ^ (pos q + 1) - Polynomial.C w4 * Polynomial.X ^ (pos u + 1))
      have P0 : P ≠ 0 := fun e => by
        have := congrArg (fun Q => Q.coeff (pos p + 1)) e
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        rw [if_neg (show ¬ pos p + 1 = pos r + 1 by omega), if_neg (show ¬ pos p + 1 = pos q + 1 by omega), if_neg (show ¬ pos p + 1 = pos u + 1 by omega)] at this
        simp at this
        exact w0 this
      have fin : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ∉ (P.roots.toFinset : Set ℝ) := by
        have h1 : (((P.roots.toFinset : Set ℝ) \ {0})ᶜ) ∈ 𝓝 (0 : ℝ) :=
          ((P.roots.toFinset.finite_toSet.subset Set.diff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ε h2 h3 h4
        exact h2 ⟨h4, h3⟩
      filter_upwards [fin] with ε hε _ _ _ g hg
      obtain ⟨g1, g2, g3, g4⟩ := hg
      apply hε
      rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots P0, Polynomial.IsRoot.def]
      have dd := dep g (z p) (z q) (z r) (z u)
      rw [g1, g2, g3, g4, ← e1, ← e2, ← e3, ← e4] at dd
      simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      unfold ht mv at dd
      unfold ht
      linarith
    · filter_upwards with ε h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ h
  have := Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr fun r => Filter.eventually_all.mpr fun u => key p q r u
  filter_upwards [this] with ε hε g p q r u h1 h2 h3
  exact hε p q r u h1 h2 h3 g

/-- **Theorem 1 of P1083.**  `pos` gives the cyclic order of the corners (cut open between `B` and `A`), `ρ` cuts the members, in order of time, into `G` groups
with a common `X`-corner in each. -/
theorem theorem1 {pos : ι → ℕ} (inj : Function.Injective pos) {z : ι → Pl} (hz : Conv pos z) {A X B : Finset ι}
    (hA : ∀ a ∈ A, ∀ x ∈ X, pos a < pos x) (hB : ∀ b ∈ B, ∀ x ∈ X, pos x < pos b) (s d : ι → ℝ) (F : Finset (ι × ι × ι)) (τ : ι × ι × ι → ℝ)
    (mem : ∀ f ∈ F, f.1 ∈ A ∧ f.2.1 ∈ X ∧ f.2.2 ∈ B ∧ Low z (ht s d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2)
    (sax : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f') (sxb : ∀ f ∈ F, ∀ f' ∈ F, f.2.1 = f'.2.1 → f.2.2 = f'.2.2 → f = f')
    (sab : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.2 = f'.2.2 → f = f') (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ F, ρ f < G)
    (hm : ∀ f ∈ F, ∀ f' ∈ F, τ f ≤ τ f' → ρ f ≤ ρ f') (hx : ∀ f ∈ F, ∀ f' ∈ F, ρ f = ρ f' → f.2.1 = f'.2.1) :
    (F.card : ℝ) ≤ 300 * (Real.sqrt (A.card * B.card * G) + A.card + B.card + X.card) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨f0, hf0⟩
  · simp; positivity
  obtain ⟨ma, mx, mb, _⟩ := mem f0 hf0
  set F' := F.filter fun f => f.1 ≠ f0.1 ∧ f.2.2 ≠ f0.2.2 with hF'
  have sF : ∀ f ∈ F', f ∈ F := fun f h => (mem_filter.mp h).1
  have G1 : 1 ≤ G := by have := hG f0 hf0; omega
  -- members through the two extra corners
  have few : F.card ≤ F'.card + 2 * X.card := by
    have h1 : (F.filter fun f => f.1 = f0.1).card ≤ X.card := card_le_card_of_injOn (fun f => f.2.1) (fun f hf => (mem f (mem_filter.mp hf).1).2.1)
      fun f hf f' hf' e => sax f (mem_filter.mp hf).1 f' (mem_filter.mp hf').1 ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm) e
    have h2 : (F.filter fun f => f.2.2 = f0.2.2).card ≤ X.card := card_le_card_of_injOn (fun f => f.2.1) (fun f hf => (mem f (mem_filter.mp hf).1).2.1)
      fun f hf f' hf' e => sxb f (mem_filter.mp hf).1 f' (mem_filter.mp hf').1 e ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm)
    have h3 : F ⊆ F' ∪ ((F.filter fun f => f.1 = f0.1) ∪ (F.filter fun f => f.2.2 = f0.2.2)) := fun f hf => by
      by_cases a : f.1 = f0.1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hf, a⟩))
      by_cases b : f.2.2 = f0.2.2
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hf, b⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hf, a, b⟩)
    have := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  have few' : (F.card : ℝ) ≤ F'.card + 2 * X.card := by exact_mod_cast few
  suffices h : (F'.card : ℝ) ≤ 300 * (Real.sqrt (A.card * B.card * G) + A.card + B.card) by
    have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    linarith
  rcases F'.eq_empty_or_nonempty with e | ne
  · rw [e]; simp; positivity
  have Mpos : 0 < F'.card := card_pos.mpr ne
  -- general position at the member times
  obtain ⟨s', l', g'⟩ : ∃ s' : ι → ℝ, (∀ f ∈ F, Low z (ht s' d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2) ∧ ∀ f ∈ F, Gen pos z (ht s' d (τ f)) := by
    have e1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ f ∈ F, Low z (ht (mv pos s ε) d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2 := by
      rw [Filter.eventually_all_finset]
      intro f hf
      obtain ⟨h1, h2, h3, h4⟩ := mem f hf
      exact (low_stable (hz _ _ _ (hA _ h1 _ h2) (hB _ h3 _ h2)).ne' h4).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ f ∈ F, Gen pos z (ht (mv pos s ε) d (τ f)) := by
      rw [Filter.eventually_all_finset]
      exact fun f _ => gen_ev hz s d (τ f)
    obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
    exact ⟨_, h1, h2⟩
  -- the members in order of time
  let e0 : Fin F'.card ≃ F' := F'.equivFin.symm
  let σ := Tuple.sort fun i => τ (e0 i).1
  have srt : Monotone fun i => τ (e0 (σ i)).1 := Tuple.monotone_sort fun i => τ (e0 i).1
  let φ : ℕ → ι × ι × ι := fun k => (e0 (σ (if h : k < F'.card then ⟨k, h⟩ else ⟨0, Mpos⟩))).1
  have φm : ∀ k, φ k ∈ F' := fun k => (e0 (σ _)).2
  have φF : ∀ k, φ k ∈ F := fun k => sF _ (φm k)
  have φi : ∀ i j, i < F'.card → j < F'.card → φ i = φ j → i = j := fun i j hi hj e => by
    have := σ.injective (e0.injective (Subtype.ext e))
    rw [dif_pos hi, dif_pos hj] at this
    exact congrArg Fin.val this
  have φs : ∀ i j, i ≤ j → j < F'.card → τ (φ i) ≤ τ (φ j) := fun i j h hj => by
    have := srt (show (⟨i, by omega⟩ : Fin F'.card) ≤ ⟨j, hj⟩ from h)
    simp only [φ, dif_pos hj, dif_pos (show i < F'.card by omega)]
    exact this
  let S : Mem ι F'.card G :=
    { pos := pos, inj := inj, z := z, conv := hz, A := A, X := X, B := B, hA := hA, hB := hB, s := s', d := d
      t := fun k => τ (φ k)
      mono := φs
      gen := fun k _ => g' _ (φF k)
      a0 := f0.1, b0 := f0.2.2, ha0 := ma, hb0 := mb
      a := fun k => ⟨(φ k).1, (mem _ (φF k)).1, (mem_filter.mp (φm k)).2.1⟩
      x := fun k => (φ k).2.1
      b := fun k => ⟨(φ k).2.2, (mem _ (φF k)).2.2.1, (mem_filter.mp (φm k)).2.2⟩
      hx := fun k => (mem _ (φF k)).2.1
      low := fun k _ => l' _ (φF k)
      r := fun k => ρ (φ k)
      rm := fun i j h hj => hm _ (φF i) _ (φF j) (φs i j h hj)
      rG := fun k _ => hG _ (φF k)
      rx := fun i j _ _ h => hx _ (φF i) _ (φF j) h
      fa := fun i j hi hj h h' => φi i j hi hj (sax _ (φF i) _ (φF j) (Subtype.ext_iff.mp h') h)
      fb := fun i j hi hj h h' => φi i j hi hj (sxb _ (φF i) _ (φF j) h (Subtype.ext_iff.mp h'))
      fx := fun i j hi hj h h' => φi i j hi hj (sab _ (φF i) _ (φF j) (Subtype.ext_iff.mp h) (Subtype.ext_iff.mp h')) }
  exact S.bound G1
end Shapes.CP
#print axioms Shapes.CP.theorem1
