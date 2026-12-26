import Curve.Count
import Mathlib.Algebra.Polynomial.Roots

/-!
# Moving a configuration to general position; Theorem 4
-/
open Finset Topology
namespace Shapes.Curve
variable {P Q X R : Type}

/-! ### the move -/

/-- different numbers for different indices -/
noncomputable def mu [Fintype R] (i : R) : ℝ := ((Fintype.equivFin R i : ℕ) : ℝ)

lemma mu_ne [Fintype R] {i j : R} (h : i ≠ j) : mu j - mu i ≠ 0 := by
  intro e
  have : ((Fintype.equivFin R j : ℕ) : ℝ) = ((Fintype.equivFin R i : ℕ) : ℝ) := by unfold mu at e; linarith
  exact h ((Fintype.equivFin R).injective (Fin.ext (Nat.cast_injective this))).symm

noncomputable def mvA [Fintype R] (p : R → Aff) (e : ℝ) (i : R) : Aff := ((p i).1 + e * mu i, (p i).2.1 + e * mu i ^ 2, (p i).2.2 + e * mu i ^ 3)

/-- the moved configuration: `z = (e, d)`, functions moved by `e`, all `h` raised by `d` -/
noncomputable def mv [Fintype P] [Fintype Q] (K : Conf P Q X) (z : ℝ × ℝ) : Conf P Q X where
  p := mvA K.p z.1
  q := mvA K.q z.1
  t := K.t
  h := fun x => K.h x + z.2
  tpos := K.tpos

lemma mvA_cont [Fintype R] (p : R → Aff) (i : R) {f : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hf : ContinuousAt f z) : ContinuousAt (fun z => ev (mvA p z.1 i) (f z)) z := by
  unfold ev mvA; fun_prop

lemma mvA_zero [Fintype R] (p : R → Aff) (i : R) (v : ℝ × ℝ) : ev (mvA p 0 i) v = ev (p i) v := by unfold ev mvA; simp

/-- members survive every small move -/
lemma stay [Fintype P] [Fintype Q] [Fintype X] {K : Conf P Q X} (S : Sg K) {m : P × Q × X} (hm : Member K m) : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Member (mv K z) m := by
  obtain ⟨i, j, x⟩ := m
  obtain ⟨v, h1, h2, h3, h4⟩ := hm
  dsimp only at h1 h2 h3 h4
  let D : ℝ × ℝ → ℝ := fun z => (mvA K.p z.1 i).1 + K.t x * (mvA K.q z.1 j).1
  let s : ℝ × ℝ → ℝ := fun z => -(ev (mvA K.p z.1 i) v + K.t x * ev (mvA K.q z.1 j) v - (K.h x + z.2)) / D z
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (v.1 + s z, v.2)
  have D0 : D 0 ≠ 0 := by
    have := add_pos (S.p1 i) (mul_pos (K.tpos x) (S.q1 j))
    simp only [D, mvA, Prod.fst_zero, zero_mul, add_zero]; exact this.ne'
  have Dc : ContinuousAt D 0 := by simp only [D, mvA]; fun_prop
  have cv : ContinuousAt (fun _ : ℝ × ℝ => v) 0 := continuousAt_const
  have sc : ContinuousAt s 0 := by
    refine ContinuousAt.div ?_ Dc D0
    exact (((mvA_cont K.p i cv).add (continuousAt_const.mul (mvA_cont K.q j cv))).sub (continuousAt_const.add continuous_snd.continuousAt)).neg
  have fc : ContinuousAt f 0 := by simp only [f]; exact (continuousAt_const.add sc).prodMk continuousAt_const
  have s0 : s 0 = 0 := by
    simp only [s, Prod.fst_zero, Prod.snd_zero, mvA_zero, add_zero, h3, neg_zero, zero_div]
  have f0 : f 0 = v := by simp only [f, s0, add_zero]
  have e1 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ k, k ≠ i → ev (mvA K.p z.1 i) (f z) < ev (mvA K.p z.1 k) (f z) := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    refine ((mvA_cont K.p i fc).eventually_lt (mvA_cont K.p k fc) ?_).mono fun _ h _ => h
    simp only [Prod.fst_zero, mvA_zero, f0]; exact h1 k hk
  have e2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ k, k ≠ j → ev (mvA K.q z.1 j) (f z) < ev (mvA K.q z.1 k) (f z) := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    refine ((mvA_cont K.q j fc).eventually_lt (mvA_cont K.q k fc) ?_).mono fun _ h _ => h
    simp only [Prod.fst_zero, mvA_zero, f0]; exact h2 k hk
  have e3 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ y, y ≠ x → ev (mvA K.p z.1 i) (f z) + K.t y * ev (mvA K.q z.1 j) (f z) - (K.h y + z.2) < 0 := by
    rw [Filter.eventually_all]; intro y
    by_cases hy : y = x
    · exact Filter.Eventually.of_forall fun _ h => absurd hy h
    have c : ContinuousAt (fun z : ℝ × ℝ => ev (mvA K.p z.1 i) (f z) + K.t y * ev (mvA K.q z.1 j) (f z) - (K.h y + z.2)) 0 :=
      ((mvA_cont K.p i fc).add (continuousAt_const.mul (mvA_cont K.q j fc))).sub (continuousAt_const.add continuous_snd.continuousAt)
    refine (c.eventually_lt continuousAt_const ?_).mono fun _ h _ => h
    simp only [Prod.fst_zero, Prod.snd_zero, mvA_zero, f0, add_zero]; exact h4 y hy
  filter_upwards [e1, e2, e3, Dc.eventually_ne D0] with z a b c d
  refine ⟨f z, a, b, ?_, c⟩
  show ev (mvA K.p z.1 i) (f z) + K.t x * ev (mvA K.q z.1 j) (f z) - (K.h x + z.2) = 0
  have g : ∀ q : Aff, ev q (f z) = ev q v + q.1 * s z := fun q => by simp only [ev, f]; ring
  have : D z * s z = -(ev (mvA K.p z.1 i) v + K.t x * ev (mvA K.q z.1 j) v - (K.h x + z.2)) := mul_div_cancel₀ _ d
  rw [g, g]; simp only [D] at this; linarith

lemma stay_sg [Fintype P] [Fintype Q] {K : Conf P Q X} (S : Sg K) : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Sg (mv K z) := by
  have a : ∀ i, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < (mvA K.p z.1 i).1 := fun i => by
    have c : ContinuousAt (fun z : ℝ × ℝ => (mvA K.p z.1 i).1) 0 := by unfold mvA; fun_prop
    exact continuousAt_const.eventually_lt c (by simp only [mvA, Prod.fst_zero, zero_mul, add_zero]; exact S.p1 i)
  have b : ∀ i, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < (mvA K.p z.1 i).2.1 := fun i => by
    have c : ContinuousAt (fun z : ℝ × ℝ => (mvA K.p z.1 i).2.1) 0 := by unfold mvA; fun_prop
    exact continuousAt_const.eventually_lt c (by simp only [mvA, Prod.fst_zero, zero_mul, add_zero]; exact S.p2 i)
  have c : ∀ i, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < (mvA K.q z.1 i).1 := fun i => by
    have c : ContinuousAt (fun z : ℝ × ℝ => (mvA K.q z.1 i).1) 0 := by unfold mvA; fun_prop
    exact continuousAt_const.eventually_lt c (by simp only [mvA, Prod.fst_zero, zero_mul, add_zero]; exact S.q1 i)
  have d : ∀ i, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), (mvA K.q z.1 i).2.1 < 0 := fun i => by
    have c : ContinuousAt (fun z : ℝ × ℝ => (mvA K.q z.1 i).2.1) 0 := by unfold mvA; fun_prop
    exact c.eventually_lt continuousAt_const (by simp only [mvA, Prod.fst_zero, zero_mul, add_zero]; exact S.q2 i)
  filter_upwards [Filter.eventually_all.mpr a, Filter.eventually_all.mpr b, Filter.eventually_all.mpr c, Filter.eventually_all.mpr d] with z a b c d
  exact ⟨a, b, c, d⟩

/-! ### almost every small move gives general position -/

lemma fin_roots (a b c d : ℝ) (h : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) : {e : ℝ | a + b * e + c * e ^ 2 + d * e ^ 3 = 0}.Finite := by
  open Polynomial in
  let f : ℝ[X] := C a + C b * X + C c * X ^ 2 + C d * X ^ 3
  have hf : f ≠ 0 := fun h0 => by
    have c1 : f.coeff 1 = b := by simp [f, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    have c2 : f.coeff 2 = c := by simp [f, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    have c3 : f.coeff 3 = d := by simp [f, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    rw [h0, Polynomial.coeff_zero] at c1 c2 c3
    rcases h with h | h | h
    exacts [h c1.symm, h c2.symm, h c3.symm]
  refine (Polynomial.finite_setOf_isRoot hf).subset fun e he => ?_
  simpa [f, Polynomial.IsRoot] using he

lemma ev_fin {S : Set ℝ} (h : S.Finite) : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∉ S := by
  have : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := (h.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with x a b hx
  exact a ⟨hx, b⟩

def det2 (u v w : Aff) : ℝ := (v.1 - u.1) * (w.2.1 - u.2.1) - (w.1 - u.1) * (v.2.1 - u.2.1)
def det3 (u v w z : Aff) : ℝ :=
  (v.1 - u.1) * ((w.2.1 - u.2.1) * (z.2.2 - u.2.2) - (z.2.1 - u.2.1) * (w.2.2 - u.2.2)) -
  (w.1 - u.1) * ((v.2.1 - u.2.1) * (z.2.2 - u.2.2) - (z.2.1 - u.2.1) * (v.2.2 - u.2.2)) +
  (z.1 - u.1) * ((v.2.1 - u.2.1) * (w.2.2 - u.2.2) - (w.2.1 - u.2.1) * (v.2.2 - u.2.2))

lemma gen1 [Fintype R] (p : R → Aff) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i j, i ≠ j → (mvA p e i).1 ≠ (mvA p e j).1 := by
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  filter_upwards [ev_fin (fin_roots ((p j).1 - (p i).1) (mu j - mu i) 0 0 (Or.inl (mu_ne h)))] with e he _ h'
  refine he ?_
  show _ = _
  simp only [mvA] at h'; linarith

lemma gen2 [Fintype R] (p : R → Aff) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det2 (mvA p e i) (mvA p e j) (mvA p e k) ≠ 0 := by
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro k
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · obtain ⟨a, b, c⟩ := h
    have nz : (mu j - mu i) * (mu k ^ 2 - mu i ^ 2) - (mu k - mu i) * (mu j ^ 2 - mu i ^ 2) ≠ 0 := by
      have := mul_ne_zero (mul_ne_zero (mu_ne a) (mu_ne b)) (mu_ne c)
      intro h; apply this; linear_combination h
    filter_upwards [ev_fin (fin_roots (det2 (p i) (p j) (p k))
      (((p j).1 - (p i).1) * (mu k ^ 2 - mu i ^ 2) + (mu j - mu i) * ((p k).2.1 - (p i).2.1) - (((p k).1 - (p i).1) * (mu j ^ 2 - mu i ^ 2) + (mu k - mu i) * ((p j).2.1 - (p i).2.1)))
      _ 0 (Or.inr (Or.inl nz)))] with e he _ _ _ h'
    refine he ?_
    show _ = _
    refine Eq.trans ?_ h'; simp only [mvA, det2]; ring
  · refine Filter.Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h

lemma gen3 [Fintype R] (p : R → Aff) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    det3 (mvA p e i) (mvA p e j) (mvA p e k) (mvA p e l) ≠ 0 := by
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro k; rw [Filter.eventually_all]; intro l
  by_cases h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  · obtain ⟨a, b, c, d, e, f⟩ := h
    let w : R → Aff := fun i => (mu i, mu i ^ 2, mu i ^ 3)
    have nz : det3 (w i) (w j) (w k) (w l) ≠ 0 := by
      have := mul_ne_zero (mul_ne_zero (mul_ne_zero (mu_ne a) (mu_ne b)) (mu_ne c)) (mul_ne_zero (mul_ne_zero (mu_ne d) (mu_ne e)) (mu_ne f))
      intro h; apply this; simp only [det3, w] at h; linear_combination h
    -- the two middle coefficients, read off from the values at 1 and -1
    let g : ℝ → ℝ := fun e => det3 (mvA p e i) (mvA p e j) (mvA p e k) (mvA p e l)
    let D := det3 (w i) (w j) (w k) (w l)
    filter_upwards [ev_fin (fin_roots (g 0) ((g 1 - g (-1)) / 2 - D) ((g 1 + g (-1)) / 2 - g 0) D (Or.inr (Or.inr nz)))] with e he _ _ _ _ _ _ h'
    refine he ?_
    show _ = _
    refine Eq.trans ?_ h'; simp only [g, D, w, mvA, det3]; ring
  · refine Filter.Eventually.of_forall fun _ a b c d e f => absurd ⟨a, b, c, d, e, f⟩ h

/-- three functions with different walls meet in at most one point -/
lemma one_pt {u v w : Aff} (h : det2 u v w ≠ 0) {a b : ℝ × ℝ} (a1 : ev u a = ev v a) (a2 : ev u a = ev w a) (b1 : ev u b = ev v b) (b2 : ev u b = ev w b) :
    a = b := by
  simp only [ev, det2] at *
  refine Prod.ext ?_ ?_
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination (-(w.2.1 - u.2.1)) * (a1 - b1) + (v.2.1 - u.2.1) * (a2 - b2)
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination ((w.1 - u.1)) * (a1 - b1) - (v.1 - u.1) * (a2 - b2)

lemma no_four {p : R → Aff} (h : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → det3 (p i) (p j) (p k) (p l) ≠ 0) : NoFour p := by
  rintro i j k l v a b c d e f ⟨h1, h2, h3⟩
  apply h i j k l a b c d e f
  simp only [ev, det3] at *
  linear_combination (-((p k).1 - (p i).1) * ((p l).2.1 - (p i).2.1) + ((p l).1 - (p i).1) * ((p k).2.1 - (p i).2.1)) * h1
    + (((p j).1 - (p i).1) * ((p l).2.1 - (p i).2.1) - ((p l).1 - (p i).1) * ((p j).2.1 - (p i).2.1)) * h2
    + (-((p j).1 - (p i).1) * ((p k).2.1 - (p i).2.1) + ((p k).1 - (p i).1) * ((p j).2.1 - (p i).2.1)) * h3

section
variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype R] [Nonempty R]

/-- almost no shift `d` of the `h` puts a corner of the map of `r` on the curve -/
lemma gen4 (K : Conf P Q X) (e : ℝ) (r : R → Aff) (hr : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det2 (r i) (r j) (r k) ≠ 0) :
    ∀ᶠ d in 𝓝[≠] (0 : ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ v, On (mv K (e, d)) v → ¬ (ev (r i) v = ev (r j) v ∧ ev (r i) v = ev (r k) v) := by
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro k
  by_cases h : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ ∃ v, ev (r i) v = ev (r j) v ∧ ev (r i) v = ev (r k) v
  · obtain ⟨⟨a, b, c⟩, v0, h1, h2⟩ := h
    filter_upwards [ev_fin (Set.finite_range fun y => FF (mv K (e, 0)) y v0)] with d hd _ _ _ v ⟨_, y, hy⟩ ⟨g1, g2⟩
    refine hd ⟨y, ?_⟩
    rw [one_pt (hr i j k a b c) g1 g2 h1 h2] at hy
    simp only [FF, mv, add_zero] at hy ⊢
    linarith
  · refine Filter.Eventually.of_forall fun d a b c v _ g => h ⟨⟨a, b, c⟩, v, g⟩

/-- **Theorem 4 in standard coordinates** -/
theorem main_sg {K : Conf P Q X} (S : Sg K) (M : Finset (P × Q × X)) (hM : Family K M) :
    (M.card : ℝ) ≤ 2 * Fintype.card X + 27 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X) := by
  have a : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ m ∈ M, Member (mv K z) m := by
    rw [Filter.eventually_all_finset]; exact fun m hm => stay S (hM.1 m hm)
  have b := a.and (stay_sg S)
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at b
  have b := b.curry
  obtain ⟨e, he, e1, e2, e3, e4, e5, e6⟩ := ((b.filter_mono nhdsWithin_le_nhds).and ((gen1 K.p).and ((gen1 K.q).and ((gen2 K.p).and ((gen2 K.q).and
    ((gen3 K.p).and (gen3 K.q))))))).exists
  obtain ⟨d, ⟨hd, Sd⟩, d1, d2⟩ := ((he.filter_mono nhdsWithin_le_nhds).and ((gen4 K e _ e3).and (gen4 K e _ e4))).exists
  refine main_gen Sd ⟨fun i j h => by_contra fun hn => e1 i j hn h, fun i j h => by_contra fun hn => e2 i j hn h, no_four e5, no_four e6, ?_, ?_⟩ M ⟨hd, hM.2⟩
  · rintro s i j k a b c ⟨h1, h2, h3⟩
    exact d1 i j k a b c _ (GG_on Sd s) ⟨h1.trans h2.symm, h1.trans h3.symm⟩
  · rintro s i j k a b c ⟨h1, h2, h3⟩
    exact d2 i j k a b c _ (GG_on Sd s) ⟨h1.trans h2.symm, h1.trans h3.symm⟩
end

/-! ### any linear coordinates -/

/-- `p` in the coordinates with basis vectors `e`, `d` -/
def chg (e d : ℝ × ℝ) (p : Aff) : Aff := (p.1 * e.1 + p.2.1 * e.2, p.1 * d.1 + p.2.1 * d.2, p.2.2)

/-- **Theorem 4 of P832 holds.** -/
theorem theorem4 : Theorem4 := by
  intro P Q X _ _ _ K M ⟨e, d, hD, hp, hq⟩ hM
  rcases M.eq_empty_or_nonempty with rfl | ⟨m0, _⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  haveI : Nonempty P := ⟨m0.1⟩
  haveI : Nonempty Q := ⟨m0.2.1⟩
  haveI : Nonempty X := ⟨m0.2.2⟩
  let K' : Conf P Q X := ⟨fun i => chg e d (K.p i), fun j => chg e d (K.q j), K.t, K.h, K.tpos⟩
  have S : Sg K' := ⟨fun i => (hp i).1, fun i => (hp i).2, fun j => (hq j).1, fun j => (hq j).2⟩
  refine main_sg S M ⟨fun m hm => ?_, hM.2⟩
  obtain ⟨v, h⟩ := hM.1 m hm
  let v' : ℝ × ℝ := ((v.1 * d.2 - v.2 * d.1) / (e.1 * d.2 - e.2 * d.1), (e.1 * v.2 - e.2 * v.1) / (e.1 * d.2 - e.2 * d.1))
  have key : ∀ p : Aff, ev (chg e d p) v' = ev p v := fun p => by
    simp only [ev, chg, v']; field_simp; ring
  exact ⟨v', by simpa only [K', key] using h⟩

/-- **its second sentence** -/
theorem theorem4n : Theorem4n := by
  intro n P Q X _ _ _ K M hP hQ hX hS hM
  have h := theorem4 P Q X K M hS hM
  have p : (Fintype.card P : ℝ) ≤ n := by exact_mod_cast hP
  have q : (Fintype.card Q : ℝ) ≤ n := by exact_mod_cast hQ
  have x : (Fintype.card X : ℝ) ≤ n := by exact_mod_cast hX
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n * n * n) := by
    rw [Real.sqrt_eq_rpow, show (n : ℝ) * n * n = (n : ℝ) ^ (3 : ℝ) by norm_cast; ring, ← Real.rpow_mul n0]; norm_num
  have s1 : Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X) ≤ Real.sqrt (n * n * n) := Real.sqrt_le_sqrt (by gcongr)
  have s2 : (n : ℝ) ≤ Real.sqrt (n * n * n) := by
    apply Real.le_sqrt_of_sq_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg n0 n0]
  rw [e]; linarith

end Shapes.Curve
#print axioms Shapes.Curve.theorem4
#print axioms Shapes.Curve.theorem4n
