import JThm.Statement

/-!
# Theorem J: the curves `B_ax`, Facts 1 and 2 (Lemma "two curves cross at most twice")
-/
open Finset
namespace Shapes.JThm
open Shapes.Curve
variable {P Q X : Type} [Fintype Q] [Nonempty Q] {K : Conf P Q X}

/-- `E_ax = p + s_ax g - w_x` -/
noncomputable def E (K : Conf P Q X) (i : P) (x : X) (v : ℝ × ℝ) : ℝ := ev (K.p i) v + (K.t x - K.a2 i) * fm K.q v - ev (K.w x) v

lemma E_le (S : Up K) (i : P) (x : X) (v : ℝ × ℝ) (j : Q) : E K i x v ≤ ev (K.p i) v + (K.t x - K.a2 i) * ev (K.q j) v - ev (K.w x) v := by
  have := mul_le_mul_of_nonneg_left (fm_le K.q v j) (S.s i x).le
  unfold E; linarith

lemma E_ex (K : Conf P Q X) (i : P) (x : X) (v : ℝ × ℝ) : ∃ j, E K i x v = ev (K.p i) v + (K.t x - K.a2 i) * ev (K.q j) v - ev (K.w x) v := by
  obtain ⟨j, hj⟩ := fm_ex K.q v
  exact ⟨j, by unfold E; rw [hj]⟩

lemma E_strict (S : Up K) (i : P) (x : X) {a b s : ℝ} (h : a < b) : E K i x (a, s) < E K i x (b, s) := by
  obtain ⟨j, hw⟩ := E_ex K i x (b, s)
  have h1 := E_le S i x (a, s) j
  have h2 := mul_lt_mul_of_pos_left h (S.d i j x)
  rw [hw]; simp only [ev] at *; linarith

lemma E_conc (S : Up K) (i : P) (x : X) (α β : ℝ) {r s u : ℝ} (h1 : r ≤ s) (h2 : s ≤ u) :
    (u - s) * E K i x (pt α β r) + (s - r) * E K i x (pt α β u) ≤ (u - r) * E K i x (pt α β s) := by
  have b := mul_le_mul_of_nonneg_left (fm_conc K.q α β h1 h2) (S.s i x).le
  unfold E
  simp only [ev_pt]
  nlinarith

noncomputable def rr (K : Conf P Q X) (i : P) (x : X) (j : Q) (s : ℝ) : ℝ :=
  -(((K.p i).2.1 + (K.t x - K.a2 i) * (K.q j).2.1 - (K.w x).2.1) * s + ((K.p i).2.2 + (K.t x - K.a2 i) * (K.q j).2.2 - (K.w x).2.2)) /
    ((K.p i).1 + (K.t x - K.a2 i) * (K.q j).1 - (K.w x).1)

/-- **the curve `B_ax`** as a graph over the height -/
noncomputable def B (K : Conf P Q X) (i : P) (x : X) (s : ℝ) : ℝ := univ.sup' univ_nonempty fun j => rr K i x j s

lemma B_cont (K : Conf P Q X) (i : P) (x : X) : Continuous (B K i x) := by
  unfold B
  refine Continuous.finset_sup'_apply _ fun j _ => ?_
  unfold rr
  fun_prop

omit [Fintype Q] [Nonempty Q] in
lemma rr_eq (S : Up K) (i : P) (x : X) (j : Q) (s y : ℝ) : ev (K.p i) (y, s) + (K.t x - K.a2 i) * ev (K.q j) (y, s) - ev (K.w x) (y, s) =
    ((K.p i).1 + (K.t x - K.a2 i) * (K.q j).1 - (K.w x).1) * (y - rr K i x j s) := by
  have := (S.d i j x).ne'
  unfold rr ev; field_simp; ring

lemma E_B (S : Up K) (i : P) (x : X) (s : ℝ) : E K i x (B K i x s, s) = 0 := by
  apply le_antisymm
  · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Q)) fun j => rr K i x j s
    refine (E_le S i x _ j).trans (le_of_eq ?_)
    rw [rr_eq S, show B K i x s = rr K i x j s from hj, sub_self, mul_zero]
  · obtain ⟨j, hj⟩ := E_ex K i x (B K i x s, s)
    rw [hj, rr_eq S]
    exact mul_nonneg (S.d i j x).le (sub_nonneg.mpr (le_sup' (fun j => rr K i x j s) (mem_univ j)))

lemma pos_iff (S : Up K) (i : P) (x : X) (v : ℝ × ℝ) : 0 < E K i x v ↔ B K i x v.2 < v.1 := by
  have e := E_B S i x v.2
  constructor
  · intro h; by_contra hh; push Not at hh
    rcases hh.eq_or_lt with h' | h'
    · rw [← h'] at e; exact h.ne' e
    · have := E_strict S i x (s := v.2) h'; rw [e] at this; exact lt_asymm h this
  · intro h; have := E_strict S i x (s := v.2) h; rwa [e] at this

lemma neg_iff (S : Up K) (i : P) (x : X) (v : ℝ × ℝ) : E K i x v < 0 ↔ v.1 < B K i x v.2 := by
  have e := E_B S i x v.2
  constructor
  · intro h; by_contra hh; push Not at hh
    rcases hh.eq_or_lt with h' | h'
    · rw [h'] at e; exact h.ne e
    · have := E_strict S i x (s := v.2) h'; rw [e] at this; exact lt_asymm h this
  · intro h; have := E_strict S i x (s := v.2) h; rwa [e] at this

lemma zero_iff (S : Up K) (i : P) (x : X) (v : ℝ × ℝ) : E K i x v = 0 ↔ v.1 = B K i x v.2 := by
  constructor
  · intro h
    apply le_antisymm
    · by_contra hh; push Not at hh; have := (pos_iff S i x v).mpr hh; linarith
    · by_contra hh; push Not at hh; have := (neg_iff S i x v).mpr hh; linarith
  · intro h; have := E_B S i x v.2; rwa [← h] at this

/-- **Fact 2 (Lemma: two curves cross at most twice)**: if two curves meet at three heights, they agree in between -/
theorem cross_twice (S : Up K) (i i' : P) (x x' : X) {c1 c2 c3 : ℝ} (h12 : c1 < c2) (h23 : c2 < c3) (e1 : B K i x c1 = B K i' x' c1) (e2 : B K i x c2 = B K i' x' c2)
    (e3 : B K i x c3 = B K i' x' c3) {u : ℝ} (h1 : c1 ≤ u) (h2 : u ≤ c3) : B K i x u = B K i' x' u := by
  set s := K.t x - K.a2 i with hs
  set s' := K.t x' - K.a2 i' with hs'
  have s0 : 0 < s := S.s i x
  have s0' : 0 < s' := S.s i' x'
  -- `s' E - s E'` is affine: the function `A`
  let A : Aff := s' • (K.p i - K.w x) - s • (K.p i' - K.w x')
  have hA : ∀ v, s' * E K i x v - s * E K i' x' v = ev A v := fun v => by
    simp only [E, ev, A, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have zz : ∀ {c}, B K i x c = B K i' x' c → ev A (B K i x c, c) = 0 := fun {c} e => by
    rw [← hA, E_B S, e, E_B S]; ring
  have z1 := zz e1; have z2 := zz e2; have z3 := zz e3
  by_cases a0 : A.1 = 0
  · -- `A` vanishes identically, so both curves are the same
    have a1 : A.2.1 = 0 := by
      simp only [ev, a0, zero_mul, zero_add] at z1 z2
      have : A.2.1 * (c2 - c1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    have a2 : A.2.2 = 0 := by simp only [ev, a0, a1, zero_mul, zero_add] at z1; exact z1
    have : E K i' x' (B K i x u, u) = 0 := by
      have := hA (B K i x u, u)
      rw [E_B S] at this; simp only [ev, a0, a1, a2, zero_mul, add_zero, mul_zero, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left s0.ne'
    exact (zero_iff S i' x' _).mp this
  · -- the three points lie on one line
    let α := - A.2.1 / A.1
    let β := - A.2.2 / A.1
    have ln : ∀ y c, ev A (y, c) = 0 → (y, c) = pt α β c := fun y c h => by
      refine Prod.ext ?_ rfl
      simp only [ev] at h; simp only [pt, α, β]; field_simp; linarith
    have on : ∀ c, ev A (pt α β c) = 0 := fun c => by simp only [ev, pt, α, β]; field_simp; ring
    have g1 := E_B S i x c1; have g2 := E_B S i x c2; have g3 := E_B S i x c3
    rw [ln _ _ z1] at g1; rw [ln _ _ z2] at g2; rw [ln _ _ z3] at g3
    -- `E` is concave and vanishes at three points of the line
    have ge : 0 ≤ E K i x (pt α β u) := by
      have := E_conc S i x α β h1 h2
      rw [g1, g3] at this
      by_contra hh; push Not at hh
      have := mul_neg_of_pos_of_neg (show 0 < c3 - c1 by linarith) hh; linarith
    have le : E K i x (pt α β u) ≤ 0 := by
      by_contra hh; push Not at hh
      rcases lt_trichotomy u c2 with h | h | h
      · have := E_conc S i x α β h.le h23.le
        rw [g2, g3] at this
        have := mul_pos (sub_pos.mpr h23) hh; linarith
      · rw [h, g2] at hh; exact lt_irrefl _ hh
      · have := E_conc S i x α β h12.le h.le
        rw [g1, g2] at this
        have := mul_pos (sub_pos.mpr h12) hh; linarith
    have e : E K i x (pt α β u) = 0 := le_antisymm le ge
    have e' : E K i' x' (pt α β u) = 0 := by
      have := hA (pt α β u)
      rw [on, e, mul_zero, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left s0.ne'
    exact ((zero_iff S i x _).mp e).symm.trans ((zero_iff S i' x' _).mp e')

/-- a change of order of two curves inside `[lo, hi]` (no matter which comes first) gives a meeting point there -/
lemma meet (i i' : P) (x x' : X) {lo hi u u' : ℝ} (a1 : lo ≤ u) (a2 : u ≤ hi) (b1 : lo ≤ u') (b2 : u' ≤ hi) (h : B K i x u < B K i' x' u) (h' : B K i' x' u' < B K i x u') :
    ∃ c, lo ≤ c ∧ c ≤ hi ∧ B K i x c = B K i' x' c := by
  have cont : Continuous fun s => B K i x s - B K i' x' s := (B_cont K i x).sub (B_cont K i' x')
  have : (0 : ℝ) ∈ (fun s => B K i x s - B K i' x' s) '' Set.uIcc u u' :=
    intermediate_value_uIcc cont.continuousOn (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
  obtain ⟨c, hc, e⟩ := this
  rcases Set.mem_uIcc.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨c, by linarith, by linarith, by dsimp only at e; linarith⟩
  · exact ⟨c, by linarith, by linarith, by dsimp only at e; linarith⟩

/-- **two curves change their order in at most two of several separate intervals** -/
theorem two_pieces (S : Up K) (i i' : P) (x x' : X) {l1 h1 l2 h2 l3 h3 : ℝ} (o1 : h1 < l2) (o2 : h2 < l3)
    {u1 u1' u2 u2' u3 u3' : ℝ} (a1 : l1 ≤ u1 ∧ u1 ≤ h1) (a1' : l1 ≤ u1' ∧ u1' ≤ h1) (a2 : l2 ≤ u2 ∧ u2 ≤ h2) (a2' : l2 ≤ u2' ∧ u2' ≤ h2) (a3 : l3 ≤ u3 ∧ u3 ≤ h3) (a3' : l3 ≤ u3' ∧ u3' ≤ h3)
    (d1 : B K i x u1 < B K i' x' u1) (d1' : B K i' x' u1' < B K i x u1') (d2 : B K i x u2 < B K i' x' u2) (d2' : B K i' x' u2' < B K i x u2')
    (d3 : B K i x u3 < B K i' x' u3) (d3' : B K i' x' u3' < B K i x u3') : False := by
  obtain ⟨c1, b1, b1', e1⟩ := meet i i' x x' a1.1 a1.2 a1'.1 a1'.2 d1 d1'
  obtain ⟨c2, b2, b2', e2⟩ := meet i i' x x' a2.1 a2.2 a2'.1 a2'.2 d2 d2'
  obtain ⟨c3, b3, b3', e3⟩ := meet i i' x x' a3.1 a3.2 a3'.1 a3'.2 d3 d3'
  have := cross_twice S i i' x x' (by linarith) (by linarith) e1 e2 e3 (u := u2) (by linarith [a2.1]) (by linarith [a2.2])
  linarith

/-! ### a member at its point -/
variable {m : P × Q × X} {v : ℝ × ℝ}

lemma At.g (h : At K m v) : ev (K.q m.2.1) v = fm K.q v := fm_eq fun j => by
  by_cases hj : j = m.2.1
  · rw [hj]
  · exact (h.2.1 j hj).le

lemma At.own (h : At K m v) : E K m.1 m.2.2 v = 0 := by unfold E; rw [← h.g]; exact h.2.2.1

/-- **Fact 1, label**: a point with label `a` lies strictly below `B_ay` for every other hub `y` -/
lemma At.below (h : At K m v) {y : X} (hy : y ≠ m.2.2) : E K m.1 y v < 0 := by unfold E; rw [← h.g]; exact h.2.2.2 y hy

/-- **Fact 1, hub**: a point with hub `x` lies strictly above `B_a'x` for every other `a'` -/
lemma At.above (h : At K m v) {i : P} (hi : i ≠ m.1) : 0 < E K i m.2.2 v := by
  have a := h.1 i hi
  have b := h.2.2.1
  unfold E; rw [← h.g]; nlinarith

lemma At.le (h : At K m v) (y : X) : E K m.1 y v ≤ 0 := by
  by_cases hy : y = m.2.2
  · rw [hy, h.own]
  · exact (h.below hy).le
lemma At.ge (h : At K m v) (i : P) : 0 ≤ E K i m.2.2 v := by
  by_cases hi : i = m.1
  · rw [hi, h.own]
  · exact (h.above hi).le

/-- two members at the same height are equal -/
lemma At.same (S : Up K) {m' : P × Q × X} {v' : ℝ × ℝ} (h : At K m v) (h' : At K m' v') (e : v.2 = v'.2) : m = m' := by
  -- both points lie on the curve `Γ`, so they agree
  have key : ∀ {m m' : P × Q × X} {v v' : ℝ × ℝ}, At K m v → At K m' v' → v.2 = v'.2 → v'.1 ≤ v.1 := fun {m m' v v'} h h' e => by
    by_contra hh; push Not at hh
    have := E_strict S m'.1 m.2.2 (s := v.2) hh
    have a := h.ge m'.1
    have b := h'.le m.2.2
    have : E K m'.1 m.2.2 v < E K m'.1 m.2.2 v' := by have e2 : v' = (v'.1, v.2) := Prod.ext rfl e.symm; rw [e2]; exact this
    linarith
  have ev : v = v' := Prod.ext (le_antisymm (key h' h e.symm) (key h h' e)) e
  subst ev
  have e1 : m.2.1 = m'.2.1 := by
    by_contra hn; have := h.2.1 _ (Ne.symm hn); have := h'.2.1 _ hn; linarith
  have e2 : m.1 = m'.1 := by
    by_contra hn; have a := h.1 _ (Ne.symm hn); have b := h'.1 _ hn; rw [e1] at a; linarith
  have e3 : m.2.2 = m'.2.2 := by
    by_contra hn; have a := h.below (Ne.symm hn); have b := h'.own; rw [e2] at a; linarith
  exact Prod.ext e2 (Prod.ext e1 e3)
end Shapes.JThm
#print axioms Shapes.JThm.two_pieces
