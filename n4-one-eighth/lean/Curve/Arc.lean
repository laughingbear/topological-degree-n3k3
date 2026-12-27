import Curve.Walls

/-!
# The curve: `max over the hubs of F_x = 0`, as a graph over the second coordinate
-/
open Finset
namespace Shapes.Curve

variable {P Q X : Type}

section
variable [Fintype P] [Nonempty P]

/-- the smallest of the functions -/
noncomputable def fm (p : P → Aff) (v : ℝ × ℝ) : ℝ := univ.inf' univ_nonempty fun i => ev (p i) v

lemma fm_le (p : P → Aff) (v : ℝ × ℝ) (i : P) : fm p v ≤ ev (p i) v := inf'_le _ (mem_univ i)

lemma fm_ex (p : P → Aff) (v : ℝ × ℝ) : ∃ i, ev (p i) v = fm p v := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := P)) fun i => ev (p i) v
  exact ⟨i, h.symm⟩

lemma fm_eq {p : P → Aff} {v : ℝ × ℝ} {i : P} (h : ∀ k, ev (p i) v ≤ ev (p k) v) : ev (p i) v = fm p v := by
  obtain ⟨k, hk⟩ := fm_ex p v
  exact le_antisymm (hk ▸ h k) (fm_le p v i)

/-- the point of height `s` on the line `v1 = α v2 + β` -/
def pt (α β s : ℝ) : ℝ × ℝ := (α * s + β, s)

lemma ev_pt (p : Aff) (α β s : ℝ) : ev p (pt α β s) = (p.1 * α + p.2.1) * s + (p.1 * β + p.2.2) := by simp only [ev, pt]; ring

/-- `f` is concave along a line -/
lemma fm_conc (p : P → Aff) (α β : ℝ) {r s u : ℝ} (h1 : r ≤ s) (h2 : s ≤ u) :
    (u - s) * fm p (pt α β r) + (s - r) * fm p (pt α β u) ≤ (u - r) * fm p (pt α β s) := by
  obtain ⟨i, hi⟩ := fm_ex p (pt α β s)
  have a := mul_le_mul_of_nonneg_left (fm_le p (pt α β r) i) (sub_nonneg.mpr h2)
  have b := mul_le_mul_of_nonneg_left (fm_le p (pt α β u) i) (sub_nonneg.mpr h1)
  rw [← hi]
  rw [ev_pt] at *
  nlinarith
end

/-- signs (+) in the standard coordinates -/
structure Sg (K : Conf P Q X) : Prop where
  p1 : ∀ i, 0 < (K.p i).1
  p2 : ∀ i, 0 < (K.p i).2.1
  q1 : ∀ j, 0 < (K.q j).1
  q2 : ∀ j, (K.q j).2.1 < 0

section
variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q]

/-- the hub function `F_y = f + t_y g - h_y` -/
noncomputable def FF (K : Conf P Q X) (y : X) (v : ℝ × ℝ) : ℝ := fm K.p v + K.t y * fm K.q v - K.h y

variable [Fintype X] [Nonempty X] {K : Conf P Q X}

/-- on the curve -/
def On (K : Conf P Q X) (v : ℝ × ℝ) : Prop := (∀ y, FF K y v ≤ 0) ∧ ∃ y, FF K y v = 0

noncomputable def rr (K : Conf P Q X) (y : X) (w : P × Q) (s : ℝ) : ℝ :=
  -(((K.p w.1).2.1 + K.t y * (K.q w.2).2.1) * s + ((K.p w.1).2.2 + K.t y * (K.q w.2).2.2 - K.h y)) / ((K.p w.1).1 + K.t y * (K.q w.2).1)

/-- the curve as a graph `v1 = gam v2` -/
noncomputable def gam (K : Conf P Q X) (s : ℝ) : ℝ := univ.inf' univ_nonempty fun y => univ.sup' univ_nonempty fun w => rr K y w s

lemma rr_le (S : Sg K) (y : X) (w : P × Q) (v : ℝ × ℝ) : rr K y w v.2 ≤ v.1 ↔ 0 ≤ ev (K.p w.1) v + K.t y * ev (K.q w.2) v - K.h y := by
  have : 0 < (K.p w.1).1 + K.t y * (K.q w.2).1 := add_pos (S.p1 _) (mul_pos (K.tpos y) (S.q1 _))
  unfold rr ev
  rw [div_le_iff₀ this]
  constructor <;> intro h <;> nlinarith

lemma le_rr (S : Sg K) (y : X) (w : P × Q) (v : ℝ × ℝ) : v.1 ≤ rr K y w v.2 ↔ ev (K.p w.1) v + K.t y * ev (K.q w.2) v - K.h y ≤ 0 := by
  have : 0 < (K.p w.1).1 + K.t y * (K.q w.2).1 := add_pos (S.p1 _) (mul_pos (K.tpos y) (S.q1 _))
  unfold rr ev
  rw [le_div_iff₀ this]
  constructor <;> intro h <;> nlinarith

lemma FF_le (K : Conf P Q X) (y : X) (v : ℝ × ℝ) (w : P × Q) : FF K y v ≤ ev (K.p w.1) v + K.t y * ev (K.q w.2) v - K.h y := by
  have := mul_le_mul_of_nonneg_left (fm_le K.q v w.2) (K.tpos y).le
  have := fm_le K.p v w.1
  unfold FF; linarith

lemma FF_ex (K : Conf P Q X) (y : X) (v : ℝ × ℝ) : ∃ w : P × Q, FF K y v = ev (K.p w.1) v + K.t y * ev (K.q w.2) v - K.h y := by
  obtain ⟨i, hi⟩ := fm_ex K.p v
  obtain ⟨j, hj⟩ := fm_ex K.q v
  exact ⟨(i, j), by unfold FF; rw [hi, hj]⟩

lemma on_iff (S : Sg K) (v : ℝ × ℝ) : On K v ↔ v.1 = gam K v.2 := by
  constructor
  · rintro ⟨h1, y, h2⟩
    apply le_antisymm
    · refine le_inf' _ _ fun z _ => ?_
      obtain ⟨w, hw⟩ := FF_ex K z v
      exact ((le_rr S z w v).mpr (hw ▸ h1 z)).trans (le_sup' (fun w => rr K z w v.2) (mem_univ w))
    · refine (inf'_le (fun y => univ.sup' univ_nonempty fun w => rr K y w v.2) (mem_univ y)).trans (sup'_le _ _ fun w _ => ?_)
      exact (rr_le S y w v).mpr (h2 ▸ FF_le K y v w)
  · intro h
    have A : ∀ y, FF K y v ≤ 0 := fun y => by
      obtain ⟨w, _, hw⟩ := exists_mem_eq_sup' (univ_nonempty (α := P × Q)) fun w => rr K y w v.2
      have : v.1 ≤ rr K y w v.2 := by rw [← hw, h]; exact inf'_le (fun y => univ.sup' univ_nonempty fun w => rr K y w v.2) (mem_univ y)
      exact (FF_le K y v w).trans ((le_rr S y w v).mp this)
    refine ⟨A, ?_⟩
    obtain ⟨y, _, hy⟩ := exists_mem_eq_inf' (univ_nonempty (α := X)) fun y => univ.sup' univ_nonempty fun w => rr K y w v.2
    refine ⟨y, le_antisymm (A y) ?_⟩
    obtain ⟨w, hw⟩ := FF_ex K y v
    rw [hw, ← rr_le S]
    have : v.1 = univ.sup' univ_nonempty fun w => rr K y w v.2 := h.trans hy
    rw [this]
    exact le_sup' (fun w => rr K y w v.2) (mem_univ w)

lemma gam_cont (K : Conf P Q X) : Continuous (gam K) := by
  unfold gam
  refine Continuous.finset_inf'_apply _ fun y _ => Continuous.finset_sup'_apply _ fun w _ => ?_
  unfold rr
  fun_prop

/-- the point of the curve at height `s` -/
noncomputable def GG (K : Conf P Q X) (s : ℝ) : ℝ × ℝ := (gam K s, s)

lemma GG_cont (K : Conf P Q X) : Continuous (GG K) := (gam_cont K).prodMk continuous_id

lemma GG_on (S : Sg K) (s : ℝ) : On K (GG K s) := (on_iff S _).mpr rfl

/-- upwards along the curve `f` grows and `g` falls -/
lemma mono (S : Sg K) {s u : ℝ} (h : s < u) : fm K.p (GG K s) < fm K.p (GG K u) ∧ fm K.q (GG K u) < fm K.q (GG K s) := by
  obtain ⟨a1, y, a2⟩ := GG_on S s
  obtain ⟨b1, z, b2⟩ := GG_on S u
  have F1 : fm K.p (GG K s) < fm K.p (GG K u) := by
    by_contra hc
    push Not at hc
    have h1 : gam K u < gam K s := by
      by_contra hh; push Not at hh
      obtain ⟨i, hi⟩ := fm_ex K.p (GG K u)
      have := fm_le K.p (GG K s) i
      have e1 := mul_le_mul_of_nonneg_left hh (S.p1 i).le
      have e2 := mul_lt_mul_of_pos_left h (S.p2 i)
      simp only [ev, GG] at *
      linarith
    obtain ⟨j, hj⟩ := fm_ex K.q (GG K s)
    have h2 := fm_le K.q (GG K u) j
    have e1 := mul_lt_mul_of_pos_left h1 (S.q1 j)
    have e2 := mul_lt_mul_of_neg_left h (S.q2 j)
    have h3 : fm K.q (GG K u) < fm K.q (GG K s) := by simp only [ev, GG] at *; linarith
    have := mul_lt_mul_of_pos_left h3 (K.tpos z)
    have := a1 z
    unfold FF at *; linarith
  refine ⟨F1, ?_⟩
  by_contra hc; push Not at hc
  have := mul_le_mul_of_nonneg_left hc (K.tpos y).le
  have := b1 y
  unfold FF at *; linarith

/-- at height `s` the curve belongs to the hub `x` alone -/
def Str (K : Conf P Q X) (x : X) (s : ℝ) : Prop := FF K x (GG K s) = 0 ∧ ∀ y, y ≠ x → FF K y (GG K s) < 0

omit [Fintype X] [Nonempty X] in
lemma Str.uniq [Fintype X] [Nonempty X] {x y : X} {s : ℝ} (h : Str K x s) (h' : Str K y s) : x = y := by
  by_contra hn
  have := h'.2 x hn
  have := h.1
  linarith

/-- every hub has one arc -/
lemma Str.between (S : Sg K) {x : X} {r s u : ℝ} (h : Str K x r) (h' : Str K x u) (h1 : r ≤ s) (h2 : s ≤ u) : Str K x s := by
  rcases h1.eq_or_lt with rfl | h1
  · exact h
  rcases h2.eq_or_lt with rfl | h2
  · exact h'
  obtain ⟨m1, _⟩ := mono S h1
  obtain ⟨m2, _⟩ := mono S h2
  obtain ⟨c1, z, c2⟩ := GG_on S s
  have A : ∀ y, y ≠ x → FF K y (GG K s) < 0 := fun y hy => by
    have k1 := h.1
    have k2 := h'.1
    have k3 := c1 x
    have k4 := h.2 y hy
    have k5 := h'.2 y hy
    unfold FF at *
    set f1 := fm K.p (GG K r); set f2 := fm K.p (GG K s); set f3 := fm K.p (GG K u)
    set g1 := fm K.q (GG K r); set g2 := fm K.q (GG K s); set g3 := fm K.q (GG K u)
    have tx := K.tpos x
    have ty := K.tpos y
    -- the point of the line of `x` above `f2`
    have e : K.t x * ((f3 - f1) * g2) ≤ K.t x * ((f3 - f2) * g1 + (f2 - f1) * g3) := by
      have : (f3 - f1) * (f2 + K.t x * g2 - K.h x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) k3
      have e1 : (f3 - f2) * (f1 + K.t x * g1 - K.h x) = 0 := by rw [k1, mul_zero]
      have e2 : (f2 - f1) * (f3 + K.t x * g3 - K.h x) = 0 := by rw [k2, mul_zero]
      nlinarith
    have e := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left e tx) ty.le
    have e1 := mul_neg_of_pos_of_neg (sub_pos.mpr m2) k4
    have e2 := mul_neg_of_pos_of_neg (sub_pos.mpr m1) k5
    have : (f3 - f1) * (f2 + K.t y * g2 - K.h y) < 0 := by nlinarith
    exact neg_of_mul_neg_right this (by linarith)
  refine ⟨?_, A⟩
  by_cases hz : z = x
  · rw [← hz]; exact c2
  · have := A z hz; linarith

/-- the point `v` of a member lies on the curve, at a height that belongs to its hub -/
lemma mem_str (S : Sg K) {i : P} {j : Q} {x : X} {v : ℝ × ℝ} (hp : ∀ k, ev (K.p i) v ≤ ev (K.p k) v) (hq : ∀ k, ev (K.q j) v ≤ ev (K.q k) v)
    (h0 : ev (K.p i) v + K.t x * ev (K.q j) v - K.h x = 0) (h1 : ∀ y, y ≠ x → ev (K.p i) v + K.t y * ev (K.q j) v - K.h y < 0) :
    v = GG K v.2 ∧ Str K x v.2 := by
  have e : ∀ y, FF K y v = ev (K.p i) v + K.t y * ev (K.q j) v - K.h y := fun y => by unfold FF; rw [← fm_eq hp, ← fm_eq hq]
  have o : On K v := ⟨fun y => by
    rw [e]; by_cases h : y = x
    · rw [h, h0]
    · exact (h1 y h).le, x, by rw [e, h0]⟩
  have g : v = GG K v.2 := Prod.ext ((on_iff S v).mp o) rfl
  exact ⟨g, by rw [← g, e, h0], fun y hy => by rw [← g, e]; exact h1 y hy⟩
end
end Shapes.Curve
