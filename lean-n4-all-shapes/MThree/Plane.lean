import Curve.Final

/-!
# P833, Corollary 7: M3 in a plane chart with one direction that is uphill for all triples

Setting (H) of P833 with `t_x = 1`: `f` = the smallest of the `p`, `g` = the smallest of the `q`, hubs `w_x`, all affine functions of the plane,
`F_x = f + g - w_x`.
-/
open Finset
namespace Shapes.MThree
open Shapes.Curve

variable {P Q X : Type}

/-- pieces of `f`, pieces of `g`, hubs: affine functions of the plane -/
abbrev Plane (P Q X : Type) := (P → Aff) × (Q → Aff) × (X → Aff)

/-- **member**: a point `v` where `p_i` alone is smallest, `q_j` alone is smallest, `F_x(v) = 0` and `F_y(v) < 0` for every other hub -/
def PMember (K : Plane P Q X) (m : P × Q × X) : Prop := ∃ v : ℝ × ℝ,
  (∀ i, i ≠ m.1 → ev (K.1 m.1) v < ev (K.1 i) v) ∧ (∀ j, j ≠ m.2.1 → ev (K.2.1 m.2.1) v < ev (K.2.1 j) v) ∧
  ev (K.1 m.1) v + ev (K.2.1 m.2.1) v - ev (K.2.2 m.2.2) v = 0 ∧
  ∀ y, y ≠ m.2.2 → ev (K.1 m.1) v + ev (K.2.1 m.2.1) v - ev (K.2.2 y) v < 0

/-- no two of the triples share two corners -/
def Disj (M : Finset (P × Q × X)) : Prop := ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
  ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)

/-- **(DIR)**: one direction `e` that is uphill for all `p + q - w` -/
def DIR (K : Plane P Q X) : Prop := ∃ e : ℝ × ℝ, ∀ i j x,
  0 < ((K.1 i).1 + (K.2.1 j).1 - (K.2.2 x).1) * e.1 + ((K.1 i).2.1 + (K.2.1 j).2.1 - (K.2.2 x).2.1) * e.2

/-- **Corollary 7 of P833.** -/
def Corollary7 : Prop := ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Plane P Q X) (M : Finset (P × Q × X)), DIR K →
  (∀ m ∈ M, PMember K m) → Disj M → (M.card : ℝ) ≤ 4 * Fintype.card X + 39 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X)

/-! ### the curve -/

/-- (DIR) in coordinates in which the direction is the first axis -/
def Up (K : Plane P Q X) : Prop := ∀ i j x, 0 < (K.1 i).1 + (K.2.1 j).1 - (K.2.2 x).1

section
variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q]

/-- the hub function -/
noncomputable def F (K : Plane P Q X) (y : X) (v : ℝ × ℝ) : ℝ := fm K.1 v + fm K.2.1 v - ev (K.2.2 y) v

lemma F_le (K : Plane P Q X) (y : X) (v : ℝ × ℝ) (i : P) (j : Q) : F K y v ≤ ev (K.1 i) v + ev (K.2.1 j) v - ev (K.2.2 y) v := by
  have := fm_le K.1 v i
  have := fm_le K.2.1 v j
  unfold F; linarith

lemma F_ex (K : Plane P Q X) (y : X) (v : ℝ × ℝ) : ∃ i j, F K y v = ev (K.1 i) v + ev (K.2.1 j) v - ev (K.2.2 y) v := by
  obtain ⟨i, hi⟩ := fm_ex K.1 v
  obtain ⟨j, hj⟩ := fm_ex K.2.1 v
  exact ⟨i, j, by unfold F; rw [hi, hj]⟩

lemma F_strict {K : Plane P Q X} (S : Up K) (x : X) {a b s : ℝ} (h : a < b) : F K x (a, s) < F K x (b, s) := by
  obtain ⟨i, j, hw⟩ := F_ex K x (b, s)
  have h1 := F_le K x (a, s) i j
  have h2 := mul_lt_mul_of_pos_left h (S i j x)
  rw [hw]; simp only [ev] at *; linarith

lemma F_conc (K : Plane P Q X) (x : X) (α β : ℝ) {r s u : ℝ} (h1 : r ≤ s) (h2 : s ≤ u) :
    (u - s) * F K x (pt α β r) + (s - r) * F K x (pt α β u) ≤ (u - r) * F K x (pt α β s) := by
  have a := fm_conc K.1 α β h1 h2
  have b := fm_conc K.2.1 α β h1 h2
  unfold F
  simp only [ev_pt]
  nlinarith

variable [Fintype X] [Nonempty X]

noncomputable def rr (K : Plane P Q X) (y : X) (w : P × Q) (s : ℝ) : ℝ :=
  -(((K.1 w.1).2.1 + (K.2.1 w.2).2.1 - (K.2.2 y).2.1) * s + ((K.1 w.1).2.2 + (K.2.1 w.2).2.2 - (K.2.2 y).2.2)) / ((K.1 w.1).1 + (K.2.1 w.2).1 - (K.2.2 y).1)

/-- the curve as a graph over the height -/
noncomputable def gam (K : Plane P Q X) (s : ℝ) : ℝ := univ.inf' univ_nonempty fun y => univ.sup' univ_nonempty fun w => rr K y w s

variable {K : Plane P Q X}

/-- on the curve -/
def On (K : Plane P Q X) (v : ℝ × ℝ) : Prop := (∀ y, F K y v ≤ 0) ∧ ∃ y, F K y v = 0

omit [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] in
lemma rr_le (S : Up K) (y : X) (w : P × Q) (v : ℝ × ℝ) : rr K y w v.2 ≤ v.1 ↔ 0 ≤ ev (K.1 w.1) v + ev (K.2.1 w.2) v - ev (K.2.2 y) v := by
  unfold rr ev
  rw [div_le_iff₀ (S _ _ _)]
  constructor <;> intro h <;> nlinarith

omit [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] in
lemma le_rr (S : Up K) (y : X) (w : P × Q) (v : ℝ × ℝ) : v.1 ≤ rr K y w v.2 ↔ ev (K.1 w.1) v + ev (K.2.1 w.2) v - ev (K.2.2 y) v ≤ 0 := by
  unfold rr ev
  rw [le_div_iff₀ (S _ _ _)]
  constructor <;> intro h <;> nlinarith

lemma on_iff (S : Up K) (v : ℝ × ℝ) : On K v ↔ v.1 = gam K v.2 := by
  constructor
  · rintro ⟨h1, y, h2⟩
    apply le_antisymm
    · refine le_inf' _ _ fun z _ => ?_
      obtain ⟨i, j, hw⟩ := F_ex K z v
      exact ((le_rr S z (i, j) v).mpr (hw ▸ h1 z)).trans (le_sup' (fun w => rr K z w v.2) (mem_univ (i, j)))
    · refine (inf'_le (fun y => univ.sup' univ_nonempty fun w => rr K y w v.2) (mem_univ y)).trans (sup'_le _ _ fun w _ => ?_)
      exact (rr_le S y w v).mpr (h2 ▸ F_le K y v w.1 w.2)
  · intro h
    have A : ∀ y, F K y v ≤ 0 := fun y => by
      obtain ⟨w, _, hw⟩ := exists_mem_eq_sup' (univ_nonempty (α := P × Q)) fun w => rr K y w v.2
      have : v.1 ≤ rr K y w v.2 := by rw [← hw, h]; exact inf'_le (fun y => univ.sup' univ_nonempty fun w => rr K y w v.2) (mem_univ y)
      exact (F_le K y v w.1 w.2).trans ((le_rr S y w v).mp this)
    refine ⟨A, ?_⟩
    obtain ⟨y, _, hy⟩ := exists_mem_eq_inf' (univ_nonempty (α := X)) fun y => univ.sup' univ_nonempty fun w => rr K y w v.2
    refine ⟨y, le_antisymm (A y) ?_⟩
    obtain ⟨i, j, hw⟩ := F_ex K y v
    rw [hw, ← rr_le S y (i, j)]
    have : v.1 = univ.sup' univ_nonempty fun w => rr K y w v.2 := h.trans hy
    rw [this]
    exact le_sup' (fun w => rr K y w v.2) (mem_univ (i, j))

/-- the point of the curve at height `s` -/
noncomputable def GG (K : Plane P Q X) (s : ℝ) : ℝ × ℝ := (gam K s, s)

lemma GG_cont (K : Plane P Q X) : Continuous (GG K) := by
  refine Continuous.prodMk ?_ continuous_id
  unfold gam
  refine Continuous.finset_inf'_apply _ fun y _ => Continuous.finset_sup'_apply _ fun w _ => ?_
  unfold rr
  fun_prop

lemma GG_on (S : Up K) (s : ℝ) : On K (GG K s) := (on_iff S _).mpr rfl

lemma fm_cont {R : Type} [Fintype R] [Nonempty R] (p : R → Aff) : Continuous (fm p) := by
  unfold fm; exact Continuous.finset_inf'_apply _ fun i _ => ev_cont _

lemma F_cont (K : Plane P Q X) (x : X) : Continuous fun s => F K x (GG K s) := by
  unfold F
  exact (((fm_cont _).comp (GG_cont K)).add ((fm_cont _).comp (GG_cont K))).sub ((ev_cont _).comp (GG_cont K))

/-- at height `s` the curve belongs to the hub `x` alone -/
def Str (K : Plane P Q X) (x : X) (s : ℝ) : Prop := F K x (GG K s) = 0 ∧ ∀ y, y ≠ x → F K y (GG K s) < 0

omit [Fintype X] [Nonempty X] in
lemma Str.uniq [Fintype X] [Nonempty X] {x y : X} {s : ℝ} (h : Str K x s) (h' : F K y (GG K s) = 0) : y = x := by
  by_contra hn
  have := h.2 y hn
  linarith

/-- the point of a member lies on the curve, at a height that belongs to its hub -/
lemma mem_str (S : Up K) {i : P} {j : Q} {x : X} {v : ℝ × ℝ} (hp : ∀ k, ev (K.1 i) v ≤ ev (K.1 k) v) (hq : ∀ k, ev (K.2.1 j) v ≤ ev (K.2.1 k) v)
    (h0 : ev (K.1 i) v + ev (K.2.1 j) v - ev (K.2.2 x) v = 0) (h1 : ∀ y, y ≠ x → ev (K.1 i) v + ev (K.2.1 j) v - ev (K.2.2 y) v < 0) :
    v = GG K v.2 ∧ Str K x v.2 := by
  have e : ∀ y, F K y v = ev (K.1 i) v + ev (K.2.1 j) v - ev (K.2.2 y) v := fun y => by unfold F; rw [← fm_eq hp, ← fm_eq hq]
  have o : On K v := ⟨fun y => by
    rw [e]; by_cases h : y = x
    · rw [h, h0]
    · exact (h1 y h).le, x, by rw [e, h0]⟩
  have g : v = GG K v.2 := Prod.ext ((on_iff S v).mp o) rfl
  exact ⟨g, by rw [← g, e, h0], fun y hy => by rw [← g, e]; exact h1 y hy⟩

/-- if `F_x` vanishes at both ends of a chord and `F_x < 0` at the curve in between, the curve runs strictly west of the chord -/
lemma west (S : Up K) {x : X} {r s u : ℝ} (h1 : r < s) (h2 : s < u) (Fr : F K x (GG K r) = 0) (Fu : F K x (GG K u) = 0) (Fs : F K x (GG K s) < 0) :
    (u - r) * gam K s < (u - s) * gam K r + (s - r) * gam K u := by
  have p0 : 0 < u - r := by linarith
  let α := (gam K u - gam K r) / (u - r)
  let β := gam K r - α * r
  have ha : α * (u - r) = gam K u - gam K r := div_mul_cancel₀ _ p0.ne'
  have er : pt α β r = GG K r := Prod.ext (by simp only [pt, GG, β]; ring) rfl
  have eu : pt α β u = GG K u := Prod.ext (by simp only [pt, GG, β]; linarith) rfl
  have c := F_conc K x α β h1.le h2.le
  rw [er, eu, Fr, Fu] at c
  have c0 : 0 ≤ F K x (pt α β s) := by
    by_contra hh; push Not at hh
    have := mul_neg_of_pos_of_neg p0 hh; linarith
  have : gam K s < α * s + β := by
    by_contra hh; push Not at hh
    rcases hh.eq_or_lt with e | l
    · have : pt α β s = GG K s := Prod.ext e rfl
      rw [this] at c0; linarith
    · have := F_strict S x (s := s) l
      unfold GG at Fs; unfold pt at c0; linarith
  have := mul_lt_mul_of_pos_left this p0
  have e : (u - r) * (α * s + β) = (u - s) * gam K r + (s - r) * gam K u := by simp only [β]; linear_combination (s - r) * ha
  linarith

/-- **no hubs `a b a b` along the curve** (two hubs are equal on one line only) -/
lemma no_abab (S : Up K) {a b : X} (hab : a ≠ b) {s1 s2 s3 s4 : ℝ} (o1 : s1 < s2) (o2 : s2 < s3) (o3 : s3 < s4)
    (h1 : Str K a s1) (h2 : Str K b s2) (h3 : Str K a s3) (h4 : Str K b s4) : False := by
  have w1 := west S o1 o2 h1.1 h3.1 (h2.2 a hab)
  have w2 := west S o2 o3 h2.1 h4.1 (h3.2 b hab.symm)
  have d1 := h1.2 b hab.symm
  have d2 := h2.2 a hab
  have d3 := h3.2 b hab.symm
  have d4 := h4.2 a hab
  have e1 := h1.1; have e2 := h2.1; have e3 := h3.1; have e4 := h4.1
  unfold F at *
  -- `D = w_a - w_b` is negative at 1 and 3, positive at 2 and 4
  have D1 : ev (K.2.2 a) (GG K s1) < ev (K.2.2 b) (GG K s1) := by linarith
  have D2 : ev (K.2.2 b) (GG K s2) < ev (K.2.2 a) (GG K s2) := by linarith
  have D3 : ev (K.2.2 a) (GG K s3) < ev (K.2.2 b) (GG K s3) := by linarith
  have D4 : ev (K.2.2 b) (GG K s4) < ev (K.2.2 a) (GG K s4) := by linarith
  simp only [ev, GG] at D1 D2 D3 D4
  set A := (K.2.2 a).1 - (K.2.2 b).1 with hA
  have p1 := sub_pos.mpr o1; have p2 := sub_pos.mpr o2; have p3 := sub_pos.mpr o3
  have p4 : 0 < s3 - s1 := by linarith
  have p5 : 0 < s4 - s2 := by linarith
  have q1 := mul_lt_mul_of_pos_left D1 p2
  have q3 := mul_lt_mul_of_pos_left D3 p1
  have q2 := mul_lt_mul_of_pos_left D2 p4
  have neg : A < 0 := by
    have : A * ((s3 - s2) * gam K s1 + (s2 - s1) * gam K s3 - (s3 - s1) * gam K s2) < 0 := by rw [hA]; nlinarith
    exact neg_of_mul_neg_left this (by linarith)
  have r2 := mul_lt_mul_of_pos_left D2 p3
  have r4 := mul_lt_mul_of_pos_left D4 p2
  have r3 := mul_lt_mul_of_pos_left D3 p5
  have pos : 0 < A := by
    have : 0 < A * ((s4 - s3) * gam K s2 + (s3 - s2) * gam K s4 - (s4 - s2) * gam K s3) := by rw [hA]; nlinarith
    exact pos_of_mul_pos_left this (by linarith)
  linarith
end
end Shapes.MThree
