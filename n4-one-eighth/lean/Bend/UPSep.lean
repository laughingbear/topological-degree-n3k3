import Bend.CPThm1
import Bend.CPCut
import Mathlib.Topology.Order.Lattice

/-!
# P1104 / P1128, part (1): three groups in the plane, each separated from the two others by a line, all triangles turning the same way
-/
open Finset Filter Topology
namespace Shapes.CP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **(SEP) in the plane**: for each group an affine function that is positive on it and negative on the two others; all triangles `a x b` turn the same way -/
structure SepP (z : ι → Pl) (A X B : Finset ι) (fA fX fB : Aff) : Prop where
  pos : ∀ a ∈ A, ∀ x ∈ X, ∀ b ∈ B, 0 < orient (z a) (z x) (z b)
  aa : ∀ a ∈ A, 0 < ev fA (z a)
  ax : ∀ x ∈ X, ev fA (z x) < 0
  ab : ∀ b ∈ B, ev fA (z b) < 0
  xa : ∀ a ∈ A, ev fX (z a) < 0
  xx : ∀ x ∈ X, 0 < ev fX (z x)
  xb : ∀ b ∈ B, ev fX (z b) < 0
  ba : ∀ a ∈ A, ev fB (z a) < 0
  bx : ∀ x ∈ X, ev fB (z x) < 0
  bb : ∀ b ∈ B, 0 < ev fB (z b)

lemma orient_rot (p q r : Pl) : orient r p q = orient p q r := by unfold orient; ring

/-- a zero of `l` between two points -/
lemma zeroPt (l : Aff) (p q : Pl) (h1 : ev l p ≤ 0) (h2 : 0 ≤ ev l q) :
    ∃ u : Pl, ev l u = 0 ∧ ∀ f : Aff, (0 < ev f p → 0 < ev f q → 0 < ev f u) ∧ (ev f p < 0 → ev f q < 0 → ev f u < 0) := by
  rcases eq_or_lt_of_le h1 with e | h
  · exact ⟨p, e, fun f => ⟨fun h _ => h, fun h _ => h⟩⟩
  have D : 0 < ev l q - ev l p := by linarith
  have E : ∀ f : Aff, ev f ((ev l q * p.1 - ev l p * q.1) / (ev l q - ev l p), (ev l q * p.2 - ev l p * q.2) / (ev l q - ev l p)) =
      (ev l q * ev f p + (- ev l p) * ev f q) / (ev l q - ev l p) := fun f => by
    rw [eq_div_iff D.ne']
    generalize ev l q = w at *
    generalize ev l p = w' at *
    unfold ev; field_simp; ring
  refine ⟨_, by rw [E]; ring, fun f => ⟨fun f1 f2 => ?_, fun f1 f2 => ?_⟩⟩
  · rw [E]
    have := mul_nonneg h2 f1.le
    have := mul_pos (neg_pos.mpr h) f2
    exact div_pos (by linarith) D
  · rw [E]
    have := mul_nonneg h2 (neg_pos.mpr f1).le
    have := mul_pos (neg_pos.mpr h) (neg_pos.mpr f2)
    exact div_neg_of_neg_of_pos (by linarith) D

/-- on a line every affine function is an affine function of one number -/
lemma onLine (l f : Aff) (h : l.1 ^ 2 + l.2.1 ^ 2 ≠ 0) : ∃ α β : ℝ, ∀ p : Pl, ev l p = 0 → ev f p = α * (l.1 * p.2 - l.2.1 * p.1) + β := by
  refine ⟨(l.1 * f.2.1 - l.2.1 * f.1) / (l.1 ^ 2 + l.2.1 ^ 2), f.2.2 - l.2.2 * (l.1 * f.1 + l.2.1 * f.2.1) / (l.1 ^ 2 + l.2.1 ^ 2), fun p hp => ?_⟩
  unfold ev at *
  field_simp
  linear_combination (l.1 * f.1 + l.2.1 * f.2.1) * hp

lemma mid3 {α β x y w : ℝ} (h1 : x ≤ y) (h2 : y ≤ w) (hx : α * x + β < 0) (hw : α * w + β < 0) : α * y + β < 0 := by
  rcases le_total 0 α with h | h
  · have := mul_le_mul_of_nonneg_left h2 h; linarith
  · have := mul_le_mul_of_nonpos_left h1 h; linarith

section
variable {z : ι → Pl} {A X B : Finset ι} {fA fX fB : Aff} (T : SepP z A X B fA fX fB)
include T

lemma SepP.rot : SepP z B A X fB fA fX :=
  ⟨fun b hb a ha x hx => by rw [orient_rot]; exact T.pos a ha x hx b hb, T.bb, T.ba, T.bx, T.ab, T.aa, T.ax, T.xb, T.xa, T.xx⟩

lemma SepP.mono {A' X' B' : Finset ι} (hA : A' ⊆ A) (hX : X' ⊆ X) (hB : B' ⊆ B) : SepP z A' X' B' fA fX fB :=
  ⟨fun a ha x hx b hb => T.pos a (hA ha) x (hX hx) b (hB hb), fun a h => T.aa a (hA h), fun a h => T.ax a (hX h), fun a h => T.ab a (hB h),
    fun a h => T.xa a (hA h), fun a h => T.xx a (hX h), fun a h => T.xb a (hB h), fun a h => T.ba a (hA h), fun a h => T.bx a (hX h), fun a h => T.bb a (hB h)⟩

lemma SepP.nax {a x : ι} (ha : a ∈ A) (hx : x ∈ X) : a ≠ x := fun e => by
  have := T.aa a ha; have := T.ax x hx; rw [e] at *; linarith
lemma SepP.nxb {x b : ι} (hx : x ∈ X) (hb : b ∈ B) : x ≠ b := fun e => by
  have := T.xx x hx; have := T.xb b hb; rw [e] at *; linarith
lemma SepP.nba {b a : ι} (hb : b ∈ B) (ha : a ∈ A) : b ≠ a := fun e => by
  have := T.bb b hb; have := T.ba a ha; rw [e] at *; linarith

/-- **no line meets the hulls of all three groups** -/
lemma SepP.star {l : Aff} {a a' x x' b b' : ι} (ha : a ∈ A) (ha' : a' ∈ A) (hx : x ∈ X) (hx' : x' ∈ X) (hb : b ∈ B) (hb' : b' ∈ B)
    (h1 : ev l (z a) ≤ 0) (h2 : 0 ≤ ev l (z a')) (h3 : ev l (z x) ≤ 0) (h4 : 0 ≤ ev l (z x')) (h5 : ev l (z b) ≤ 0) (h6 : 0 ≤ ev l (z b')) (p : Pl) : ev l p = 0 := by
  by_cases h : l.1 ^ 2 + l.2.1 ^ 2 = 0
  · have e1 : l.1 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2.1]
    have e2 : l.2.1 = 0 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2.1]
    unfold ev at *
    rw [e1, e2] at h1 h2 ⊢
    linarith
  exfalso
  obtain ⟨u, u0, U⟩ := zeroPt l _ _ h1 h2
  obtain ⟨v, v0, V⟩ := zeroPt l _ _ h3 h4
  obtain ⟨w, w0, W⟩ := zeroPt l _ _ h5 h6
  obtain ⟨α1, β1, E1⟩ := onLine l fA h
  obtain ⟨α2, β2, E2⟩ := onLine l fX h
  obtain ⟨α3, β3, E3⟩ := onLine l fB h
  have a1 := (U fA).1 (T.aa _ ha) (T.aa _ ha')
  have a2 := (V fA).2 (T.ax _ hx) (T.ax _ hx')
  have a3 := (W fA).2 (T.ab _ hb) (T.ab _ hb')
  have b1 := (U fX).2 (T.xa _ ha) (T.xa _ ha')
  have b2 := (V fX).1 (T.xx _ hx) (T.xx _ hx')
  have b3 := (W fX).2 (T.xb _ hb) (T.xb _ hb')
  have c1 := (U fB).2 (T.ba _ ha) (T.ba _ ha')
  have c2 := (V fB).2 (T.bx _ hx) (T.bx _ hx')
  have c3 := (W fB).1 (T.bb _ hb) (T.bb _ hb')
  rw [E1 _ u0] at a1; rw [E1 _ v0] at a2; rw [E1 _ w0] at a3
  rw [E2 _ u0] at b1; rw [E2 _ v0] at b2; rw [E2 _ w0] at b3
  rw [E3 _ u0] at c1; rw [E3 _ v0] at c2; rw [E3 _ w0] at c3
  generalize l.1 * u.2 - l.2.1 * u.1 = r1 at *
  generalize l.1 * v.2 - l.2.1 * v.1 = r2 at *
  generalize l.1 * w.2 - l.2.1 * w.1 = r3 at *
  rcases le_total r1 r2 with q1 | q1 <;> rcases le_total r2 r3 with q2 | q2 <;> rcases le_total r1 r3 with q3 | q3
  · linarith [mid3 q1 q2 b1 b3]
  · linarith [mid3 q1 q2 b1 b3]
  · linarith [mid3 q3 q2 c1 c2]
  · linarith [mid3 q3 q1 a3 a2]
  · linarith [mid3 q1 q3 a2 a3]
  · linarith [mid3 q2 q3 c2 c1]
  · linarith [mid3 q2 q1 b3 b1]
  · linarith [mid3 q2 q1 b3 b1]
end

/-- no corner lies on the lifted plane of three corners that are not on a line -/
def GenN (z : ι → Pl) (H : ι → ℝ) : Prop := ∀ p q r u : ι, orient (z p) (z q) (z r) ≠ 0 → u ≠ p → u ≠ q → u ≠ r → ∀ g : Aff,
  ¬ (ev g (z p) = H p ∧ ev g (z q) = H q ∧ ev g (z r) = H r ∧ ev g (z u) = H u)

section
variable {z : ι → Pl} {A X B : Finset ι} {fA fX fB : Aff} (T : SepP z A X B fA fX fB) {H : ι → ℝ} (gen : GenN z H)
include T gen
lemma SepP.eqAB {a x b a' b' : ι} (ha : a ∈ A) (hx : x ∈ X) (hb : b ∈ B) (ha' : a' ∈ A) (hb' : b' ∈ B) {g : Aff}
    (e1 : ev g (z a) = H a) (e2 : ev g (z x) = H x) (e3 : ev g (z b) = H b) (f1 : ev g (z a') = H a') (f3 : ev g (z b') = H b') : a' = a ∧ b' = b := by
  have o := (T.pos a ha x hx b hb).ne'
  constructor
  · by_contra h
    exact gen a x b a' o h (T.nax ha' hx) (T.nba hb ha').symm g ⟨e1, e2, e3, f1⟩
  · by_contra h
    exact gen a x b b' o (T.nba hb' ha) (T.nxb hx hb').symm h g ⟨e1, e2, e3, f3⟩

lemma SepP.same {a x b a' x' b' : ι} (ha : a ∈ A) (hx : x ∈ X) (hb : b ∈ B) (ha' : a' ∈ A) (hx' : x' ∈ X) (hb' : b' ∈ B) {g g' : Aff}
    (e1 : ev g (z a) = H a) (e2 : ev g (z x) = H x) (e3 : ev g (z b) = H b) (l1 : ev g (z a') ≤ H a') (l2 : ev g (z x') ≤ H x') (l3 : ev g (z b') ≤ H b')
    (f1 : ev g' (z a') = H a') (f2 : ev g' (z x') = H x') (f3 : ev g' (z b') = H b') (m1 : ev g' (z a) ≤ H a) (m2 : ev g' (z x) ≤ H x) (m3 : ev g' (z b) ≤ H b) :
    a' = a ∧ b' = b := by
  have k := T.star (l := g' - g) ha ha' hx hx' hb hb' (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith)
    (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith)
  have k1 := k (z a'); have k2 := k (z b')
  rw [ev_sub] at k1 k2
  exact T.eqAB gen ha hx hb ha' hb' e1 e2 e3 (by linarith) (by linarith)
end

section
variable {z : ι → Pl} {A X B : Finset ι} {fA fX fB : Aff} (T : SepP z A X B fA fX fB) {H H' : ι → ℝ} (gen : GenN z H) (gen' : GenN z H')
include T gen gen'
/-- **two pairs cannot be exchanged between two times**: `(a, b)` central at the first time and still an edge at the second, `(a', b')` the other way round -/
lemma SepP.exch {a x b a' x' b' : ι} (ha : a ∈ A) (hx : x ∈ X) (hb : b ∈ B) (ha' : a' ∈ A) (hx' : x' ∈ X) (hb' : b' ∈ B) {g g' G G' : Aff}
    (e1 : ev g (z a) = H a) (e2 : ev g (z x) = H x) (e3 : ev g (z b) = H b) (l1 : ev g (z a') ≤ H a') (l3 : ev g (z b') ≤ H b')
    (f1 : ev g' (z a') = H a') (f3 : ev g' (z b') = H b') (m1 : ev g' (z a) ≤ H a) (m2 : ev g' (z x) ≤ H x) (m3 : ev g' (z b) ≤ H b)
    (E1 : ev G (z a') = H' a') (E2 : ev G (z x') = H' x') (E3 : ev G (z b') = H' b') (L1 : ev G (z a) ≤ H' a) (L3 : ev G (z b) ≤ H' b)
    (F1 : ev G' (z a) = H' a) (F3 : ev G' (z b) = H' b) (M1 : ev G' (z a') ≤ H' a') (M2 : ev G' (z x') ≤ H' x') (M3 : ev G' (z b') ≤ H' b') :
    a' = a ∧ b' = b := by
  by_cases h : 0 ≤ ev (G' - G) (z x)
  · have k := T.star (l := G' - G) ha' ha hx' hx hb' hb (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) h
      (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith)
    have k1 := k (z a); have k2 := k (z b)
    rw [ev_sub] at k1 k2
    have := T.eqAB gen' ha' hx' hb' ha hb E1 E2 E3 (by linarith) (by linarith)
    exact ⟨this.1.symm, this.2.symm⟩
  push Not at h
  have h1 : ev (g' - g) (z x) ≤ 0 := by rw [ev_sub]; linarith
  have i1 : ev (g' - g) (z a) ≤ 0 := by rw [ev_sub]; linarith
  have i2 : ev (g' - g) (z b) ≤ 0 := by rw [ev_sub]; linarith
  have i3 : 0 ≤ ev (g' - g) (z a') := by rw [ev_sub]; linarith
  have i4 : 0 ≤ ev (g' - g) (z b') := by rw [ev_sub]; linarith
  have j1 : 0 ≤ ev (G' - G) (z a) := by rw [ev_sub]; linarith
  have j2 : 0 ≤ ev (G' - G) (z b) := by rw [ev_sub]; linarith
  have j3 : ev (G' - G) (z a') ≤ 0 := by rw [ev_sub]; linarith
  have j4 : ev (G' - G) (z b') ≤ 0 := by rw [ev_sub]; linarith
  set u := ev (g' - g) (z x) with hu
  set w := ev (G' - G) (z x) with hw
  have E : ∀ p, ev (u • (G' - G) + (-w) • (g' - g)) p = u * ev (G' - G) p + (-w) * ev (g' - g) p := fun p => by rw [ev_add, ev_smul, ev_smul]
  have w0 : 0 < -w := by linarith
  have k := T.star (l := u • (G' - G) + (-w) • (g' - g)) ha ha' hx hx hb hb'
    (by rw [E]; have := mul_nonpos_of_nonpos_of_nonneg h1 j1; have := mul_nonpos_of_nonneg_of_nonpos w0.le i1; linarith)
    (by rw [E]; have := mul_nonneg_of_nonpos_of_nonpos h1 j3; have := mul_nonneg w0.le i3; linarith)
    (by rw [E, ← hu, ← hw]; linarith [mul_comm u w]) (by rw [E, ← hu, ← hw]; linarith [mul_comm u w])
    (by rw [E]; have := mul_nonpos_of_nonpos_of_nonneg h1 j2; have := mul_nonpos_of_nonneg_of_nonpos w0.le i2; linarith)
    (by rw [E]; have := mul_nonneg_of_nonpos_of_nonpos h1 j4; have := mul_nonneg w0.le i4; linarith)
  have k1 := k (z a'); have k2 := k (z b')
  rw [E] at k1 k2
  have q1 : ev (g' - g) (z a') = 0 := by
    have := mul_nonneg_of_nonpos_of_nonpos h1 j3; have := mul_nonneg w0.le i3
    exact (mul_eq_zero.mp (show -w * ev (g' - g) (z a') = 0 by linarith)).resolve_left w0.ne'
  have q2 : ev (g' - g) (z b') = 0 := by
    have := mul_nonneg_of_nonpos_of_nonpos h1 j4; have := mul_nonneg w0.le i4
    exact (mul_eq_zero.mp (show -w * ev (g' - g) (z b') = 0 by linarith)).resolve_left w0.ne'
  rw [ev_sub] at q1 q2
  exact T.eqAB gen ha hx hb ha' hb' e1 e2 e3 (by linarith) (by linarith)
end

/-- turn a plane about the chord `a b` until it meets the first corner on the positive side -/
lemma turnP {z : ι → Pl} (H : ι → ℝ) {a b : ι} {Y : Finset ι} (hY : Y.Nonempty) (h : ∀ y ∈ Y, 0 < orient (z a) (z y) (z b)) (g0 : Aff) :
    ∃ μ : ℝ, (∀ y ∈ Y, ev (g0 + μ • lin (z a) (z b)) (z y) ≤ H y) ∧ (∃ y ∈ Y, ev (g0 + μ • lin (z a) (z b)) (z y) = H y) ∧
      ((∀ y ∈ Y, ev g0 (z y) ≤ H y) → 0 ≤ μ) ∧ ((∀ y ∈ Y, ev g0 (z y) < H y) → 0 < μ) := by
  obtain ⟨y, hy, m⟩ := exists_min_image Y (fun y => (H y - ev g0 (z y)) / orient (z a) (z y) (z b)) hY
  have e : ∀ μ p, ev (g0 + μ • lin (z a) (z b)) p = ev g0 p + μ * orient (z a) p (z b) := fun μ p => by rw [ev_add, ev_smul, ev_lin]
  refine ⟨(H y - ev g0 (z y)) / orient (z a) (z y) (z b), fun c hc => ?_, ⟨y, hy, ?_⟩, fun k => div_nonneg (by linarith [k y hy]) (h y hy).le,
    fun k => div_pos (by linarith [k y hy]) (h y hy)⟩
  · have := (le_div_iff₀ (h c hc)).mp (m c hc)
    rw [e]; linarith
  · rw [e, div_mul_cancel₀ _ (h y hy).ne']; ring

lemma ev_lin0 (a b : Pl) (g : Aff) (μ : ℝ) : ev (g + μ • lin a b) a = ev g a ∧ ev (g + μ • lin a b) b = ev g b := by
  constructor <;> rw [ev_add, ev_smul, ev_lin] <;> unfold orient <;> ring

section
variable {z : ι → Pl} {A X B : Finset ι} {fA fX fB : Aff} (T : SepP z A X B fA fX fB) (H : ι → ℝ)
include T
lemma SepP.Pn_ex {a b : ι} (ha : a ∈ A) (hb : b ∈ B) (nX : X.Nonempty) : ∃ g, Pn z H X a b g := by
  have ne : z a ≠ z b := fun e => by have := T.aa a ha; have := T.ab b hb; rw [e] at *; linarith
  obtain ⟨g0, h1, h2⟩ := two ne (H a) (H b)
  obtain ⟨μ, k1, k2, _⟩ := turnP H nX (fun x hx => T.pos a ha x hx b hb) g0
  obtain ⟨p1, p2⟩ := ev_lin0 (z a) (z b) g0 μ
  exact ⟨_, by rw [p1, h1], by rw [p2, h2], k1, k2⟩

lemma SepP.Pn_uniq {a b : ι} (ha : a ∈ A) (hb : b ∈ B) {g g' : Aff} (h : Pn z H X a b g) (h' : Pn z H X a b g') (p : Pl) : ev g p = ev g' p := by
  obtain ⟨a1, b1, c1, x, hx, e⟩ := h
  obtain ⟨a2, b2, c2, y, hy, e'⟩ := h'
  have := T.star (l := g - g') ha ha hy hx hb hb (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith [c1 y hy])
    (by rw [ev_sub]; linarith [c2 x hx]) (by rw [ev_sub]; linarith) (by rw [ev_sub]; linarith) p
  rw [ev_sub] at this; linarith

/-- **a first plane** below all lifted corners that touches a corner of `A` and a corner of `B` -/
lemma SepP.start (nA : A.Nonempty) (nX : X.Nonempty) (nB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ g : Aff, ev g (z a) = H a ∧ ev g (z b) = H b ∧ ∀ c ∈ A ∪ X ∪ B, ev g (z c) ≤ H c := by
  classical
  -- a bound for the heights
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ c, |H c| ≤ M := ⟨∑ c, |H c|, fun c => single_le_sum (f := fun c => |H c|) (fun _ _ => abs_nonneg _) (mem_univ c)⟩
  obtain ⟨x0, hx0, m0⟩ := exists_min_image X (fun x => ev fX (z x)) nX
  have p0 := T.xx x0 hx0
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM x0)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * M / ev fX (z x0) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have hK' : K * ev fX (z x0) = 2 * M := by rw [hK]; field_simp
  let gs : ℝ → Aff := fun s => (-K) • fX + ((max s 0) • fA + (max (-s) 0) • fB)
  have Eg : ∀ s p, ev (gs s) p = -K * ev fX p + (max s 0 * ev fA p + max (-s) 0 * ev fB p) := fun s p => by simp only [gs, ev_add, ev_smul]
  let mA : ℝ → ℝ := fun s => A.sup' nA fun a => ev (gs s) (z a) - H a
  let mB : ℝ → ℝ := fun s => B.sup' nB fun a => ev (gs s) (z a) - H a
  have ct : ∀ c, Continuous fun s => ev (gs s) (z c) - H c := fun c => by simp only [Eg]; fun_prop
  have cA : Continuous mA := Continuous.finset_sup'_apply nA fun c _ => ct c
  have cB : Continuous mB := Continuous.finset_sup'_apply nB fun c _ => ct c
  obtain ⟨a1, ha1⟩ := nA
  obtain ⟨b1, hb1⟩ := nB
  -- signs far out
  have far1 : ∃ s : ℝ, 0 ≤ s ∧ mB s ≤ mA s := by
    obtain ⟨s, hs⟩ : ∃ s, s = (2 * M + ∑ b ∈ B, |K * ev fX (z b)| + |K * ev fX (z a1)|) / ev fA (z a1) := ⟨_, rfl⟩
    have pa := T.aa a1 ha1
    have S0 : 0 ≤ ∑ b ∈ B, |K * ev fX (z b)| := sum_nonneg fun _ _ => abs_nonneg _
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by have := abs_nonneg (K * ev fX (z a1)); linarith) pa.le
    have hs' : s * ev fA (z a1) = 2 * M + ∑ b ∈ B, |K * ev fX (z b)| + |K * ev fX (z a1)| := by rw [hs]; field_simp
    refine ⟨s, s0, ?_⟩
    refine (sup'_le _ _ fun b hb => ?_).trans (le_sup' (fun a => ev (gs s) (z a) - H a) ha1)
    simp only [Eg, max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), zero_mul, add_zero]
    have q1 := single_le_sum (f := fun b => |K * ev fX (z b)|) (fun _ _ => abs_nonneg _) hb
    have q2 := mul_nonpos_of_nonneg_of_nonpos s0 (T.ab b hb).le
    have := abs_le.mp (hM b); have := abs_le.mp (hM a1)
    have := neg_abs_le (K * ev fX (z b)); have := le_abs_self (K * ev fX (z a1))
    linarith
  have far2 : ∃ s : ℝ, s ≤ 0 ∧ mA s ≤ mB s := by
    obtain ⟨s, hs⟩ : ∃ s, s = (2 * M + ∑ b ∈ A, |K * ev fX (z b)| + |K * ev fX (z b1)|) / ev fB (z b1) := ⟨_, rfl⟩
    have pa := T.bb b1 hb1
    have S0 : 0 ≤ ∑ b ∈ A, |K * ev fX (z b)| := sum_nonneg fun _ _ => abs_nonneg _
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by have := abs_nonneg (K * ev fX (z b1)); linarith) pa.le
    have hs' : s * ev fB (z b1) = 2 * M + ∑ b ∈ A, |K * ev fX (z b)| + |K * ev fX (z b1)| := by rw [hs]; field_simp
    refine ⟨-s, neg_nonpos.mpr s0, ?_⟩
    refine (sup'_le _ _ fun b hb => ?_).trans (le_sup' (fun a => ev (gs (-s)) (z a) - H a) hb1)
    simp only [Eg, neg_neg, max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), zero_mul, zero_add]
    have q1 := single_le_sum (f := fun b => |K * ev fX (z b)|) (fun _ _ => abs_nonneg _) hb
    have q2 := mul_nonpos_of_nonneg_of_nonpos s0 (T.ba b hb).le
    have := abs_le.mp (hM b); have := abs_le.mp (hM b1)
    have := neg_abs_le (K * ev fX (z b)); have := le_abs_self (K * ev fX (z b1))
    linarith
  obtain ⟨s1, p1, q1⟩ := far1
  obtain ⟨s2, p2, q2⟩ := far2
  obtain ⟨s, _, hs⟩ : ∃ s ∈ Set.Icc s2 s1, mA s - mB s = 0 := by
    have := intermediate_value_Icc (p2.trans p1) (cA.sub cB).continuousOn
    exact this ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩
  obtain ⟨a, ha, ea⟩ := exists_mem_eq_sup' ⟨a1, ha1⟩ fun a => ev (gs s) (z a) - H a
  obtain ⟨b, hb, eb⟩ := exists_mem_eq_sup' ⟨b1, hb1⟩ fun a => ev (gs s) (z a) - H a
  have ea : mA s = ev (gs s) (z a) - H a := ea
  have eb : mB s = ev (gs s) (z b) - H b := eb
  have Ec : ∀ p, ev (gs s + (0, 0, - mA s)) p = ev (gs s) p - mA s := fun p => by rw [ev_add]; simp [ev]; ring
  refine ⟨a, ha, b, hb, gs s + (0, 0, - mA s), by rw [Ec]; linarith, by rw [Ec]; linarith, fun c hc => ?_⟩
  rw [Ec]
  rcases mem_union.mp hc with hc | hc
  · rcases mem_union.mp hc with hc | hc
    · have : ev (gs s) (z c) - H c ≤ mA s := le_sup' (fun a => ev (gs s) (z a) - H a) hc
      linarith
    · -- the corners of `X` are far above the plane
      have r1 : ev (gs s) (z c) ≤ - (2 * M) := by
        rw [Eg]
        have := mul_nonpos_of_nonneg_of_nonpos (le_max_right s 0) (T.ax c hc).le
        have := mul_nonpos_of_nonneg_of_nonpos (le_max_right (-s) 0) (T.bx c hc).le
        have := mul_le_mul_of_nonneg_left (m0 c hc) K0
        linarith
      have r2 : - M ≤ mA s := by
        rcases le_total 0 s with s0 | s0
        · have : ev (gs s) (z a1) - H a1 ≤ mA s := le_sup' (fun a => ev (gs s) (z a) - H a) ha1
          rw [Eg, max_eq_left s0, max_eq_right (neg_nonpos.mpr s0)] at this
          have := mul_nonneg s0 (T.aa a1 ha1).le
          have := mul_nonneg K0 (neg_pos.mpr (T.xa a1 ha1)).le
          have := abs_le.mp (hM a1)
          linarith
        · have : ev (gs s) (z b1) - H b1 ≤ mB s := le_sup' (fun a => ev (gs s) (z a) - H a) hb1
          rw [Eg, max_eq_right s0, max_eq_left (neg_nonneg.mpr s0)] at this
          have := mul_nonneg (neg_nonneg.mpr s0) (T.bb b1 hb1).le
          have := mul_nonneg K0 (neg_pos.mpr (T.xb b1 hb1)).le
          have := abs_le.mp (hM b1)
          linarith
      have := abs_le.mp (hM c)
      linarith
  · have : ev (gs s) (z c) - H c ≤ mB s := le_sup' (fun a => ev (gs s) (z a) - H a) hc
    linarith

variable {H}
/-- **the central triangle exists** -/
lemma SepP.ex (gen : GenN z H) (nA : A.Nonempty) (nX : X.Nonempty) (nB : B.Nonempty) :
    ∃ a ∈ A, ∃ x ∈ X, ∃ b ∈ B, ∃ g : Aff, (ev g (z a) = H a ∧ ev g (z x) = H x ∧ ev g (z b) = H b) ∧ ∀ c ∈ A ∪ X ∪ B, ev g (z c) ≤ H c := by
  classical
  set S := A ∪ X ∪ B with hS
  have sA : ∀ a ∈ A, a ∈ S := fun a h => mem_union_left _ (mem_union_left _ h)
  have sX : ∀ a ∈ X, a ∈ S := fun a h => mem_union_left _ (mem_union_right _ h)
  have sB : ∀ a ∈ B, a ∈ S := fun a h => mem_union_right _ h
  obtain ⟨x0, hx0⟩ := nX
  let Fe : ι × ι → Prop := fun e => ∃ g : Aff, ev g (z e.1) = H e.1 ∧ ev g (z e.2) = H e.2 ∧ ∀ c ∈ S, ev g (z c) ≤ H c
  -- for a pair that is an edge: the steepest plane
  have st : ∀ e : ι × ι, ∃ g : Aff, e.1 ∈ A → e.2 ∈ B → Fe e → ev g (z e.1) = H e.1 ∧ ev g (z e.2) = H e.2 ∧ (∀ c ∈ S, ev g (z c) ≤ H c) ∧
      (∃ c ∈ S, 0 < orient (z e.1) (z c) (z e.2) ∧ ev g (z c) = H c) ∧
      ∀ g' : Aff, ev g' (z e.1) = H e.1 → ev g' (z e.2) = H e.2 → (∀ c ∈ S, ev g' (z c) ≤ H c) → (∀ c ∈ S, 0 < orient (z e.1) (z c) (z e.2) → ev g' (z c) < H c) →
        ev g' (z x0) < ev g (z x0) := by
    rintro ⟨a, b⟩
    by_cases h : a ∈ A ∧ b ∈ B ∧ Fe (a, b)
    swap; · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    obtain ⟨ha, hb, g0, h1, h2, h3⟩ := h
    simp only at h1 h2
    have ox := T.pos a ha x0 hx0 b hb
    let Y := S.filter fun c => 0 < orient (z a) (z c) (z b)
    have nY : Y.Nonempty := ⟨x0, mem_filter.mpr ⟨sX _ hx0, ox⟩⟩
    obtain ⟨μ, k1, ⟨y, hy, k2⟩, k3, _⟩ := turnP H nY (fun y hy => (mem_filter.mp hy).2) g0
    have μ0 := k3 fun y hy => h3 y (mem_filter.mp hy).1
    obtain ⟨p1, p2⟩ := ev_lin0 (z a) (z b) g0 μ
    refine ⟨g0 + μ • lin (z a) (z b), fun _ _ _ => ⟨by rw [p1, h1], by rw [p2, h2], fun c hc => ?_, ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2, k2⟩, ?_⟩⟩
    · by_cases i : 0 < orient (z a) (z c) (z b)
      · exact k1 c (mem_filter.mpr ⟨hc, i⟩)
      · rw [ev_add, ev_smul, ev_lin]
        have := mul_nonpos_of_nonneg_of_nonpos μ0 (not_lt.mp i)
        linarith [h3 c hc]
    · intro g' q1 q2 q3 q4
      -- both planes contain the chord
      have yo := (mem_filter.mp hy).2
      have yS := (mem_filter.mp hy).1
      have l1 := q4 y yS yo
      simp only at q1 q2
      set g := g0 + μ • lin (z a) (z b) with hg
      have d := dep (g - g') (z a) (z b) (z x0) (z y)
      rw [ev_sub g g' (z a), ev_sub g g' (z b), p1, p2, h1, h2, q1, q2] at d
      simp only [sub_self, mul_zero, zero_add] at d
      have s1 : orient (z a) (z b) (z y) = - orient (z a) (z y) (z b) := by unfold orient; ring
      have s2 : orient (z a) (z b) (z x0) = - orient (z a) (z x0) (z b) := by unfold orient; ring
      rw [s1, s2] at d
      have e : 0 < ev (g - g') (z y) := by rw [ev_sub, k2]; linarith
      have e' := mul_pos ox e
      have : 0 < ev (g - g') (z x0) := by
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos yo.le (not_lt.mp hc)
        linarith
      rw [ev_sub] at this; linarith
  choose G hG using st
  obtain ⟨a0, ha0, b0, hb0, g0, i1, i2, i3⟩ := T.start H nA ⟨x0, hx0⟩ nB
  obtain ⟨⟨a, b⟩, he, mx⟩ := exists_max_image ((A ×ˢ B).filter Fe) (fun e => ev (G e) (z x0)) ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨ha0, hb0⟩, g0, i1, i2, i3⟩⟩
  obtain ⟨hab, fe⟩ := mem_filter.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  simp only at ha hb
  obtain ⟨g1, g2, g3, ⟨c, hc, oc, gc⟩, g5⟩ := hG (a, b) ha hb fe
  simp only at g1 g2 g3 oc gc g5
  have na : c ≠ a := fun e => by rw [e] at oc; unfold orient at oc; nlinarith
  have nb : c ≠ b := fun e => by rw [e] at oc; unfold orient at oc; nlinarith
  rcases mem_union.mp hc with hc | hc
  · rcases mem_union.mp hc with hc | hc
    · -- `c ∈ A`: the pair `(c, b)` would be better
      exfalso
      have fe' : Fe (c, b) := ⟨G (a, b), gc, g2, g3⟩
      obtain ⟨_, _, _, _, h5⟩ := hG (c, b) hc hb fe'
      have := h5 (G (a, b)) gc g2 g3 fun u hu ou => lt_of_le_of_ne (g3 u hu) fun e => ?_
      · exact absurd (mx (c, b) (mem_filter.mpr ⟨mem_product.mpr ⟨hc, hb⟩, fe'⟩)) (not_le.mpr this)
      simp only at ou
      have ua : u ≠ a := fun e' => by
        rw [e'] at ou
        have : orient (z c) (z a) (z b) = - orient (z a) (z c) (z b) := by unfold orient; ring
        rw [this] at ou; linarith
      have uc : u ≠ c := fun e' => by rw [e'] at ou; unfold orient at ou; nlinarith
      have ub : u ≠ b := fun e' => by rw [e'] at ou; unfold orient at ou; nlinarith
      exact gen a c b u oc.ne' ua uc ub _ ⟨g1, gc, g2, e⟩
    · exact ⟨a, ha, c, hc, b, hb, G (a, b), ⟨g1, gc, g2⟩, g3⟩
  · exfalso
    have fe' : Fe (a, c) := ⟨G (a, b), g1, gc, g3⟩
    obtain ⟨_, _, _, _, h5⟩ := hG (a, c) ha hc fe'
    have := h5 (G (a, b)) g1 gc g3 fun u hu ou => lt_of_le_of_ne (g3 u hu) fun e => ?_
    · exact absurd (mx (a, c) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩, fe'⟩)) (not_le.mpr this)
    simp only at ou
    have ub : u ≠ b := fun e' => by
      rw [e'] at ou
      have : orient (z a) (z b) (z c) = - orient (z a) (z c) (z b) := by unfold orient; ring
      rw [this] at ou; linarith
    have uc : u ≠ c := fun e' => by rw [e'] at ou; unfold orient at ou; nlinarith
    have ua : u ≠ a := fun e' => by rw [e'] at ou; unfold orient at ou; nlinarith
    exact gen a c b u oc.ne' ua uc ub _ ⟨g1, gc, g2, e⟩
end

/-- general position after a small move of the start heights -/
lemma genN_ev {pos : ι → ℕ} (inj : Function.Injective pos) (z : ι → Pl) (s d : ι → ℝ) (t : ℝ) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), GenN z (ht (mv pos s ε) d t) := by
  have key : ∀ p q r u : ι, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), orient (z p) (z q) (z r) ≠ 0 → u ≠ p → u ≠ q → u ≠ r → ∀ g : Aff,
      ¬ (ev g (z p) = ht (mv pos s ε) d t p ∧ ev g (z q) = ht (mv pos s ε) d t q ∧ ev g (z r) = ht (mv pos s ε) d t r ∧ ev g (z u) = ht (mv pos s ε) d t u) := by
    intro p q r u
    by_cases h : orient (z p) (z q) (z r) ≠ 0 ∧ u ≠ p ∧ u ≠ q ∧ u ≠ r
    · obtain ⟨m1, h1, h2, h3⟩ := h
      have h1 : pos u ≠ pos p := fun e => h1 (inj e)
      have h2 : pos u ≠ pos q := fun e => h2 (inj e)
      have h3 : pos u ≠ pos r := fun e => h3 (inj e)
      obtain ⟨w1, e1⟩ : ∃ w, w = orient (z q) (z r) (z u) := ⟨_, rfl⟩
      obtain ⟨w2, e2⟩ : ∃ w, w = orient (z p) (z r) (z u) := ⟨_, rfl⟩
      obtain ⟨w3, e3⟩ : ∃ w, w = orient (z p) (z q) (z u) := ⟨_, rfl⟩
      obtain ⟨w4, e4⟩ : ∃ w, w = orient (z p) (z q) (z r) := ⟨_, rfl⟩
      have w0 : w4 ≠ 0 := by rw [e4]; exact m1
      let P : Polynomial ℝ := Polynomial.C (w1 * ht s d t p + w3 * ht s d t r - w2 * ht s d t q - w4 * ht s d t u) + (Polynomial.C w1 * Polynomial.X ^ (pos p + 1)
        + Polynomial.C w3 * Polynomial.X ^ (pos r + 1) - Polynomial.C w2 * Polynomial.X ^ (pos q + 1) - Polynomial.C w4 * Polynomial.X ^ (pos u + 1))
      have P0 : P ≠ 0 := fun e => by
        have := congrArg (fun Q => Q.coeff (pos u + 1)) e
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        rw [if_neg (show ¬ pos u + 1 = pos p + 1 by omega), if_neg (show ¬ pos u + 1 = pos r + 1 by omega), if_neg (show ¬ pos u + 1 = pos q + 1 by omega)] at this
        simp at this
        exact w0 this
      have fin : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ∉ (P.roots.toFinset : Set ℝ) := by
        have h1 : (((P.roots.toFinset : Set ℝ) \ {0})ᶜ) ∈ 𝓝 (0 : ℝ) :=
          ((P.roots.toFinset.finite_toSet.subset Set.diff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ε h2 h3 h4
        exact h2 ⟨h4, h3⟩
      filter_upwards [fin] with ε hε _ _ _ _ g hg
      obtain ⟨g1, g2, g3, g4⟩ := hg
      apply hε
      rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots P0, Polynomial.IsRoot.def]
      have dd := dep g (z p) (z q) (z r) (z u)
      rw [g1, g2, g3, g4, ← e1, ← e2, ← e3, ← e4] at dd
      simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      unfold ht mv at dd
      unfold ht
      linarith
    · filter_upwards with ε m1 h1 h2 h3
      exact absurd ⟨m1, h1, h2, h3⟩ h
  have := Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr fun r => Filter.eventually_all.mpr fun u => key p q r u
  filter_upwards [this] with ε hε p q r u m1 h1 h2 h3 g
  exact hε p q r u m1 h1 h2 h3 g

end Shapes.CP
