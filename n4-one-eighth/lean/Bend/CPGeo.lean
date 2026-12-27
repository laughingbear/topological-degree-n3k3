import Bend.CPBound

/-!
# Convex polygons with moving heights: chords, lower edges, the central triangle
-/
open Finset
namespace Shapes.CP

abbrev Pl := ℝ × ℝ
/-- affine functions on the plane -/
abbrev Aff := ℝ × ℝ × ℝ
def ev (g : Aff) (p : Pl) : ℝ := g.1 * p.1 + g.2.1 * p.2 + g.2.2

def orient (p q r : Pl) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma ev_add (g h : Aff) (p : Pl) : ev (g + h) p = ev g p + ev h p := by simp only [ev, Prod.fst_add, Prod.snd_add]; ring
lemma ev_smul (c : ℝ) (g : Aff) (p : Pl) : ev (c • g) p = c * ev g p := by simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma ev_sub (g h : Aff) (p : Pl) : ev (g - h) p = ev g p - ev h p := by simp only [ev, Prod.fst_sub, Prod.snd_sub]; ring

lemma dep (g : Aff) (p q r s : Pl) : orient q r s * ev g p + orient p q s * ev g r = orient p r s * ev g q + orient p q r * ev g s := by
  unfold orient ev; ring

/-- the affine function that vanishes on the line `a b` -/
def lin (a b : Pl) : Aff := (b.2 - a.2, -(b.1 - a.1), -a.1 * (b.2 - a.2) + a.2 * (b.1 - a.1))
lemma ev_lin (a b p : Pl) : ev (lin a b) p = orient a p b := by unfold ev lin orient; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the corners `z` are the corners of a strictly convex polygon, in the cyclic order given by `pos` -/
def Conv (pos : ι → ℕ) (z : ι → Pl) : Prop := ∀ i j k, pos i < pos j → pos j < pos k → 0 < orient (z i) (z j) (z k)

section one
variable {pos : ι → ℕ} {z : ι → Pl} (hz : Conv pos z) (H : ι → ℝ)

include hz in
/-- two crossing chords -/
lemma cross {p q r s : ι} (h1 : pos p < pos q) (h2 : pos q < pos r) (h3 : pos r < pos s) {g g' : Aff}
    (gp : ev g (z p) = H p) (gr : ev g (z r) = H r) (gq : ev g (z q) ≤ H q) (gs : ev g (z s) ≤ H s)
    (gq' : ev g' (z q) = H q) (gs' : ev g' (z s) = H s) (gp' : ev g' (z p) ≤ H p) (gr' : ev g' (z r) ≤ H r) :
    (ev g (z q) = H q ∧ ev g (z s) = H s) ∧ (ev g' (z p) = H p ∧ ev g' (z r) = H r) := by
  have d1 := dep g (z p) (z q) (z r) (z s)
  have d2 := dep g' (z p) (z q) (z r) (z s)
  have o1 := hz q r s h2 h3
  have o2 := hz p q s h1 (h2.trans h3)
  have o3 := hz p r s (h1.trans h2) h3
  have o4 := hz p q r h1 h2
  rw [gp, gr] at d1
  rw [gq', gs'] at d2
  have e1 := mul_le_mul_of_nonneg_left gq o3.le
  have e2 := mul_le_mul_of_nonneg_left gs o4.le
  have e3 := mul_le_mul_of_nonneg_left gp' o1.le
  have e4 := mul_le_mul_of_nonneg_left gr' o2.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_left_cancel₀ o3.ne' (by linarith)
  · exact mul_left_cancel₀ o4.ne' (by linarith)
  · exact mul_left_cancel₀ o1.ne' (by linarith)
  · exact mul_left_cancel₀ o2.ne' (by linarith)

/-- no four corners are flat -/
def Gen (pos : ι → ℕ) (z : ι → Pl) (H : ι → ℝ) : Prop := ∀ (g : Aff) (p q r s : ι), pos p < pos q → pos q < pos r → pos r < pos s →
  ¬ (ev g (z p) = H p ∧ ev g (z q) = H q ∧ ev g (z r) = H r ∧ ev g (z s) = H s)

/-- there is an affine function with given values at `a`, `b` -/
lemma two {a b : ι} (hab : z a ≠ z b) (u v : ℝ) : ∃ g : Aff, ev g (z a) = u ∧ ev g (z b) = v := by
  by_cases h : (z a).1 = (z b).1
  · have h2 : (z b).2 - (z a).2 ≠ 0 := fun e => hab (Prod.ext h (by linarith))
    refine ⟨(0, (v - u) / ((z b).2 - (z a).2), u - (v - u) / ((z b).2 - (z a).2) * (z a).2), ?_, ?_⟩
    · simp only [ev]; ring
    · simp only [ev]; field_simp; ring
  · have h2 : (z b).1 - (z a).1 ≠ 0 := fun e => h (by linarith)
    refine ⟨((v - u) / ((z b).1 - (z a).1), 0, u - (v - u) / ((z b).1 - (z a).1) * (z a).1), ?_, ?_⟩
    · simp only [ev]; ring
    · simp only [ev]; field_simp; ring

include hz in
/-- turn a plane about the chord `a b` until it meets the first corner on one side -/
lemma hinge {a b : ι} {Y : Finset ι} (hY : Y.Nonempty) (h : ∀ y ∈ Y, pos a < pos y ∧ pos y < pos b) {g0 : Aff}
    (ga : ev g0 (z a) = H a) (gb : ev g0 (z b) = H b) :
    ∃ g : Aff, ev g (z a) = H a ∧ ev g (z b) = H b ∧ (∀ y ∈ Y, ev g (z y) ≤ H y) ∧ (∃ y ∈ Y, ev g (z y) = H y) ∧
      ((∀ y ∈ Y, ev g0 (z y) ≤ H y) → ∀ c, pos c < pos a ∨ pos b < pos c → ev g (z c) ≤ ev g0 (z c)) := by
  have up : ∀ y ∈ Y, 0 < orient (z a) (z y) (z b) := fun y hy => hz _ _ _ (h y hy).1 (h y hy).2
  obtain ⟨y, hy, m⟩ := exists_min_image Y (fun y => (H y - ev g0 (z y)) / orient (z a) (z y) (z b)) hY
  set μ := (H y - ev g0 (z y)) / orient (z a) (z y) (z b) with hμ
  have e : ∀ p, ev (g0 + μ • lin (z a) (z b)) p = ev g0 p + μ * orient (z a) p (z b) := fun p => by rw [ev_add, ev_smul, ev_lin]
  refine ⟨g0 + μ • lin (z a) (z b), ?_, ?_, ?_, ⟨y, hy, ?_⟩, ?_⟩
  · rw [e, ga]; simp [orient]
  · rw [e, gb]; unfold orient; ring
  · intro c hc
    have := (le_div_iff₀ (up c hc)).mp (m c hc)
    rw [e]; linarith
  · rw [e, hμ, div_mul_cancel₀ _ (up y hy).ne']; ring
  · intro h0 c hc
    have μ0 : 0 ≤ μ := div_nonneg (by linarith [h0 y hy]) (up y hy).le
    have : orient (z a) (z c) (z b) ≤ 0 := by
      have ab := (h y hy).1.trans (h y hy).2
      rcases hc with hc | hc
      · have := hz _ _ _ hc ab
        unfold orient at *; nlinarith
      · have := hz _ _ _ ab hc
        unfold orient at *; nlinarith
    rw [e]
    nlinarith

variable (X : Finset ι)
/-- the plane of the central triangle of `{a, b} ∪ X` -/
def Pn (z : ι → Pl) (H : ι → ℝ) (X : Finset ι) (a b : ι) (g : Aff) : Prop :=
  ev g (z a) = H a ∧ ev g (z b) = H b ∧ (∀ x ∈ X, ev g (z x) ≤ H x) ∧ ∃ x ∈ X, ev g (z x) = H x

variable {X}
include hz in
lemma Pn_uniq {a b : ι} (hX : ∀ x ∈ X, pos a < pos x ∧ pos x < pos b) {g g' : Aff} (h : Pn z H X a b g) (h' : Pn z H X a b g') (p : Pl) : ev g p = ev g' p := by
  obtain ⟨a1, b1, c1, x, hx, e⟩ := h
  obtain ⟨a2, b2, c2, y, hy, e'⟩ := h'
  have key : ∀ q r : Pl, orient (z a) r (z b) * ev (g - g') q = orient (z a) q (z b) * ev (g - g') r := fun q r => by
    have d := dep (g - g') (z a) (z b) q r
    rw [ev_sub g g' (z a), ev_sub g g' (z b), a1, a2, b1, b2] at d
    simp only [sub_self, mul_zero, zero_add] at d
    have s1 : orient (z a) (z b) r = - orient (z a) r (z b) := by unfold orient; ring
    have s2 : orient (z a) (z b) q = - orient (z a) q (z b) := by unfold orient; ring
    rw [s1, s2] at d; linarith
  have ux := hz _ _ _ (hX x hx).1 (hX x hx).2
  have uy := hz _ _ _ (hX y hy).1 (hX y hy).2
  have k := key (z x) (z y)
  have i1 : 0 ≤ ev (g - g') (z x) := by rw [ev_sub, e]; linarith [c2 x hx]
  have i2 : ev (g - g') (z y) ≤ 0 := by rw [ev_sub, e']; linarith [c1 y hy]
  have z0 : ev (g - g') (z x) = 0 := by
    refine le_antisymm ?_ i1
    by_contra hc; push Not at hc
    have := mul_pos uy hc
    have := mul_nonpos_of_nonneg_of_nonpos ux.le i2
    linarith
  have := key p (z x)
  rw [z0, mul_zero] at this
  have := (mul_eq_zero.mp this).resolve_left ux.ne'
  rw [ev_sub] at this; linarith

include hz in
lemma ne_z {a b x : ι} (h1 : pos a < pos x) (h2 : pos x < pos b) : z a ≠ z b := fun e => by
  have := hz _ _ _ h1 h2
  rw [e] at this; unfold orient at this; nlinarith

include hz in
lemma Pn_ex {a b : ι} (hX : ∀ x ∈ X, pos a < pos x ∧ pos x < pos b) (ne : X.Nonempty) : ∃ g, Pn z H X a b g := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨g0, h1, h2⟩ := two (ne_z hz (hX x hx).1 (hX x hx).2) (H a) (H b)
  obtain ⟨g, a1, a2, a3, a4, _⟩ := hinge hz H ⟨x, hx⟩ hX h1 h2
  exact ⟨g, a1, a2, a3, a4⟩

/-- `a b` is a lower edge of the lifted corners `S` -/
def Edge (z : ι → Pl) (H : ι → ℝ) (S : Finset ι) (a b : ι) : Prop := ∃ g : Aff, ev g (z a) = H a ∧ ev g (z b) = H b ∧ ∀ c ∈ S, ev g (z c) ≤ H c

variable {RA RB : Finset ι}
include hz in
/-- the central triangle exists -/
lemma central_ex (hA : ∀ a ∈ RA, ∀ x ∈ X, pos a < pos x) (hB : ∀ b ∈ RB, ∀ x ∈ X, pos x < pos b) (inj : Function.Injective pos)
    (nA : RA.Nonempty) (nB : RB.Nonempty) (nX : X.Nonempty) :
    ∃ a ∈ RA, ∃ b ∈ RB, ∃ g, Pn z H X a b g ∧ ∀ c ∈ RA ∪ RB, ev g (z c) ≤ H c := by
  classical
  obtain ⟨x0, hx0⟩ := nX
  set S := (RA ∪ RB) ∪ X with hS
  have st : ∃ e : ι × ι, e ∈ (RA ×ˢ RB).filter fun e => Edge z H S e.1 e.2 := by
    obtain ⟨a, ha, ma⟩ := exists_min_image RA pos nA
    obtain ⟨b, hb, mb⟩ := exists_max_image RB pos nB
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩⟩
    have h1 := hA a ha x0 hx0
    have h2 := hB b hb x0 hx0
    obtain ⟨g0, e1, e2⟩ := two (ne_z hz h1 h2) (H a) (H b)
    have hY : ∀ y ∈ (S.erase a).erase b, pos a < pos y ∧ pos y < pos b := by
      intro y hy
      obtain ⟨yb, hy⟩ := mem_erase.mp hy
      obtain ⟨ya, hy⟩ := mem_erase.mp hy
      have na : pos a ≠ pos y := fun e => ya (inj e).symm
      have nb : pos y ≠ pos b := fun e => yb (inj e)
      rcases mem_union.mp hy with hy | hy
      · rcases mem_union.mp hy with hy | hy
        · exact ⟨lt_of_le_of_ne (ma y hy) na, (hA y hy x0 hx0).trans h2⟩
        · exact ⟨h1.trans (hB y hy x0 hx0), lt_of_le_of_ne (mb y hy) nb⟩
      · exact ⟨hA a ha y hy, hB b hb y hy⟩
    obtain ⟨g, a1, a2, a3, _⟩ := hinge hz H (Y := (S.erase a).erase b)
      ⟨x0, mem_erase.mpr ⟨fun e => by rw [e] at h2; exact lt_irrefl _ h2, mem_erase.mpr ⟨fun e => by rw [e] at h1; exact lt_irrefl _ h1, mem_union_right _ hx0⟩⟩⟩ hY e1 e2
    refine ⟨g, a1, a2, fun c hc => ?_⟩
    by_cases ca : c = a
    · rw [ca, a1]
    by_cases cb : c = b
    · rw [cb, a2]
    exact a3 c (mem_erase.mpr ⟨cb, mem_erase.mpr ⟨ca, hc⟩⟩)
  obtain ⟨⟨a, b⟩, he, mi⟩ := exists_min_image _ (fun e : ι × ι => pos e.2 - pos e.1) st
  obtain ⟨hab, g0, e1, e2, e3⟩ := mem_filter.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  simp only at ha hb e1 e2 mi
  have h1 := hA a ha x0 hx0
  have h2 := hB b hb x0 hx0
  obtain ⟨g, a1, a2, a3, ⟨y, hy, ey⟩, a5⟩ := hinge hz H (Y := S.filter fun c => pos a < pos c ∧ pos c < pos b)
    ⟨x0, mem_filter.mpr ⟨mem_union_right _ hx0, h1, h2⟩⟩ (fun y hy => (mem_filter.mp hy).2) e1 e2
  have all : ∀ c ∈ S, ev g (z c) ≤ H c := by
    intro c hc
    by_cases i : pos a < pos c ∧ pos c < pos b
    · exact a3 c (mem_filter.mpr ⟨hc, i⟩)
    by_cases ca : c = a
    · rw [ca, a1]
    by_cases cb : c = b
    · rw [cb, a2]
    refine (a5 (fun y hy => e3 y (mem_filter.mp hy).1) c ?_).trans (e3 c hc)
    have na : pos c ≠ pos a := fun e => ca (inj e)
    have nb : pos c ≠ pos b := fun e => cb (inj e)
    omega
  obtain ⟨hyS, y1, y2⟩ := mem_filter.mp hy
  refine ⟨a, ha, b, hb, g, ⟨a1, a2, fun x hx => all x (mem_union_right _ hx), ?_⟩, fun c hc => all c (mem_union_left _ hc)⟩
  rcases mem_union.mp hyS with hyS | hyS
  · exfalso
    rcases mem_union.mp hyS with hyS | hyS
    · have := mi (y, b) (mem_filter.mpr ⟨mem_product.mpr ⟨hyS, hb⟩, g, ey, a2, all⟩)
      simp only at this; omega
    · have := mi (a, y) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hyS⟩, g, a1, ey, all⟩)
      simp only at this; omega
  · exact ⟨y, hyS, ey⟩

include hz in
/-- no lower edge is nearer to `X` than the central triangle -/
lemma nearest (gen : Gen pos z H) {a b a' b' : ι} {g g' : Aff} (hX : ∀ x ∈ X, pos a < pos x ∧ pos x < pos b)
    (hX' : ∀ x ∈ X, pos a' < pos x ∧ pos x < pos b') (h : Pn z H X a b g) (h1 : ev g (z a') ≤ H a') (h2 : ev g (z b') ≤ H b')
    (e1 : ev g' (z a') = H a') (e2 : ev g' (z b') = H b') (i1 : ev g' (z a) ≤ H a) (i2 : ev g' (z b) ≤ H b) (iX : ∀ x ∈ X, ev g' (z x) ≤ H x) :
    pos a' ≤ pos a ∧ pos b ≤ pos b' := by
  obtain ⟨ga, gb, _, x, hx, gx⟩ := h
  constructor <;> by_contra hc <;> push Not at hc
  · obtain ⟨⟨u, v⟩, _⟩ := cross hz H hc (hX' x hx).1 (hX' x hx).2 ga gx h1 h2 e1 e2 i1 (iX x hx)
    exact gen g a a' x b' hc (hX' x hx).1 (hX' x hx).2 ⟨ga, u, gx, v⟩
  · obtain ⟨_, u, v⟩ := cross hz H (hX' x hx).1 (hX' x hx).2 hc e1 e2 (iX x hx) i2 gx gb h1 h2
    exact gen g a' x b' b (hX' x hx).1 (hX' x hx).2 hc ⟨u, gx, v, gb⟩
end one
end Shapes.CP
