import Curve.Arc

/-!
# Lemmas 1*, 2*, 3: a pair of walls serves at most five hubs
-/
open Finset
namespace Shapes.Curve
variable {P Q X : Type} [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q]

/-- **no `a b a b a`** with `b` to the east of the line (or on it), for one hub function `s f + t g - h` -/
lemma no5 {p : P → Aff} {q : Q → Aff} (hp : ∀ i, 0 < (p i).1) (hq : ∀ j, 0 < (q j).1) {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) {i : P} {j : Q} {α β : ℝ}
    {a1 a2 a3 : ℝ} {b1 b2 : ℝ × ℝ} (o1 : a1 < b1.2) (o2 : b1.2 < a2) (o3 : a2 < b2.2) (o4 : b2.2 < a3)
    (e1 : ev (p i) (pt α β a1) = fm p (pt α β a1)) (e2 : ev (p i) (pt α β a2) = fm p (pt α β a2)) (e3 : ev (p i) (pt α β a3) = fm p (pt α β a3))
    (d1 : ev (q j) b1 = fm q b1) (d2 : ev (q j) b2 = fm q b2) (E1 : α * b1.2 + β ≤ b1.1) (E2 : α * b2.2 + β ≤ b2.1)
    (F : s * fm p (pt α β a2) + t * fm q (pt α β a2) - h = 0) (F1 : s * fm p b1 + t * fm q b1 - h ≤ 0) (F2 : s * fm p b2 + t * fm q b2 - h ≤ 0)
    (Fs : s * fm p b1 + t * fm q b1 - h < 0 ∨ s * fm p b2 + t * fm q b2 - h < 0) : False := by
  -- `H = s p_i + t q_j - h` along the line
  have key : ∀ b : ℝ × ℝ, a1 < b.2 → b.2 < a3 → ev (q j) b = fm q b → α * b.2 + β ≤ b.1 →
      s * ev (p i) (pt α β b.2) + t * ev (q j) (pt α β b.2) - h ≤ s * fm p b + t * fm q b - h := by
    intro b l1 l2 d E
    obtain ⟨k, hk⟩ := fm_ex p b
    have g1 := (fm_le p (pt α β a1) k)
    have g3 := (fm_le p (pt α β a3) k)
    rw [← e1] at g1; rw [← e3] at g3
    have c : ev (p i) (pt α β b.2) ≤ ev (p k) (pt α β b.2) := by
      rw [ev_pt, ev_pt] at *
      have m1 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr l2.le)
      have m2 := mul_le_mul_of_nonneg_left g3 (sub_nonneg.mpr l1.le)
      have : 0 < a3 - a1 := by linarith
      refine le_of_mul_le_mul_left ?_ this
      nlinarith
    have c1 : ev (p k) (pt α β b.2) ≤ ev (p k) b := by
      have := mul_le_mul_of_nonneg_left E (hp k).le
      simp only [ev, pt]; linarith
    have c2 : ev (q j) (pt α β b.2) ≤ ev (q j) b := by
      have := mul_le_mul_of_nonneg_left E (hq j).le
      simp only [ev, pt]; linarith
    rw [← hk, ← d]
    have := mul_le_mul_of_nonneg_left (c.trans c1) hs.le
    have := mul_le_mul_of_nonneg_left c2 ht.le
    linarith
  have k1 := key b1 o1 (by linarith) d1 E1
  have k2 := key b2 (by linarith) o4 d2 E2
  have k0 : 0 ≤ s * ev (p i) (pt α β a2) + t * ev (q j) (pt α β a2) - h := by
    have := mul_le_mul_of_nonneg_left (fm_le q (pt α β a2) j) ht.le
    rw [e2]; linarith
  have n1 := k1.trans F1
  have n2 := k2.trans F2
  have m1 := sub_pos.mpr o2
  have m2 := sub_pos.mpr o3
  have m3 : 0 < b2.2 - b1.2 := by linarith
  have q0 := mul_nonneg m3.le k0
  rw [ev_pt, ev_pt] at *
  rcases Fs with Fs | Fs
  · have q1 := mul_neg_of_pos_of_neg m2 (k1.trans_lt Fs)
    have q2 := mul_nonpos_of_nonneg_of_nonpos m1.le n2
    nlinarith
  · have q1 := mul_nonpos_of_nonneg_of_nonpos m2.le n1
    have q2 := mul_neg_of_pos_of_neg m1 (k2.trans_lt Fs)
    nlinarith

variable [Fintype X] [Nonempty X] {K : Conf P Q X}

/-- both functions of the wall are smallest at `v` -/
def Tie (p : P → Aff) (w : P × P) (v : ℝ × ℝ) : Prop := ev (p w.1) v = fm p v ∧ ev (p w.2) v = fm p v

/-- the line of a wall as a graph over the height -/
lemma line_of {p : P → Aff} {w : P × P} (h : (p w.1).1 < (p w.2).1) : ∃ α β, ∀ v, ev (p w.1) v = ev (p w.2) v → v = pt α β v.2 := by
  refine ⟨((p w.1).2.1 - (p w.2).2.1) / ((p w.2).1 - (p w.1).1), ((p w.1).2.2 - (p w.2).2.2) / ((p w.2).1 - (p w.1).1), fun v hv => Prod.ext ?_ rfl⟩
  have : (p w.2).1 - (p w.1).1 ≠ 0 := by linarith
  simp only [ev, pt] at *
  field_simp
  linarith

/-- three hubs one after the other, each crossing first `W`, then `V` -/
lemma blk (S : Sg K) {w : P × P} {z : Q × Q} {α β α' β' : ℝ} (lw : ∀ v, ev (K.p w.1) v = ev (K.p w.2) v → v = pt α β v.2)
    (lz : ∀ v, ev (K.q z.1) v = ev (K.q z.2) v → v = pt α' β' v.2) {x0 x1 x2 : X} (n01 : x0 ≠ x1) (n21 : x2 ≠ x1) {a0 b0 a1 b1 a2 b2 : ℝ}
    (o1 : a0 < b0) (o2 : b0 < a1) (o3 : a1 < b1) (o4 : b1 < a2) (o5 : a2 < b2)
    (A0 : Tie K.p w (GG K a0)) (A1 : Tie K.p w (GG K a1)) (A2 : Tie K.p w (GG K a2))
    (B0 : Tie K.q z (GG K b0)) (B1 : Tie K.q z (GG K b1)) (B2 : Tie K.q z (GG K b2))
    (Sb0 : Str K x0 b0) (Sa1 : Str K x1 a1) (Sb1 : Str K x1 b1) (Sa2 : Str K x2 a2) :
    ¬ (α * b0 + β ≤ α' * b0 + β' ∧ α * b1 + β ≤ α' * b1 + β') ∧ ¬ (α' * a1 + β' ≤ α * a1 + β ∧ α' * a2 + β' ≤ α * a2 + β) := by
  have La : ∀ {a}, Tie K.p w (GG K a) → GG K a = pt α β a := fun h => lw _ (h.1.trans h.2.symm)
  have Lb : ∀ {b}, Tie K.q z (GG K b) → GG K b = pt α' β' b := fun h => lz _ (h.1.trans h.2.symm)
  constructor
  · rintro ⟨h0, h1⟩
    have f1 := Sa1.1
    have f0 := Sb0.2 x1 n01.symm
    have f2 := Sb1.1
    unfold FF at f0 f1 f2
    have t0 := A0.1; have t1 := A1.1; have t2 := A2.1
    rw [La A0] at t0; rw [La A1] at t1 f1; rw [La A2] at t2
    refine no5 (s := 1) (t := K.t x1) (h := K.h x1) (b1 := GG K b0) (b2 := GG K b1) S.p1 S.q1 one_pos (K.tpos x1) o1 o2 o3 o4 t0 t1 t2 B0.1 B1.1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Lb B0]; exact h0
    · rw [Lb B1]; exact h1
    · linarith
    · linarith
    · linarith
    · left; linarith
  · rintro ⟨h0, h1⟩
    have f1 := Sb1.1
    have f0 := Sa1.1
    have f2 := Sa2.2 x1 n21.symm
    unfold FF at f0 f1 f2
    have t0 := B0.1; have t1 := B1.1; have t2 := B2.1
    rw [Lb B0] at t0; rw [Lb B1] at t1 f1; rw [Lb B2] at t2
    refine no5 (s := K.t x1) (t := 1) (h := K.h x1) (b1 := GG K a1) (b2 := GG K a2) S.q1 S.p1 (K.tpos x1) one_pos o2 o3 o4 o5 t0 t1 t2 A1.1 A2.1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [La A1]; exact h0
    · rw [La A2]; exact h1
    · linarith
    · linarith
    · linarith
    · right; linarith

/-- **a pair of walls serves at most five hubs** -/
theorem five (S : Sg K) {w : P × P} {z : Q × Q} (hw : (K.p w.1).1 < (K.p w.2).1) (hz : (K.q z.1).1 < (K.q z.2).1) (T : Finset X)
    (hT : ∀ x ∈ T, ∃ a b, a < b ∧ Tie K.p w (GG K a) ∧ Tie K.q z (GG K b) ∧ Str K x a ∧ Str K x b) : T.card ≤ 5 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨T', hT', c6⟩ := exists_subset_card_eq (show 6 ≤ T.card by omega)
  choose! a b o A B Sa Sb using fun x (hx : x ∈ T') => hT x (hT' hx)
  have inj : Set.InjOn a T' := fun x hx y hy e => (Sa x hx).uniq (e ▸ Sa y hy)
  have ci : (T'.image a).card = 6 := by rw [card_image_of_injOn inj, c6]
  let r := (T'.image a).orderEmbOfFin ci
  have hr : ∀ n, ∃ x ∈ T', a x = r n := fun n => mem_image.mp (orderEmbOfFin_mem _ ci n)
  choose x xT xr using hr
  have ne : ∀ {m n : Fin 6}, m < n → x m ≠ x n := fun h e => by
    have := r.strictMono h
    rw [← xr, ← xr, e] at this; exact lt_irrefl _ this
  have o' : ∀ {m n : Fin 6}, m < n → b (x m) < a (x n) := fun {m n} h => by
    by_contra hh; push Not at hh
    have l := r.strictMono h
    rw [← xr, ← xr] at l
    exact ne h (((Sa _ (xT m)).between S (Sb _ (xT m)) l.le hh).uniq (Sa _ (xT n)))
  have oo := fun n => o _ (xT n)
  obtain ⟨α, β, lw⟩ := line_of hw
  obtain ⟨α', β', lz⟩ := line_of hz
  have L := blk S lw lz (ne (show (0 : Fin 6) < 1 by decide)) (ne (show (1 : Fin 6) < 2 by decide)).symm (oo 0) (o' (by decide)) (oo 1) (o' (by decide)) (oo 2)
    (A _ (xT 0)) (A _ (xT 1)) (A _ (xT 2)) (B _ (xT 0)) (B _ (xT 1)) (B _ (xT 2)) (Sb _ (xT 0)) (Sa _ (xT 1)) (Sb _ (xT 1)) (Sa _ (xT 2))
  have R := blk S lw lz (ne (show (3 : Fin 6) < 4 by decide)) (ne (show (4 : Fin 6) < 5 by decide)).symm (oo 3) (o' (by decide)) (oo 4) (o' (by decide)) (oo 5)
    (A _ (xT 3)) (A _ (xT 4)) (A _ (xT 5)) (B _ (xT 3)) (B _ (xT 4)) (B _ (xT 5)) (Sb _ (xT 3)) (Sa _ (xT 4)) (Sb _ (xT 4)) (Sa _ (xT 5))
  have s0 := oo 0; have s1 := oo 1; have s2 := oo 2; have s3 := oo 3; have s4 := oo 4; have s5 := oo 5
  have u0 := o' (show (0 : Fin 6) < 1 by decide); have u1 := o' (show (1 : Fin 6) < 2 by decide); have u2 := o' (show (2 : Fin 6) < 3 by decide)
  have u3 := o' (show (3 : Fin 6) < 4 by decide); have u4 := o' (show (4 : Fin 6) < 5 by decide)
  set c := b (x 2)
  -- the difference of the two lines is affine in the height
  rcases le_total α α' with h | h <;> rcases le_total (α * c + β) (α' * c + β') with h' | h'
  · exact R.1 ⟨by nlinarith, by nlinarith⟩
  · exact L.2 ⟨by nlinarith, by nlinarith⟩
  · exact L.1 ⟨by nlinarith, by nlinarith⟩
  · exact R.2 ⟨by nlinarith, by nlinarith⟩

end Shapes.Curve
#print axioms Shapes.Curve.five
