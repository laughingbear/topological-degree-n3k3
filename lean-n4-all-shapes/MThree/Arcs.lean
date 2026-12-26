import MThree.Plane

/-!
# Theorem 6 of P833 for hubs with `t = 1`, and Lemma A (at most `2|X|` arcs), in general position
-/
open Finset
namespace Shapes.MThree
open Shapes.Curve

variable {P Q X R : Type} [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype R] [Nonempty R] {K : Plane P Q X}

/-- **Lemmas 1*, 2*: no `a b a b a`** with `b` strictly to the east of the line -/
lemma no5 {p : P → Aff} {q : Q → Aff} {w : X → Aff} (S : ∀ i j x, 0 < (p i).1 + (q j).1 - (w x).1) {i : P} {j : Q} {α β : ℝ}
    {a1 a2 a3 : ℝ} {b1 b2 : ℝ × ℝ} (o1 : a1 < b1.2) (o2 : b1.2 < a2) (o3 : a2 < b2.2) (o4 : b2.2 < a3)
    (e1 : ev (p i) (pt α β a1) = fm p (pt α β a1)) (e2 : ev (p i) (pt α β a2) = fm p (pt α β a2)) (e3 : ev (p i) (pt α β a3) = fm p (pt α β a3))
    (d1 : ev (q j) b1 = fm q b1) (d2 : ev (q j) b2 = fm q b2) (E1 : α * b1.2 + β < b1.1) (E2 : α * b2.2 + β < b2.1)
    (H : ∃ y, 0 ≤ fm p (pt α β a2) + fm q (pt α β a2) - ev (w y) (pt α β a2)) (F1 : ∀ y, fm p b1 + fm q b1 - ev (w y) b1 ≤ 0)
    (F2 : ∀ y, fm p b2 + fm q b2 - ev (w y) b2 ≤ 0) : False := by
  obtain ⟨y, H⟩ := H
  have key : ∀ b : ℝ × ℝ, a1 < b.2 → b.2 < a3 → ev (q j) b = fm q b → α * b.2 + β < b.1 → (∀ y, fm p b + fm q b - ev (w y) b ≤ 0) →
      ev (p i) (pt α β b.2) + ev (q j) (pt α β b.2) - ev (w y) (pt α β b.2) < 0 := by
    intro b l1 l2 d E Fb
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
    have c1 := mul_lt_mul_of_pos_left E (S k j y)
    have := Fb y
    rw [← hk, ← d] at this
    simp only [ev, pt] at *
    linarith
  have k1 := key b1 o1 (by linarith) d1 E1 F1
  have k2 := key b2 (by linarith) o4 d2 E2 F2
  have k0 : 0 ≤ ev (p i) (pt α β a2) + ev (q j) (pt α β a2) - ev (w y) (pt α β a2) := by
    have := fm_le q (pt α β a2) j
    rw [e2]; linarith
  have m1 := sub_pos.mpr o2
  have m2 := sub_pos.mpr o3
  have q0 := mul_nonneg (add_pos m1 m2).le k0
  have q1 := mul_neg_of_pos_of_neg m2 k1
  have q2 := mul_neg_of_pos_of_neg m1 k2
  simp only [ev_pt] at *
  nlinarith

/-- three arcs one after the other, each crossing first `W`, then `V` -/
lemma blk (S : Up K) {w : P × P} {z : Q × Q} {α β α' β' : ℝ} (lw : ∀ v, ev (K.1 w.1) v = ev (K.1 w.2) v → v = pt α β v.2)
    (lz : ∀ v, ev (K.2.1 z.1) v = ev (K.2.1 z.2) v → v = pt α' β' v.2) {a0 b0 a1 b1 a2 b2 : ℝ}
    (o1 : a0 < b0) (o2 : b0 < a1) (o3 : a1 < b1) (o4 : b1 < a2) (o5 : a2 < b2)
    (A0 : Tie K.1 w (GG K a0)) (A1 : Tie K.1 w (GG K a1)) (A2 : Tie K.1 w (GG K a2))
    (B0 : Tie K.2.1 z (GG K b0)) (B1 : Tie K.2.1 z (GG K b1)) (B2 : Tie K.2.1 z (GG K b2)) :
    ¬ (α * b0 + β < α' * b0 + β' ∧ α * b1 + β < α' * b1 + β') ∧ ¬ (α' * a1 + β' < α * a1 + β ∧ α' * a2 + β' < α * a2 + β) := by
  have La : ∀ {a}, Tie K.1 w (GG K a) → GG K a = pt α β a := fun h => lw _ (h.1.trans h.2.symm)
  have Lb : ∀ {b}, Tie K.2.1 z (GG K b) → GG K b = pt α' β' b := fun h => lz _ (h.1.trans h.2.symm)
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨_, y, f1⟩ := GG_on S a1
    have t0 := A0.1; have t1 := A1.1; have t2 := A2.1
    rw [La A0] at t0; rw [La A1] at t1 f1; rw [La A2] at t2
    exact no5 (b1 := GG K b0) (b2 := GG K b1) S o1 o2 o3 o4 t0 t1 t2 B0.1 B1.1 (by rw [Lb B0]; exact h0) (by rw [Lb B1]; exact h1) ⟨y, f1.ge⟩
      (GG_on S b0).1 (GG_on S b1).1
  · rintro ⟨h0, h1⟩
    obtain ⟨_, y, f1⟩ := GG_on S b1
    have t0 := B0.1; have t1 := B1.1; have t2 := B2.1
    rw [Lb B0] at t0; rw [Lb B1] at t1 f1; rw [Lb B2] at t2
    refine no5 (p := K.2.1) (q := K.1) (w := K.2.2) (b1 := GG K a1) (b2 := GG K a2) (fun j i x => by have := S i j x; linarith) o2 o3 o4 o5 t0 t1 t2 A1.1 A2.1
      (by rw [La A1]; exact h0) (by rw [La A2]; exact h1) ⟨y, ?_⟩ (fun y => ?_) fun y => ?_
    · unfold F at f1; linarith
    · have := (GG_on S a1).1 y; unfold F at this; linarith
    · have := (GG_on S a2).1 y; unfold F at this; linarith

/-- **a pair of walls serves at most five arcs** (`I` = the arcs; `lo`, `hi` their ends) -/
theorem five (S : Up K) {w : P × P} {z : Q × Q} (hw : (K.1 w.1).1 < (K.1 w.2).1) (hz : (K.2.1 z.1).1 < (K.2.1 z.2).1)
    (off : ∀ s, ¬ (ev (K.1 w.1) (GG K s) = ev (K.1 w.2) (GG K s) ∧ ev (K.2.1 z.1) (GG K s) = ev (K.2.1 z.2) (GG K s)))
    {I : Type} [DecidableEq I] (T : Finset I) (lo hi : I → ℝ) (dis : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → hi x < lo y ∨ hi y < lo x)
    (hT : ∀ x ∈ T, ∃ a b, lo x ≤ a ∧ a < b ∧ b ≤ hi x ∧ Tie K.1 w (GG K a) ∧ Tie K.2.1 z (GG K b)) : T.card ≤ 5 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨T', hT', c6⟩ := exists_subset_card_eq (show 6 ≤ T.card by omega)
  choose! a b la o hb A B using fun x (hx : x ∈ T') => hT x (hT' hx)
  have sep : ∀ x ∈ T', ∀ y ∈ T', a x < a y → b x < a y := fun x hx y hy l => by
    have hne : x ≠ y := fun h => by rw [h] at l; exact lt_irrefl _ l
    have := la x hx; have := la y hy; have := hb x hx; have := hb y hy; have := o x hx; have := o y hy
    rcases dis x (hT' hx) y (hT' hy) hne with h | h <;> linarith
  have inj : Set.InjOn a T' := fun x hx y hy e => by
    by_contra hne
    have := la x hx; have := la y hy; have := hb x hx; have := hb y hy; have := o x hx; have := o y hy
    rcases dis x (hT' hx) y (hT' hy) hne with h | h <;> linarith
  have ci : (T'.image a).card = 6 := by rw [card_image_of_injOn inj, c6]
  let r := (T'.image a).orderEmbOfFin ci
  have hr : ∀ n, ∃ x ∈ T', a x = r n := fun n => mem_image.mp (orderEmbOfFin_mem _ ci n)
  choose x xT xr using hr
  have o' : ∀ {m n : Fin 6}, m < n → b (x m) < a (x n) := fun {m n} h => sep _ (xT m) _ (xT n) (by rw [xr, xr]; exact r.strictMono h)
  have oo := fun n => o _ (xT n)
  obtain ⟨α, β, lw⟩ := line_of hw
  obtain ⟨α', β', lz⟩ := line_of hz
  have L := blk S lw lz (oo 0) (o' (show (0 : Fin 6) < 1 by decide)) (oo 1) (o' (show (1 : Fin 6) < 2 by decide)) (oo 2)
    (A _ (xT 0)) (A _ (xT 1)) (A _ (xT 2)) (B _ (xT 0)) (B _ (xT 1)) (B _ (xT 2))
  have R := blk S lw lz (oo 3) (o' (show (3 : Fin 6) < 4 by decide)) (oo 4) (o' (show (4 : Fin 6) < 5 by decide)) (oo 5)
    (A _ (xT 3)) (A _ (xT 4)) (A _ (xT 5)) (B _ (xT 3)) (B _ (xT 4)) (B _ (xT 5))
  -- the two lines do not meet on the curve
  have na : ∀ n, α * a (x n) + β ≠ α' * a (x n) + β' := fun n e => by
    have t := A _ (xT n)
    have g := lw _ (t.1.trans t.2.symm)
    refine off (a (x n)) ⟨t.1.trans t.2.symm, ?_⟩
    -- the point lies on the line of `z`
    have t' := B _ (xT n)
    have hD : (K.2.1 z.2).1 - (K.2.1 z.1).1 ≠ 0 := by linarith
    have two : ∀ m, ev (K.2.1 z.1) (pt α' β' (b (x m))) = ev (K.2.1 z.2) (pt α' β' (b (x m))) := fun m => by
      have t := B _ (xT m)
      have g := lz _ (t.1.trans t.2.symm)
      rw [show pt α' β' (b (x m)) = GG K (b (x m)) from g.symm]; exact t.1.trans t.2.symm
    have u0 := two 0; have u1 := two 1
    have ne : b (x 1) - b (x 0) ≠ 0 := by have := o' (show (0 : Fin 6) < 1 by decide); have := oo 1; linarith
    rw [g]
    show ev _ (pt α β (a (x n))) = ev _ (pt α β (a (x n)))
    have : pt α β (a (x n)) = pt α' β' (a (x n)) := Prod.ext e rfl
    rw [this]
    simp only [ev_pt] at *
    have k : ((K.2.1 z.1).1 * α' + (K.2.1 z.1).2.1) = ((K.2.1 z.2).1 * α' + (K.2.1 z.2).2.1) := by
      apply mul_right_cancel₀ ne; linarith
    rw [k] at u0 ⊢; linarith
  have nb : ∀ n, α * b (x n) + β ≠ α' * b (x n) + β' := fun n e => by
    have t := B _ (xT n)
    have g := lz _ (t.1.trans t.2.symm)
    refine off (b (x n)) ⟨?_, t.1.trans t.2.symm⟩
    have two : ∀ m, ev (K.1 w.1) (pt α β (a (x m))) = ev (K.1 w.2) (pt α β (a (x m))) := fun m => by
      have t := A _ (xT m)
      have g := lw _ (t.1.trans t.2.symm)
      rw [show pt α β (a (x m)) = GG K (a (x m)) from g.symm]; exact t.1.trans t.2.symm
    have u0 := two 0; have u1 := two 1
    have ne : a (x 1) - a (x 0) ≠ 0 := by have := o' (show (0 : Fin 6) < 1 by decide); have := oo 0; linarith
    rw [g]
    show ev _ (pt α' β' (b (x n))) = ev _ (pt α' β' (b (x n)))
    have : pt α' β' (b (x n)) = pt α β (b (x n)) := Prod.ext e.symm rfl
    rw [this]
    simp only [ev_pt] at *
    have k : ((K.1 w.1).1 * α + (K.1 w.1).2.1) = ((K.1 w.2).1 * α + (K.1 w.2).2.1) := by
      apply mul_right_cancel₀ ne; linarith
    rw [k] at u0 ⊢; linarith
  have s0 := oo 0; have s1 := oo 1; have s2 := oo 2; have s3 := oo 3; have s4 := oo 4; have s5 := oo 5
  have u0 := o' (show (0 : Fin 6) < 1 by decide); have u1 := o' (show (1 : Fin 6) < 2 by decide); have u2 := o' (show (2 : Fin 6) < 3 by decide)
  have u3 := o' (show (3 : Fin 6) < 4 by decide); have u4 := o' (show (4 : Fin 6) < 5 by decide)
  have wb : ∀ n, α * b (x n) + β ≤ α' * b (x n) + β' → α * b (x n) + β < α' * b (x n) + β' := fun n h => lt_of_le_of_ne h (nb n)
  have wa' : ∀ n, α' * a (x n) + β' ≤ α * a (x n) + β → α' * a (x n) + β' < α * a (x n) + β := fun n h => lt_of_le_of_ne h (na n).symm
  rcases le_total α α' with h | h <;> rcases le_total (α * b (x 2) + β) (α' * b (x 2) + β') with h' | h'
  · exact R.1 ⟨wb 3 (by nlinarith), wb 4 (by nlinarith)⟩
  · exact L.2 ⟨wa' 1 (by nlinarith), wa' 2 (by nlinarith)⟩
  · exact L.1 ⟨wb 0 (by nlinarith), wb 1 (by nlinarith)⟩
  · exact R.2 ⟨wa' 4 (by nlinarith), wa' 5 (by nlinarith)⟩

/-- an arc of one hub meets a wall at most twice, if one function alone is smallest in between -/
lemma twice (S : Up K) {x : X} {p : R → Aff} {w : R × R} (hw : (p w.1).1 < (p w.2).1) {i : R} {a b c d : ℝ} (o1 : a < b) (o2 : b < c) (o3 : c < d)
    (Sa : F K x (GG K a) = 0) (Sb : F K x (GG K b) = 0) (Sc : F K x (GG K c) = 0) (Sd : F K x (GG K d) = 0)
    (A : Tie p w (GG K a)) (C : Tie p w (GG K c)) (D : Tie p w (GG K d)) (hi : Alone p i (GG K b)) : False := by
  obtain ⟨α, β, l⟩ := line_of hw
  have L : ∀ {a}, Tie p w (GG K a) → GG K a = pt α β a := fun h => l _ (h.1.trans h.2.symm)
  have za := Sa; have zc := Sc; have zd := Sd
  rw [L A] at za; rw [L C] at zc; rw [L D] at zd
  have e1 := F_conc K x α β o1.le o2.le
  have e2 := F_conc K x α β o2.le o3.le
  rw [za, zc] at e1
  rw [zc, zd] at e2
  have z : F K x (pt α β b) = 0 := by
    apply le_antisymm
    · by_contra hh; push Not at hh
      have := mul_pos (sub_pos.mpr o3) hh; linarith
    · by_contra hh; push Not at hh
      have := mul_neg_of_pos_of_neg (sub_pos.mpr (o1.trans o2)) hh; linarith
  have g : GG K b = pt α β b := by
    have zb := Sb
    refine Prod.ext ?_ rfl
    show gam K b = α * b + β
    rcases lt_trichotomy (gam K b) (α * b + β) with h | h | h
    · have := F_strict S x (s := b) h
      unfold GG at zb; unfold pt at z; linarith
    · exact h
    · have := F_strict S x (s := b) h
      unfold GG at zb; unfold pt at z; linarith
  have T : ∀ k, ev (p k) (GG K a) = fm p (GG K a) → ev (p k) (GG K c) = fm p (GG K c) → ev (p k) (GG K b) = fm p (GG K b) := fun k h1 h2 => by
    refine le_antisymm ?_ (fm_le p _ k)
    have := fm_conc p α β o1.le o2.le
    rw [L A] at h1; rw [L C] at h2; rw [g]
    rw [← h1, ← h2] at this
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr (o1.trans o2))
    refine le_trans (le_of_eq ?_) this
    simp only [ev_pt]; ring
  have t1 := T w.1 A.1 C.1
  have t2 := T w.2 A.2 C.2
  have U : ∀ k, ev (p k) (GG K b) = fm p (GG K b) → k = i := fun k h => by
    by_contra hk
    have := hi k hk
    have := fm_le p (GG K b) i
    linarith
  have := (U _ t1).trans (U _ t2).symm
  rw [this] at hw; exact lt_irrefl _ hw

/-- no three of the functions are smallest at one point of the curve -/
def NoCorner (K : Plane P Q X) (p : R → Aff) : Prop := ∀ s, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
  ¬ (ev (p i) (GG K s) = fm p (GG K s) ∧ ev (p j) (GG K s) = fm p (GG K s) ∧ ev (p k) (GG K s) = fm p (GG K s))

/-- **the walls crossed on a stretch with `k + 1` different smallest functions: at least `k/2`** -/
lemma walls_on (S : Up K) {x : X} {p : R → Aff} (inj : Function.Injective fun i => (p i).1) (h3 : NoCorner K p)
    (k : ℕ) (H : ℕ → ℝ) (l : ℕ → R) (hH : ∀ n < k, H n < H (n + 1)) (hl : ∀ n < k, l n ≠ l (n + 1)) (hA : ∀ n ≤ k, Alone p (l n) (GG K (H n)))
    (hS : ∀ u, H 0 ≤ u → u ≤ H k → F K x (GG K u) = 0) :
    ∃ F : Finset (R × R), k ≤ 2 * F.card ∧ ∀ w ∈ F, Wall p w ∧ ∃ a, H 0 < a ∧ a < H k ∧ Tie p w (GG K a) := by
  classical
  have hw := fun n (hn : n < k) => cross inj (GG_cont K) h3 (hl n hn) (hH n hn) (hA n hn.le) (hA (n + 1) hn)
  have mono' : ∀ m n, m ≤ n → n ≤ k → H m ≤ H n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih => exact fun h => (ih (by omega)).trans (hH n (by omega)).le
  choose! s w s1 s2 s3 s4 using hw
  have sS : ∀ n < k, MThree.F K x (GG K (s n)) = 0 := fun n hn =>
    hS _ ((mono' 0 n (by omega) hn.le).trans (s1 n hn).le) ((s2 n hn).le.trans (mono' (n + 1) k hn le_rfl))
  refine ⟨(range k).image w, ?_, ?_⟩
  · have := card_le_mul_card_image (f := w) (range k) 2 fun v _ => by
      by_contra hc
      push Not at hc
      obtain ⟨T, hT, c3⟩ := exists_subset_card_eq (show 3 ≤ _ from hc)
      let r := T.orderEmbOfFin c3
      have hr : ∀ n, r n < k ∧ w (r n) = v := fun n => by
        have := mem_filter.mp (hT (orderEmbOfFin_mem T c3 n)); exact ⟨mem_range.mp this.1, this.2⟩
      have l01 : r 0 < r 1 := r.strictMono (by decide)
      have l12 : r 1 < r 2 := r.strictMono (by decide)
      obtain ⟨a0, b0⟩ := hr 0
      obtain ⟨a1, b1⟩ := hr 1
      obtain ⟨a2, b2⟩ := hr 2
      have q1 := s4 _ a0; have q2 := s4 _ a1; have q3 := s4 _ a2
      rw [b0] at q1; rw [b1] at q2; rw [b2] at q3
      exact twice S (b0 ▸ (s3 _ a0).1) (s2 _ a0) ((mono' (r 0 + 1) (r 1) l01 a1.le).trans_lt (s1 _ a1))
        ((s2 _ a1).trans ((mono' (r 1 + 1) (r 2) l12 a2.le).trans_lt (s1 _ a2)))
        (sS _ a0) (hS _ (mono' 0 _ (by omega) (by omega)) (mono' _ k (by omega) le_rfl)) (sS _ a1) (sS _ a2) q1 q2 q3 (hA _ a0)
    rwa [card_range] at this
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    have hn := mem_range.mp hn
    exact ⟨s3 n hn, s n, (mono' 0 n (by omega) hn.le).trans_lt (s1 n hn), (s2 n hn).trans_le (mono' (n + 1) k hn le_rfl), s4 n hn⟩

/-- general position -/
structure Gen (K : Plane P Q X) : Prop where
  ip : Function.Injective fun i => (K.1 i).1
  iq : Function.Injective fun i => (K.2.1 i).1
  fp : NoFour K.1
  fq : NoFour K.2.1
  cp : NoCorner K K.1
  cq : NoCorner K K.2.1
  /-- a wall line of `f` and one of `g` do not meet on the curve -/
  off : ∀ i i' j j', i ≠ i' → j ≠ j' → ∀ s, ¬ (ev (K.1 i) (GG K s) = ev (K.1 i') (GG K s) ∧ ev (K.2.1 j) (GG K s) = ev (K.2.1 j') (GG K s))
  /-- only finitely many heights belong to two hubs -/
  fin : {s | ∃ x y, x ≠ y ∧ F K x (GG K s) = 0 ∧ F K y (GG K s) = 0}.Finite

/-- a height at which one hub alone owns the curve, near a height that does not belong to `x` -/
lemma sep_pt (S : Up K) (G : Gen K) {x : X} {r u t : ℝ} (h1 : r < t) (h2 : t < u) (ht : F K x (GG K t) ≠ 0) :
    ∃ t' y, r < t' ∧ t' < u ∧ y ≠ x ∧ Str K y t' := by
  have lt : F K x (GG K t) < 0 := lt_of_le_of_ne ((GG_on S t).1 x) ht
  have o : IsOpen {s | F K x (GG K s) < 0 ∧ r < s ∧ s < u} := by
    refine (isOpen_lt (F_cont K x) continuous_const).inter ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const))
  have inf : {s | F K x (GG K s) < 0 ∧ r < s ∧ s < u}.Infinite := infinite_of_mem_nhds t (o.mem_nhds ⟨lt, h1, h2⟩)
  obtain ⟨t', ⟨a, b, c⟩, hn⟩ := (inf.diff G.fin).nonempty
  obtain ⟨g1, y, g2⟩ := GG_on S t'
  refine ⟨t', y, b, c, fun h => by rw [h] at g2; linarith, g2, fun z hz => lt_of_le_of_ne (g1 z) fun h => hn ⟨z, y, hz, h, g2⟩⟩

/-- heights in the same arc: the hub `x` owns the curve all the way between them -/
def Own (K : Plane P Q X) (x : X) (r u : ℝ) : Prop := ∀ t, min r u ≤ t → t ≤ max r u → F K x (GG K t) = 0

/-- **Lemma A**: heights in different arcs, each strictly owned: at most `2|X|` -/
theorem arcs_le (S : Up K) (G : Gen K) (T : Finset ℝ) (x : ℝ → X) (hx : ∀ s ∈ T, Str K (x s) s)
    (dif : ∀ s ∈ T, ∀ u ∈ T, s < u → x s = x u → ∃ t, s < t ∧ t < u ∧ F K (x s) (GG K t) ≠ 0) : T.card ≤ 2 * Fintype.card X := by
  classical
  -- after `s`, before or at the next height of `T`, comes a height of another hub
  have nx : ∀ s ∈ T, (∃ u ∈ T, s < u) → ∃ t y, s < t ∧ y ≠ x s ∧ Str K y t ∧ (∀ u ∈ T, s < u → t ≤ u) ∧ ∀ u ∈ T, s < u → t = u → y = x u := by
    intro s hs ⟨u0, hu0, l0⟩
    obtain ⟨u, hu, hmin⟩ := (T.filter fun u => s < u).exists_min_image id ⟨u0, mem_filter.mpr ⟨hu0, l0⟩⟩
    obtain ⟨uT, su⟩ := mem_filter.mp hu
    have hmin : ∀ v ∈ T, s < v → u ≤ v := fun v hv l => hmin v (mem_filter.mpr ⟨hv, l⟩)
    by_cases h : x s = x u
    · obtain ⟨t, t1, t2, t3⟩ := dif s hs u uT su h
      obtain ⟨t', y, a, b, c, d⟩ := sep_pt S G t1 t2 t3
      exact ⟨t', y, a, c, d, fun v hv l => b.le.trans (hmin v hv l), fun v hv l e => absurd (hmin v hv l) (not_le.mpr (e ▸ b))⟩
    · refine ⟨u, x u, su, fun h' => h h'.symm, hx u uT, hmin, fun v hv l e => by rw [e]⟩
  choose! t y t1 t2 t3 t4 t5 using nx
  let L := T.filter fun s => ∀ u ∈ T, s < u → x u ≠ x s
  let N := T.filter fun s => ∃ u ∈ T, s < u ∧ x u = x s
  have cT : T.card ≤ L.card + N.card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun s hs => ?_
      by_cases h : ∃ u ∈ T, s < u ∧ x u = x s
      · exact mem_union_right _ (mem_filter.mpr ⟨hs, h⟩)
      · push Not at h; exact mem_union_left _ (mem_filter.mpr ⟨hs, h⟩)
    · refine disjoint_left.mpr fun s h h' => ?_
      obtain ⟨u, a, b, c⟩ := (mem_filter.mp h').2
      exact (mem_filter.mp h).2 u a b c
  have cL : L.card ≤ Fintype.card X := by
    rw [← card_univ]
    refine card_le_card_of_injOn x (fun _ _ => mem_coe.mpr (mem_univ _)) fun s hs u hu e => ?_
    obtain ⟨a, b⟩ := mem_filter.mp hs
    obtain ⟨a', b'⟩ := mem_filter.mp hu
    rcases lt_trichotomy s u with h | h | h
    · exact absurd e.symm (b u a' h)
    · exact h
    · exact absurd e (b' s a h)
  have cN : N.card ≤ Fintype.card X := by
    rw [← card_univ]
    refine card_le_card_of_injOn y (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    -- the hub that comes after `s` did not occur before `s`
    have fresh : ∀ s ∈ N, ∀ r < s, ¬ Str K (y s) r := fun s hs r hr hR => by
      obtain ⟨a, u, uT, su, e⟩ := mem_filter.mp hs
      have ex : ∃ u ∈ T, s < u := ⟨u, uT, su⟩
      have tu := t4 s a ex u uT su
      have : t s < u := lt_of_le_of_ne tu fun h => t2 s a ex ((t5 s a ex u uT su h).trans e)
      exact no_abab S (t2 s a ex) hr (t1 s a ex) this hR (hx s a) (t3 s a ex) (e ▸ hx u uT)
    have main : ∀ s ∈ N, ∀ u ∈ N, s < u → y s ≠ y u := fun s hs u hu l e => by
      obtain ⟨a, v, vT, sv, _⟩ := mem_filter.mp hs
      obtain ⟨a', v', vT', sv', _⟩ := mem_filter.mp hu
      have ex : ∃ u ∈ T, s < u := ⟨v, vT, sv⟩
      have tu := t4 s a ex u a' l
      rcases tu.eq_or_lt with h | h
      · exact t2 u a' ⟨v', vT', sv'⟩ (e.symm.trans (t5 s a ex u a' l h))
      · exact fresh u hu _ h (e ▸ t3 s a ex)
    intro s hs u hu e
    rcases lt_trichotomy s u with h | h | h
    · exact absurd e (main s hs u hu h)
    · exact h
    · exact absurd e.symm (main u hu s hs h)
  omega
end Shapes.MThree
#print axioms Shapes.MThree.arcs_le
#print axioms Shapes.MThree.five
