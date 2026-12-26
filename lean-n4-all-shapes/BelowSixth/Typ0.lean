import BelowSixth.Lab

/-!
# P707, section 6: the table of one tetrahedron
`TK`: type of a tetrahedron (sides 0 ring, 1 negative, 2 positive seen from inside; faces 0 glued or entry, 1, 2 fan triangle).
`tyObj`: the type as an object of the sign model.  `tchk`: a certificate that only the listed sign words are possible.
`ty_core`: this holds for real tetrahedra.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop}

theorem badPart_swap {A : Finset (Finset V5)} : BadPart X C p q A ↔ BadPart X C q p A := by
  have key : ∀ p q : V5, BadPart X C p q A → BadPart X C q p A := by
    rintro p q ⟨h1, h2, h3, h4, T, B, ⟨u1, u2, u3, u4⟩, h5⟩
    refine ⟨by rwa [ball_comm], h2, h3, h4, T, B, ⟨u1, by rwa [Finset.insert_comm], u3.symm, fun hB hq hp => ?_⟩, h5⟩
    obtain ⟨S, hS, a, ha, hs, hf⟩ := u4 hB hp hq
    exact ⟨S, hS, a, ha, by rwa [erase_right_comm], hf.symm⟩
  exact ⟨key p q, key q p⟩

structure TK where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  ac : Bool
  bd : Bool
  g0 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ

/-- signs of the five faces of `p q + triangle`: opposite `p`, `q`, the three corners; `n0 n1 n2`: the side opposite is negative -/
def kindL (isP n0 n1 n2 : Bool) : List Bool :=
  [cond isP (!n0 && !n1 && !n2) ((!n0 && !n1 && !n2) || (n0 && n1 && n2)),
   cond isP ((!n0 && !n1 && !n2) || (n0 && n1 && n2)) (!n0 && !n1 && !n2), !n0, !n1, !n2]

def is1 (e : ℕ) : Bool := Nat.beq e 1
def z (e : ℕ) : Bool := Nat.beq e 0

def tyObj (t : TK) : Obj where
  n := 4
  tets := [[0, 1, 2, 3]]
  tris := cond (z t.g0) [] [(false, [0, 1, 2], some (kindL false (is1 t.e1) (!t.ac) (is1 t.e0)))] ++
    (cond (z t.g1) [] [(false, [0, 2, 3], some (kindL false (is1 t.e2) (is1 t.e3) t.ac))] ++
    (cond (z t.g2) [] [(true, [0, 1, 3], some (kindL true (!t.bd) (is1 t.e3) (is1 t.e0)))] ++
    cond (z t.g3) [] [(true, [1, 2, 3], some (kindL true (is1 t.e2) t.bd (is1 t.e1)))]))
  surf := cond (Nat.beq t.g0 2) [(false, [0, 1, 2])] [] ++ (cond (Nat.beq t.g1 2) [(false, [0, 2, 3])] [] ++
    (cond (Nat.beq t.g2 2) [(true, [0, 1, 3])] [] ++ cond (Nat.beq t.g3 2) [(true, [1, 2, 3])] []))
  ring := cond (z t.e0) [(0, 1)] [] ++ (cond (z t.e3) [(0, 3)] [] ++ (cond (z t.e1) [(1, 2)] [] ++ cond (z t.e2) [(2, 3)] []))
  sides := [(0, 1, is1 t.e0), (1, 2, is1 t.e1), (2, 3, is1 t.e2), (0, 3, !is1 t.e3), (0, 2, t.ac), (1, 3, !t.bd)]

/-- the two literals "the signs at the face `tr` are not `s = 2 A + B`" -/
def exF (g : ℕ) (tr : List ℕ) (s : ℕ) : List Lit :=
  cond (z g) [(msk (0 :: sh tr), !Nat.beq (Nat.div s 2) 1), (msk (1 :: sh tr), Nat.beq (Nat.mod s 2) 1)] []

/-- digit `i` of a sign word (base 4, one digit for each face) -/
def dg (w i : ℕ) : ℕ := Nat.mod (Nat.div w (Nat.pow 4 i)) 4

def tyEx (t : TK) (w : ℕ) : List Lit :=
  exF t.g0 [0, 1, 2] (dg w 0) ++ (exF t.g1 [0, 2, 3] (dg w 1) ++ (exF t.g2 [0, 1, 3] (dg w 2) ++ exF t.g3 [1, 2, 3] (dg w 3)))

/-- bit `i` of `m` -/
def bt (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

/-- a word belongs to the type: digit 0 at the border faces -/
def okW (t : TK) (m w : ℕ) : Bool :=
  Nat.blt w 256 && bt m w && (z t.g0 || z (dg w 0)) && (z t.g1 || z (dg w 1)) && (z t.g2 || z (dg w 2)) && (z t.g3 || z (dg w 3))

/-- certificate for a type: `ws` = possible words, `m` = their bit mask -/
def tchk (t : TK) (ws : List ℕ) (k : Cert) (xs : List (List ℕ × ℕ)) (m : ℕ) : Bool :=
  okObj (tyObj t) && ws.all (okW t m) && certOk (mkCtx (tyObj t)) k (ws.map (tyEx t)) xs

/-! ## Type of a label -/

def tcd (l : ℕ) : ℕ := cond (Nat.beq l 0) 0 (cond (Nat.beq l 1 || Nat.beq l 4) 2 1)
def tcf (f : ℕ) : ℕ := cond (Nat.beq f 1) 1 (cond (Nat.beq f 2) 2 0)
def tkOf (L : NL) : TK := ⟨tcd L.l0, tcd L.l1, tcd L.l2, tcd L.l3, L.ac, L.bd, tcf L.f0, tcf L.f1, tcf L.f2, tcf L.f3⟩
def wdOf (L : NL) : ℕ := Nat.add L.s0 (Nat.add (Nat.mul 4 L.s1) (Nat.add (Nat.mul 16 L.s2) (Nat.mul 64 L.s3)))
def keyT (t : TK) : ℕ :=
  (fun k => Nat.add (Nat.mul 3 (Nat.add (Nat.mul 3 (Nat.add (Nat.mul 3 (Nat.add (Nat.mul 3 k) t.g0)) t.g1)) t.g2)) t.g3)
    (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 3 (Nat.add (Nat.mul 3 (Nat.add (Nat.mul 3 t.e0) t.e1)) t.e2)) t.e3)) (b2n t.ac))) (b2n t.bd))

/-! ## The real tetrahedron -/

/-- names 0, 1, 2, 3 -/
def phi (a b c d : V5) : ℕ → V5
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

lemma pos4 {w x y v u : V5} (h : ({w, x, y, v} : Finset V5).card = 4) :
    Pos C {w, x, y, v} u ↔ 0 < d5 w x y v u * D (C w) (C x) (C y) (C v) := by
  rw [pos_iff h, lam_eq h (inj4 h) img4]; rfl

lemma ww {ω r s : ℝ} (hw : ω * ω = 1) (h : 0 < ω * r) : 0 < r * s ↔ 0 < ω * s := by
  have : r * s = (ω * r) * (ω * s) := by linear_combination (- (r * s)) * hw
  rw [this]; exact mul_pos_iff_of_pos_left h
lemma ww' {ω r s : ℝ} (hw : ω * ω = 1) (h : ω * r < 0) : 0 < r * s ↔ ω * s < 0 := by
  have : r * s = (- (ω * r)) * (- (ω * s)) := by linear_combination (- (r * s)) * hw
  rw [this, mul_pos_iff_of_pos_left (neg_pos.mpr h), neg_pos]

section
variable (hX : Config X) (hpq : p ≠ q) (hw : ω * ω = 1) (hF : Fm ω X p q a b c d)
include hX hpq hF

lemma phi_fr : Fr X (nam p q (phi a b c d)) (4 + 2) := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX hF.ball hF.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne hF.card
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  have nd : [p, q, a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    exact ⟨⟨hpq, hpS⟩, hqS, ⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, by simp⟩
  have e : ∀ i, ∀ hi : i < 6, nam p q (phi a b c d) i = [p, q, a, b, c, d][i]'hi := by
    intro i hi; interval_cases i <;> rfl
  constructor
  · intro i hi
    rw [e i hi]
    have m := List.getElem_mem (l := [p, q, a, b, c, d]) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m | m <;> rw [m]
    exacts [hp, hq, sX (by simp), sX (by simp), sX (by simp), sX (by simp)]
  · intro i hi j hj h
    rw [e i hi, e j hj] at h
    exact (List.Nodup.getElem_inj_iff nd).mp h

lemma pq4 {x y : V5} (hx : x ∈ ({a, b, c, d} : Finset V5)) (hy : y ∈ ({a, b, c, d} : Finset V5)) (hxy : x ≠ y) : ({p, q, x, y} : Finset V5).card = 4 := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX hF.ball hF.card
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using hxy
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hqS (h ▸ hx), fun h => hqS (h ▸ hy)⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hpq, fun h => hpS (h ▸ hx), fun h => hpS (h ▸ hy)⟩

include hw
/-- signs of the six sides, from both sides: `S x y` = `ω det (p,q,x,y)` -/
lemma side_signs :
    ((Pos C {p, q, a, b} c ↔ 0 < ω * D (C p) (C q) (C a) (C b)) ∧ (Pos C {p, q, a, b} d ↔ 0 < ω * D (C p) (C q) (C a) (C b))) ∧
    ((Pos C {p, q, b, c} d ↔ 0 < ω * D (C p) (C q) (C b) (C c)) ∧ (Pos C {p, q, b, c} a ↔ 0 < ω * D (C p) (C q) (C b) (C c))) ∧
    ((Pos C {p, q, c, d} a ↔ 0 < ω * D (C p) (C q) (C c) (C d)) ∧ (Pos C {p, q, c, d} b ↔ 0 < ω * D (C p) (C q) (C c) (C d))) ∧
    ((Pos C {p, q, a, d} b ↔ ω * D (C p) (C q) (C a) (C d) < 0) ∧ (Pos C {p, q, a, d} c ↔ ω * D (C p) (C q) (C a) (C d) < 0)) ∧
    ((Pos C {p, q, a, c} b ↔ ω * D (C p) (C q) (C a) (C c) < 0) ∧ (Pos C {p, q, a, c} d ↔ 0 < ω * D (C p) (C q) (C a) (C c))) ∧
    ((Pos C {p, q, b, d} a ↔ 0 < ω * D (C p) (C q) (C b) (C d)) ∧ (Pos C {p, q, b, d} c ↔ ω * D (C p) (C q) (C b) (C d) < 0)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne hF.card
  have k := fun {x y : V5} hx hy hxy => pq4 (x := x) (y := y) hX hpq hF hx hy hxy
  rw [pos4 (k (by simp) (by simp) n1), pos4 (k (by simp) (by simp) n1), pos4 (k (by simp) (by simp) n4), pos4 (k (by simp) (by simp) n4),
    pos4 (k (by simp) (by simp) n6), pos4 (k (by simp) (by simp) n6), pos4 (k (by simp) (by simp) n3), pos4 (k (by simp) (by simp) n3),
    pos4 (k (by simp) (by simp) n2), pos4 (k (by simp) (by simp) n2), pos4 (k (by simp) (by simp) n5), pos4 (k (by simp) (by simp) n5)]
  have h1 := hF.abc; have h2 := hF.abd; have h3 := hF.acd; have h4 := hF.bcd
  refine ⟨⟨ww hw h1, ww hw h2⟩, ⟨ww hw h4, ww hw ?_⟩, ⟨ww hw ?_, ww hw ?_⟩, ⟨ww' hw ?_, ww' hw ?_⟩, ⟨ww' hw ?_, ww hw h3⟩, ⟨ww hw ?_, ww' hw ?_⟩⟩
  · rw [d5_sw4, d5_sw3]; linarith
  · rw [d5_sw4, d5_sw3]; linarith
  · rw [d5_sw4, d5_sw3]; linarith
  · rw [d5_sw4]; linarith
  · rw [d5_sw4]; linarith
  · rw [d5_sw4]; linarith
  · rw [d5_sw4, d5_sw3]; linarith
  · rw [d5_sw4]; linarith

/-- signs of the faces `p + xyz` and `q + xyz`, `x y z` in circular order -/
lemma face_signs {x y z : V5} (h : 0 < ω * d5 p q x y z) (hp : ({p, x, y, z} : Finset V5).card = 4) (hq : ({q, x, y, z} : Finset V5).card = 4) :
    (Pos C {p, x, y, z} q ↔ ω * D (C p) (C x) (C y) (C z) < 0) ∧ (Pos C {q, x, y, z} p ↔ 0 < ω * D (C q) (C x) (C y) (C z)) := by
  rw [pos4 hp, pos4 hq]
  exact ⟨ww' hw (by rw [d5_sw4, d5_sw3, d5_sw2]; linarith), ww hw (by rw [d5_front]; exact h)⟩

end

/-- clean fan triangle: signs of the five faces from the signs of the three sides; `e, r`: the triangle is in the fan at `(e,r)` -/
lemma clean_signs {e r x y v : V5} (hc : Clean X C e {r, x, y, v}) (h5 : ({e, r, x, y, v} : Finset V5).card = 5) {n0 n1 n2 : Bool}
    (h0 : x ∈ posSet C {e, r, x, y, v} ↔ n0 = false) (h1 : y ∈ posSet C {e, r, x, y, v} ↔ n1 = false) (h2 : v ∈ posSet C {e, r, x, y, v} ↔ n2 = false)
    (hm : b2n n0 + (b2n n1 + b2n n2) ≠ 1) :
    (e ∈ posSet C {e, r, x, y, v} ↔ (!n0 && !n1 && !n2) = true) ∧ (r ∈ posSet C {e, r, x, y, v} ↔ ((!n0 && !n1 && !n2) || (n0 && n1 && n2)) = true) := by
  have hn : e ≠ r ∧ e ≠ x ∧ e ≠ y ∧ e ≠ v ∧ r ≠ x ∧ r ≠ y ∧ r ≠ v ∧ x ≠ y ∧ x ≠ v ∧ y ≠ v := by
    have e5 : ({e, r, x, y, v} : Finset V5) = [e, r, x, y, v].toFinset := by simp
    rw [e5] at h5
    have : [e, r, x, y, v].Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp h5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at this
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10, _⟩ := this
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hn
  rcases hc with h | ⟨w, hw, h, _⟩
  · unfold Pat5 at h; rw [h] at h0 h1 h2 ⊢
    simp only [mem_insert, mem_singleton, true_or, or_true, true_iff] at h0 h1 h2 ⊢
    simp [h0, h1, h2]
  · unfold Pat1 at h; rw [h] at h0 h1 h2 ⊢
    simp only [mem_singleton] at h0 h1 h2 ⊢
    simp only [mem_insert, mem_singleton] at hw
    have sy : ∀ {u v : V5}, u ≠ v → (u = v ↔ False) := fun h => iff_false_intro h
    rcases hw with rfl | rfl | rfl | rfl
    · simp only [sy m1, sy m5.symm, sy m6.symm, sy m7.symm, false_iff, true_iff] at h0 h1 h2 ⊢
      revert h0 h1 h2 hm; cases n0 <;> cases n1 <;> cases n2 <;> simp [b2n]
    · simp only [sy m2, sy m5, sy m8.symm, sy m9.symm, false_iff, true_iff] at h0 h1 h2 ⊢
      revert h0 h1 h2 hm; cases n0 <;> cases n1 <;> cases n2 <;> simp [b2n]
    · simp only [sy m3, sy m6, sy m8, sy m10.symm, false_iff, true_iff] at h0 h1 h2 ⊢
      revert h0 h1 h2 hm; cases n0 <;> cases n1 <;> cases n2 <;> simp [b2n]
    · simp only [sy m4, sy m7, sy m9, sy m10, false_iff, true_iff] at h0 h1 h2 ⊢
      revert h0 h1 h2 hm; cases n0 <;> cases n1 <;> cases n2 <;> simp [b2n]

end Shapes.P707
