import Priced.MainP
import BelowSixth.Cov

/-!
# P881, (H): the finite checks for labels, as Booleans, and why they are enough
`chkW`: every label of a good tetrahedron is in the list of forms.  `freeE`, `freeR`, `oneT`: free tetrahedra and a single tetrahedron.
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

/-! ## Good tetrahedra -/

def dgl (L : NL) : ℤ := ((glu (vw L)).length : ℤ)
def eOf (K : ℕ) (en : Bool) (L : NL) : ℤ := cond en (K - K * dgl L) (- (K * dgl L))

def hitW (w : IW) (K : ℕ) (T : Tr (List Shp)) (en : Bool) (L : NL) (b : ℕ) : Bool :=
  (T.get [] (Nat.succ (hk (vw L)))).any fun sh => decide (sh.v = vw L) && decide (wNP w L + eOf K en L = (sh.g.wp : ℤ) - sh.g.wm) &&
    sh.g.insts.any fun i => Nat.beq i.1 b && eqL (i.2.map Prod.fst) (cbs L)

lemma hitW_ok {w : IW} {K : ℕ} {T : Tr (List Shp)} {en : Bool} {b : ℕ} {L : NL} (h : hitW w K T en L b = true) : Hit w (eOf K en L) T.flat L b := by
  obtain ⟨sh, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
  obtain ⟨⟨h2, h3⟩, i, h4, h5, h6⟩ := h2
  exact ⟨sh, Tr.get_flat h1, h2, h3, i, h4, Nat.eq_of_beq_eq_true h5, eqL_iff h6⟩

/-- the label need not be in the list: no root with exactly one glued face -/
def skip (en : Bool) (L : NL) : Bool := !en && !Nat.beq (glu (vw L)).length 1

def chk (w : IW) (K : ℕ) (T : Tr (List Shp)) (en : Bool) (l0 l1 : ℕ) : Bool :=
  r5.all fun l2 => r5.all fun l3 => [false, true].all fun ac => [false, true].all fun bd => (cond en [0] r4).all fun f0 =>
    !(okF f0 (sq l0) (sq l1) (isP l0) (isP l1) (!ac, neQ l0, neQ l1)) || r4.all fun f1 =>
    !(okF f1 (sq l2) (sq l3) (isP l2) (isP l3) (ac, neQ l2, neQ l3)) || r4.all fun f2 =>
    !(okF f2 (sp l3) (sp l0) (isQ l3) (isQ l0) (!bd, neP l3, neP l0)) || r4.all fun f3 =>
    !(okF f3 (sp l1) (sp l2) (isQ l1) (isQ l2) (bd, neP l1, neP l2)) || (skip en ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, 0, 0, 0, 0⟩ ||
      (sls f0).all fun s0 => (sls f1).all fun s1 => (sls f2).all fun s2 => (sls f3).all fun s3 =>
        !(tyOK ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) ||
          hitW w K T en ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩ (cond en (bas ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) 0))

theorem chk_use {w : IW} {K : ℕ} {T : Tr (List Shp)} {en : Bool} {L : NL} (h : chk w K T en L.l0 L.l1 = true) (ok : okL L = true) (ty : tyOK L = true) (nr : Nrm L)
    (h0 : cond en (L.f0 = 0) (L.f0 ≠ 0)) (h1 : L.f1 ≠ 0) (h2 : L.f2 ≠ 0) (h3 : L.f3 ≠ 0) (hs : en = true ∨ (glu (vw L)).length = 1) :
    Hit w (eOf K en L) T.flat L (cond en (bas L) 0) := by
  obtain ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩ := L
  simp only [okL, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩, k0⟩, k1⟩, k2⟩, k3⟩ := ok
  obtain ⟨n0, n1, n2, n3⟩ := nr
  dsimp only at *
  have m0 : f0 ∈ cond en [0] r4 := by
    cases en with
    | true => simpa using h0
    | false => exact mem_r4 (f_le k0) h0
  have h := all_useB (all_useB (all_use (all_use h (mem_r5 a2)) (mem_r5 a3)) ac) bd
  have h := or_use (all_use h m0) k0
  have h := or_use (all_use h (mem_r4 (f_le k1) h1)) k1
  have h := or_use (all_use h (mem_r4 (f_le k2) h2)) k2
  have h := or_use (all_use h (mem_r4 (f_le k3) h3)) k3
  rw [Bool.or_eq_true] at h
  have hsk : skip en ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, 0, 0, 0, 0⟩ ≠ true := by
    unfold skip
    rcases hs with rfl | e
    · simp
    · have : (glu (vw ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, 0, 0, 0, 0⟩)).length = 1 := e
      rw [this]; simp
  have h := h.resolve_left hsk
  have h := all_use (all_use (all_use (all_use h (mem_sls b0 n0)) (mem_sls b1 n1)) (mem_sls b2 n2)) (mem_sls b3 n3)
  exact hitW_ok (or_use h ty)

/-! ## Free tetrahedra -/

/-- lower bound for a border face -/
def gB (w : IW) (s1 s2 : Bool) (t : Bool × Bool × Bool) (i : ℕ) : ℤ := min (bval w 1 s1 s2 t i) (bval w 2 s1 s2 t i)
/-- lower bound for what hangs behind a glued face: `u` = is it possible, `c` = its state, for the four signs -/
def gS (K : ℕ) (MN : List ℕ) (c : ℕ → ℕ) : ℤ :=
  min (min ((nth 0 MN (c 0) : ℕ) : ℤ) (nth 0 MN (c 1) : ℕ)) (min ((nth 0 MN (c 2) : ℕ) : ℤ) (nth 0 MN (c 3) : ℕ)) - K
def big : ℤ := 1000000000000
def gG (K : ℕ) (MN : List ℕ) (u1 u2 : Bool) (c1 c2 : ℕ → ℕ) : ℤ := min (cond u1 (gS K MN c1) big) (cond u2 (gS K MN c2) big)

section
variable (w : IW) (N K : ℕ) (MN : List ℕ) (l0 l1 l2 l3 : ℕ) (ac bd : Bool)
def B0 : ℤ := gB w (sq l0) (sq l1) (!ac, neQ l0, neQ l1) (nz l0 + nz l1)
def B1 : ℤ := gB w (sq l2) (sq l3) (ac, neQ l2, neQ l3) (nz l2 + nz l3)
def B2 : ℤ := gB w (sp l3) (sp l0) (!bd, neP l3, neP l0) (nz l3 + nz l0)
def B3 : ℤ := gB w (sp l1) (sp l2) (bd, neP l1, neP l2) (nz l1 + nz l2)
def G0 : ℤ := gG K MN (isP l0) (isP l1) (fun s => cbQ l0 l1 s (!ac)) (fun s => cbQ l1 l0 s (!ac))
def G1 : ℤ := gG K MN (isP l2) (isP l3) (fun s => cbQ l2 l3 s ac) (fun s => cbQ l3 l2 s ac)
def G2 : ℤ := gG K MN (isQ l3) (isQ l0) (fun s => cbP l3 l0 s (!bd)) (fun s => cbP l0 l3 s (!bd))
def G3 : ℤ := gG K MN (isQ l1) (isQ l2) (fun s => cbP l1 l2 s bd) (fun s => cbP l2 l1 s bd)

/-- three faces with values at least `a b c`, and one unit more or one face with the value `OM` -/
def x3 (a b c : ℤ) : ℤ := a + b + c + min (N : ℤ) (min (w.OM - a) (min (w.OM - b) (w.OM - c)))

/-- free tetrahedron with entry: the state `b` has an entry without events that is cheap enough -/
def freeE1 (T : ℕ → Row) (Z : List ℕ) (s0 : ℕ) : Bool :=
  (fun b => dom (T b) 0 (nth 0 Z b) 0 && decide (((nth 0 Z b : ℕ) : ℤ) ≤
    x3 w N (min (B1 w l2 l3 ac) (G1 K MN l2 l3 ac)) (min (B2 w l0 l3 bd) (G2 K MN l0 l3 bd)) (min (B3 w l1 l2 bd) (G3 K MN l1 l2 bd)) + K))
      (bas ⟨l0, l1, l2, l3, ac, bd, 0, 0, 0, 0, s0, 0, 0, 0⟩)

/-- free tetrahedron as root with one glued face -/
def freeR1 : Bool :=
  decide (w.c0 ≤ G0 K MN l0 l1 ac + x3 w N (B1 w l2 l3 ac) (B2 w l0 l3 bd) (B3 w l1 l2 bd)) &&
  decide (w.c0 ≤ G1 K MN l2 l3 ac + x3 w N (B0 w l0 l1 ac) (B2 w l0 l3 bd) (B3 w l1 l2 bd)) &&
  decide (w.c0 ≤ G2 K MN l0 l3 bd + x3 w N (B0 w l0 l1 ac) (B1 w l2 l3 ac) (B3 w l1 l2 bd)) &&
  decide (w.c0 ≤ G3 K MN l1 l2 bd + x3 w N (B0 w l0 l1 ac) (B1 w l2 l3 ac) (B2 w l0 l3 bd))
/-- a single tetrahedron -/
def oneT1 : Bool := decide (w.c0 ≤ B0 w l0 l1 ac + B1 w l2 l3 ac + B2 w l0 l3 bd + B3 w l1 l2 bd)
end

def freeE (w : IW) (N K : ℕ) (MN : List ℕ) (T : ℕ → Row) (Z : List ℕ) : Bool :=
  [1, 2].all fun l0 => r5.all fun l1 => r5.all fun l2 => r5.all fun l3 => [false, true].all fun ac => [false, true].all fun bd =>
    [0, 1, 2, 3].all fun s0 => freeE1 w N K MN l0 l1 l2 l3 ac bd T Z s0
def freeR (w : IW) (N K : ℕ) (MN : List ℕ) : Bool :=
  r5.all fun l0 => r5.all fun l1 => r5.all fun l2 => r5.all fun l3 => [false, true].all fun ac => [false, true].all fun bd =>
    freeR1 w N K MN l0 l1 l2 l3 ac bd && oneT1 w l0 l1 l2 l3 ac bd

lemma gB_le {w : IW} {n : ℕ} {s1 s2 : Bool} {t : Bool × Bool × Bool} {i : ℕ} (h : n = 1 ∨ n = 2) : gB w s1 s2 t i ≤ bval w n s1 s2 t i := by
  rcases h with rfl | rfl
  exacts [min_le_left _ _, min_le_right _ _]

lemma gS_le {K : ℕ} {MN : List ℕ} {c : ℕ → ℕ} {s : ℕ} (h : s ≤ 3) {x : ℤ} (hx : ((nth 0 MN (c s) : ℕ) : ℤ) ≤ x + K) : gS K MN c ≤ x := by
  unfold gS
  have : min (min ((nth 0 MN (c 0) : ℕ) : ℤ) (nth 0 MN (c 1) : ℕ)) (min ((nth 0 MN (c 2) : ℕ) : ℤ) (nth 0 MN (c 3) : ℕ)) ≤ ((nth 0 MN (c s) : ℕ) : ℤ) := by
    interval_cases s <;> omega
  omega

lemma gG_le {K : ℕ} {MN : List ℕ} {u1 u2 : Bool} {c1 c2 : ℕ → ℕ} {n s : ℕ} (hs : s ≤ 3) (hn : n = 3 ∨ n = 4) (h3 : n = 3 → u1 = true) (h4 : n = 4 → u2 = true) {x : ℤ}
    (hx : ((nth 0 MN (cond (Nat.beq n 3) (c1 s) (c2 s)) : ℕ) : ℤ) ≤ x + K) : gG K MN u1 u2 c1 c2 ≤ x := by
  unfold gG
  rcases hn with rfl | rfl
  · rw [h3 rfl]; exact (min_le_left _ _).trans (gS_le hs hx)
  · rw [h4 rfl]; exact (min_le_right _ _).trans (gS_le (c := c2) hs hx)

lemma x3_le {w : IW} {N : ℕ} {a b c x y z e : ℤ} (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z) (he : 0 ≤ e)
    (h : (N : ℤ) ≤ e ∨ x = w.OM ∨ y = w.OM ∨ z = w.OM) : x3 w N a b c ≤ x + y + z + e := by
  unfold x3
  have m1 := min_le_left (N : ℤ) (min (w.OM - a) (min (w.OM - b) (w.OM - c)))
  have m2 := min_le_right (N : ℤ) (min (w.OM - a) (min (w.OM - b) (w.OM - c)))
  have m3 := min_le_left (w.OM - a) (min (w.OM - b) (w.OM - c))
  have m4 := min_le_right (w.OM - a) (min (w.OM - b) (w.OM - c))
  have m5 := min_le_left (w.OM - b) (w.OM - c)
  have m6 := min_le_right (w.OM - b) (w.OM - c)
  rcases h with h | h | h | h <;> linarith

variable {w : IW} {N K : ℕ} {MN Z : List ℕ} {T : ℕ → Row} {L : NL} {x : ℕ → ℤ} {e : ℤ}

/-- border and glued values of the four faces -/
lemma fv_vals (ow : OkW L) (fv : FV w N K MN L x e) :
    ((brF L 0 → B0 w L.l0 L.l1 L.ac ≤ x 0) ∧ (3 ≤ L.f0 → L.f0 ≤ 4 → G0 K MN L.l0 L.l1 L.ac ≤ x 0)) ∧
    ((brF L 1 → B1 w L.l2 L.l3 L.ac ≤ x 1) ∧ (3 ≤ L.f1 → L.f1 ≤ 4 → G1 K MN L.l2 L.l3 L.ac ≤ x 1)) ∧
    ((brF L 2 → B2 w L.l0 L.l3 L.bd ≤ x 2) ∧ (3 ≤ L.f2 → L.f2 ≤ 4 → G2 K MN L.l0 L.l3 L.bd ≤ x 2)) ∧
    ((brF L 3 → B3 w L.l1 L.l2 L.bd ≤ x 3) ∧ (3 ≤ L.f3 → L.f3 ≤ 4 → G3 K MN L.l1 L.l2 L.bd ≤ x 3)) :=
  ⟨⟨fun h => (gB_le h).trans (fv.b 0 (by omega) h), fun h h' => gG_le ow.s0 (show L.f0 = 3 ∨ L.f0 = 4 by omega) ow.g03 ow.g04 (by
      have := fv.g 0 (by omega) h; change ((nth 0 MN (cond _ _ _) : ℕ) : ℤ) ≤ _ at this
      revert this; cases Nat.beq L.f0 3 <;> exact id)⟩,
   ⟨fun h => (gB_le h).trans (fv.b 1 (by omega) h), fun h h' => gG_le ow.s1 (show L.f1 = 3 ∨ L.f1 = 4 by omega) ow.g13 ow.g14 (by
      have := fv.g 1 (by omega) h; change ((nth 0 MN (cond _ _ _) : ℕ) : ℤ) ≤ _ at this
      revert this; cases Nat.beq L.f1 3 <;> exact id)⟩,
   ⟨fun h => (gB_le h).trans (fv.b 2 (by omega) h), fun h h' => gG_le ow.s2 (show L.f2 = 3 ∨ L.f2 = 4 by omega) ow.g23 ow.g24 (by
      have := fv.g 2 (by omega) h; change ((nth 0 MN (cond _ _ _) : ℕ) : ℤ) ≤ _ at this
      revert this; cases Nat.beq L.f2 3 <;> exact id)⟩,
   ⟨fun h => (gB_le h).trans (fv.b 3 (by omega) h), fun h h' => gG_le ow.s3 (show L.f3 = 3 ∨ L.f3 = 4 by omega) ow.g33 ow.g34 (by
      have := fv.g 3 (by omega) h; change ((nth 0 MN (cond _ _ _) : ℕ) : ℤ) ≤ _ at this
      revert this; cases Nat.beq L.f3 3 <;> exact id)⟩⟩

lemma ex_faces (h : (N : ℤ) ≤ e ∨ ∃ f < 4, brF L f ∧ x f = w.OM) :
    (N : ℤ) ≤ e ∨ (brF L 0 ∧ x 0 = w.OM) ∨ (brF L 1 ∧ x 1 = w.OM) ∨ (brF L 2 ∧ x 2 = w.OM) ∨ (brF L 3 ∧ x 3 = w.OM) := by
  rcases h with h | ⟨f, hf, h⟩
  · exact Or.inl h
  · interval_cases f <;> tauto

lemma mem5 {l : ℕ} (h : l ≤ 4) : l ∈ r5 := mem_r5 (Nat.ble_eq.mpr h)

/-- **free tetrahedron with entry** -/
theorem freeE_use (h : freeE w N K MN T Z = true) (ow : OkW L) (h4 : ∀ f < 4, (vw L).f f ≤ 4) (f0 : L.f0 = 0) (f1 : L.f1 ≠ 0) (f2 : L.f2 ≠ 0) (f3 : L.f3 ≠ 0)
    (hl : L.l0 = 1 ∨ L.l0 = 2) (fv : FV w N K MN L x e) : Claim T (bas L) 0 (x 1 + x 2 + x 3 + e + K) := by
  have h := all_use h (show L.l0 ∈ [1, 2] by rcases hl with e | e <;> rw [e] <;> decide)
  have h := all_useB (all_useB (all_use (all_use (all_use h (mem5 ow.l1)) (mem5 ow.l2)) (mem5 ow.l3)) L.ac) L.bd
  have h := all_use h (show L.s0 ∈ [0, 1, 2, 3] by have := ow.s0; interval_cases L.s0 <;> decide)
  have h : (dom (T (bas L)) 0 (nth 0 Z (bas L)) 0 && _) = true := h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨_, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := fv_vals ow fv
  have k1 := h4 1 (by omega); have k2 := h4 2 (by omega); have k3 := h4 3 (by omega)
  change L.f1 ≤ 4 at k1; change L.f2 ≤ 4 at k2; change L.f3 ≤ 4 at k3
  have g : ∀ {n : ℕ} {A B y : ℤ}, n ≠ 0 → n ≤ 4 → (n = 1 ∨ n = 2 → A ≤ y) → (3 ≤ n → n ≤ 4 → B ≤ y) → min A B ≤ y := by
    intro n A B y n0 n4 p1 p2
    by_cases hn : 3 ≤ n
    · exact (min_le_right _ _).trans (p2 hn n4)
    · exact (min_le_left _ _).trans (p1 (by omega))
  have := x3_le (w := w) (N := N) (g f1 k1 a1 a2) (g f2 k2 b1 b2) (g f3 k3 c1 c2) fv.e0 (by
    rcases ex_faces fv.ex with h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · rcases h with h | h <;> (change L.f0 = _ at h; omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  obtain ⟨y, hy, g1, g2⟩ := dom_iff.mp h1
  have h2' : ((nth 0 Z (bas L) : ℕ) : ℤ) ≤ _ := h2
  exact ⟨y, hy, g1, by linarith [(by exact_mod_cast (Nat.add_zero y.2 ▸ g2) : (y.2 : ℤ) ≤ ((nth 0 Z (bas L) : ℕ) : ℤ))]⟩

lemma freeR_at (h : freeR w N K MN = true) (ow : OkW L) : freeR1 w N K MN L.l0 L.l1 L.l2 L.l3 L.ac L.bd = true ∧ oneT1 w L.l0 L.l1 L.l2 L.l3 L.ac L.bd = true := by
  have h := all_useB (all_useB (all_use (all_use (all_use (all_use h (mem5 ow.l0)) (mem5 ow.l1)) (mem5 ow.l2)) (mem5 ow.l3)) L.ac) L.bd
  rwa [Bool.and_eq_true] at h

/-- **free tetrahedron as root** -/
theorem freeR_use (h : freeR w N K MN = true) (ow : OkW L) (h4 : ∀ f < 4, (vw L).f f ≤ 4) (f0 : L.f0 ≠ 0) (f1 : L.f1 ≠ 0) (f2 : L.f2 ≠ 0) (f3 : L.f3 ≠ 0)
    (hg : (glu (vw L)).length = 1) (fv : FV w N K MN L x e) : w.c0 ≤ x 0 + x 1 + x 2 + x 3 + e := by
  have h := (freeR_at h ow).1
  simp only [freeR1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := fv_vals ow fv
  have k0 := h4 0 (by omega); have k1 := h4 1 (by omega); have k2 := h4 2 (by omega); have k3 := h4 3 (by omega)
  change L.f0 ≤ 4 at k0; change L.f1 ≤ 4 at k1; change L.f2 ≤ 4 at k2; change L.f3 ≤ 4 at k3
  obtain ⟨g, eg⟩ := List.length_eq_one_iff.mp hg
  have mg : ∀ f, f ∈ glu (vw L) ↔ f = g := fun f => by rw [eg, List.mem_singleton]
  have br : ∀ f < 4, f ≠ g → (vw L).f f ≠ 0 → brF L f := fun f hf hne h0 => by
    have : ¬ 3 ≤ (vw L).f f := fun k => hne ((mg f).mp (glu_mem.mpr ⟨hf, k⟩))
    unfold brF; omega
  obtain ⟨g4, g3⟩ := glu_mem.mp ((mg g).mpr rfl)
  have ng : ¬ brF L g := fun h => by rcases h with h | h <;> omega
  have ex := ex_faces fv.ex
  interval_cases g
  · have := x3_le (w := w) (N := N) (a1 (br 1 (by omega) (by omega) f1)) (b1 (br 2 (by omega) (by omega) f2)) (c1 (br 3 (by omega) (by omega) f3)) fv.e0 (by
      rcases ex with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
      exacts [Or.inl h, absurd h ng, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr k))])
    have := z2 g3 k0; linarith
  · have := x3_le (w := w) (N := N) (z1 (br 0 (by omega) (by omega) f0)) (b1 (br 2 (by omega) (by omega) f2)) (c1 (br 3 (by omega) (by omega) f3)) fv.e0 (by
      rcases ex with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
      exacts [Or.inl h, Or.inr (Or.inl k), absurd h ng, Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr k))])
    have := a2 g3 k1; linarith
  · have := x3_le (w := w) (N := N) (z1 (br 0 (by omega) (by omega) f0)) (a1 (br 1 (by omega) (by omega) f1)) (c1 (br 3 (by omega) (by omega) f3)) fv.e0 (by
      rcases ex with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
      exacts [Or.inl h, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), absurd h ng, Or.inr (Or.inr (Or.inr k))])
    have := b2 g3 k2; linarith
  · have := x3_le (w := w) (N := N) (z1 (br 0 (by omega) (by omega) f0)) (a1 (br 1 (by omega) (by omega) f1)) (b1 (br 2 (by omega) (by omega) f2)) fv.e0 (by
      rcases ex with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
      exacts [Or.inl h, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr k)), absurd h ng])
    have := c2 g3 k3; linarith

/-- **a single tetrahedron** -/
theorem oneT_use (h : freeR w N K MN = true) (ow : OkW L) (hb : ∀ f < 4, brF L f) : w.c0 ≤ bvf w L 0 + bvf w L 1 + bvf w L 2 + bvf w L 3 := by
  have h := (freeR_at h ow).2
  simp only [oneT1, decide_eq_true_eq] at h
  have i0 : B0 w L.l0 L.l1 L.ac ≤ bvf w L 0 := gB_le (hb 0 (by omega))
  have i1 : B1 w L.l2 L.l3 L.ac ≤ bvf w L 1 := gB_le (hb 1 (by omega))
  have i2 : B2 w L.l0 L.l3 L.bd ≤ bvf w L 2 := gB_le (hb 2 (by omega))
  have i3 : B3 w L.l1 L.l2 L.bd ≤ bvf w L 3 := gB_le (hb 3 (by omega))
  linarith

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.chk_use
#print axioms Shapes.P707.Priced.freeE_use
#print axioms Shapes.P707.Priced.freeR_use
