import Priced2.MainQ

/-!
# P882, (H): every label of a clean tetrahedron with damage 0, 1, 2 is in the list of forms
Copies of `hitW`, `chk`, `chk_use` with an extra weight `g` (the price of the damage, and the shift at the root).
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

def hitQ (w : IW) (K : ℕ) (g : ℤ) (T : Tr (List Shp)) (en : Bool) (L : NL) (b : ℕ) : Bool :=
  (T.get [] (Nat.succ (hk (vw L)))).any fun sh => decide (sh.v = vw L) && decide (wNP w L + (eOf K en L + g) = (sh.g.wp : ℤ) - sh.g.wm) &&
    sh.g.insts.any fun i => Nat.beq i.1 b && eqL (i.2.map Prod.fst) (cbs L)

lemma hitQ_ok {w : IW} {K : ℕ} {g : ℤ} {T : Tr (List Shp)} {en : Bool} {b : ℕ} {L : NL} (h : hitQ w K g T en L b = true) : Hit w (eOf K en L + g) T.flat L b := by
  obtain ⟨sh, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
  obtain ⟨⟨h2, h3⟩, i, h4, h5, h6⟩ := h2
  exact ⟨sh, Tr.get_flat h1, h2, h3, i, h4, Nat.eq_of_beq_eq_true h5, eqL_iff h6⟩

def chkQ (w : IW) (K : ℕ) (g : ℤ) (T : Tr (List Shp)) (en : Bool) (l0 l1 : ℕ) : Bool :=
  r5.all fun l2 => r5.all fun l3 => [false, true].all fun ac => [false, true].all fun bd => (cond en [0] r4).all fun f0 =>
    !(okF f0 (sq l0) (sq l1) (isP l0) (isP l1) (!ac, neQ l0, neQ l1)) || r4.all fun f1 =>
    !(okF f1 (sq l2) (sq l3) (isP l2) (isP l3) (ac, neQ l2, neQ l3)) || r4.all fun f2 =>
    !(okF f2 (sp l3) (sp l0) (isQ l3) (isQ l0) (!bd, neP l3, neP l0)) || r4.all fun f3 =>
    !(okF f3 (sp l1) (sp l2) (isQ l1) (isQ l2) (bd, neP l1, neP l2)) || (skip en ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, 0, 0, 0, 0⟩ ||
      (sls f0).all fun s0 => (sls f1).all fun s1 => (sls f2).all fun s2 => (sls f3).all fun s3 =>
        !(tyOK ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) ||
          hitQ w K g T en ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩ (cond en (bas ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) 0))

theorem chkQ_use {w : IW} {K : ℕ} {g : ℤ} {T : Tr (List Shp)} {en : Bool} {L : NL} (h : chkQ w K g T en L.l0 L.l1 = true) (ok : okL L = true) (ty : tyOK L = true) (nr : Nrm L)
    (h0 : cond en (L.f0 = 0) (L.f0 ≠ 0)) (h1 : L.f1 ≠ 0) (h2 : L.f2 ≠ 0) (h3 : L.f3 ≠ 0) (hs : en = true ∨ (glu (vw L)).length = 1) :
    Hit w (eOf K en L + g) T.flat L (cond en (bas L) 0) := by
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
  exact hitQ_ok (or_use h ty)


end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.chkQ_use
