import BelowSixth.Main2

/-!
# P707, step 3: every label that a real tetrahedron can have is in the lists of forms (the check, and why it is enough)
-/
set_option maxRecDepth 4000
namespace Shapes.P707

deriving instance DecidableEq for Vw

def Tr.flat {α : Type} : Tr (List α) → List α
  | .nil => []
  | .node a l r => a ++ (l.flat ++ r.flat)

lemma Tr.get_flat {α : Type} {t : Tr (List α)} {i : ℕ} {x : α} (h : x ∈ t.get [] i) : x ∈ t.flat := by
  induction t generalizing i with
  | nil => exact h
  | node a l r ihl ihr =>
    unfold Tr.get at h; unfold Tr.flat
    cases h1 : Nat.ble i 1 with
    | true => rw [h1] at h; exact List.mem_append_left _ h
    | false =>
      rw [h1] at h
      cases h2 : Nat.beq (Nat.mod i 2) 0 with
      | true => rw [h2] at h; exact List.mem_append_right _ (List.mem_append_left _ (ihl h))
      | false => rw [h2] at h; exact List.mem_append_right _ (List.mem_append_right _ (ihr h))

def bS3 (g : Bool × Bool × Bool) : ℕ := Nat.add (Nat.mul 4 (b2n g.1)) (Nat.add (Nat.mul 2 (b2n g.2.1)) (b2n g.2.2))
def dgS (k : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a x => Nat.add (Nat.mul k a) x) 0
/-- place of a view in the tree -/
def hk (v : Vw) : ℕ := Nat.mod (dgS 8 [b2n v.z0, b2n v.z1, b2n v.z2, b2n v.z3, v.f0, v.f1, v.f2, v.f3, bS3 v.g0, bS3 v.g1, bS3 v.g2, bS3 v.g3]) 1021

def hitB (T : Tr (List Shp)) (L : NL) (b : ℕ) : Bool :=
  (T.get [] (Nat.succ (hk (vw L)))).any fun sh => decide (sh.v = vw L) && decide (wN L = (sh.g.wp : ℤ) - sh.g.wm) &&
    sh.g.insts.any fun i => Nat.beq i.1 b && eqL (i.2.map Prod.fst) (cbs L)

lemma hit_of {T : Tr (List Shp)} {b : ℕ} {L : NL} (h : hitB T L b = true) : Hit T.flat L b := by
  obtain ⟨sh, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
  obtain ⟨⟨h2, h3⟩, i, h4, h5, h6⟩ := h2
  exact ⟨sh, Tr.get_flat h1, h2, h3, i, h4, Nat.eq_of_beq_eq_true h5, eqL_iff h6⟩

def sls (f : ℕ) : List ℕ := cond (brd f) [0] [0, 1, 2, 3]
def r5 : List ℕ := [0, 1, 2, 3, 4]
def r4 : List ℕ := [1, 2, 3, 4]

def chk (T : Tr (List Shp)) (en : Bool) (l0 l1 : ℕ) : Bool :=
  r5.all fun l2 => r5.all fun l3 => [false, true].all fun ac => [false, true].all fun bd => (cond en [0] r4).all fun f0 =>
    !(okF f0 (sq l0) (sq l1) (isP l0) (isP l1) (!ac, neQ l0, neQ l1)) || r4.all fun f1 =>
    !(okF f1 (sq l2) (sq l3) (isP l2) (isP l3) (ac, neQ l2, neQ l3)) || r4.all fun f2 =>
    !(okF f2 (sp l3) (sp l0) (isQ l3) (isQ l0) (!bd, neP l3, neP l0)) || r4.all fun f3 =>
    !(okF f3 (sp l1) (sp l2) (isQ l1) (isQ l2) (bd, neP l1, neP l2)) ||
      (sls f0).all fun s0 => (sls f1).all fun s1 => (sls f2).all fun s2 => (sls f3).all fun s3 =>
        !(tyOK ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) ||
          hitB T ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩ (cond en (bas ⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩) 0)

lemma all_use {l : List ℕ} {f : ℕ → Bool} (h : l.all f = true) {x : ℕ} (hx : x ∈ l) : f x = true := List.all_eq_true.mp h x hx
lemma all_useB {f : Bool → Bool} (h : [false, true].all f = true) (x : Bool) : f x = true := List.all_eq_true.mp h x (by cases x <;> simp)
lemma or_use {x y : Bool} (h : (!x || y) = true) (hx : x = true) : y = true := by rw [hx] at h; simpa using h
lemma mem_r5 {x : ℕ} (h : Nat.ble x 4 = true) : x ∈ r5 := by have := Nat.ble_eq.mp h; interval_cases x <;> decide
lemma mem_r4 {x : ℕ} (h : x ≤ 4) (h0 : x ≠ 0) : x ∈ r4 := by interval_cases x <;> first | exact absurd rfl h0 | decide
lemma mem_sls {f s : ℕ} (h : Nat.ble s 3 = true) (h0 : f = 1 ∨ f = 2 → s = 0) : s ∈ sls f := by
  unfold sls
  cases e : brd f with
  | true =>
    simp only [brd, Bool.or_eq_true] at e
    rw [h0 (e.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true)]; simp
  | false => have := Nat.ble_eq.mp h; interval_cases s <;> simp

theorem chk_ok {T : Tr (List Shp)} {en : Bool} {L : NL} (h : chk T en L.l0 L.l1 = true) (ok : okL L = true) (ty : tyOK L = true) (nr : Nrm L)
    (h0 : cond en (L.f0 = 0) (L.f0 ≠ 0)) (h1 : L.f1 ≠ 0) (h2 : L.f2 ≠ 0) (h3 : L.f3 ≠ 0) : Hit T.flat L (cond en (bas L) 0) := by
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
  have h := all_use (all_use (all_use (all_use h (mem_sls b0 n0)) (mem_sls b1 n1)) (mem_sls b2 n2)) (mem_sls b3 n3)
  exact hit_of (or_use h ty)

end Shapes.P707
