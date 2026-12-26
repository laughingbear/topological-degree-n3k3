import BelowSixth.Match1
import BelowSixth.LabA3

/-!
# P707, section 6: the fan triangles of a tetrahedron, and the triangles of a pattern
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL}

lemma s3_1 (x y z : V5) : ({y, z, x} : Finset V5) = {x, y, z} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma s3_2 (x y z : V5) : ({z, x, y} : Finset V5) = {x, y, z} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma s4_b (a b c d : V5) : ({b, c, d, a} : Finset V5) = {a, b, c, d} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma s4_c (a b c d : V5) : ({c, d, a, b} : Finset V5) = {a, b, c, d} := by ext t; simp only [mem_insert, mem_singleton]; tauto
lemma sw4 (p q : V5) (S : Finset V5) : insert q (insert p S) = insert p (insert q S) := insert_comm _ _ _

lemma ngB {x : Bool} {A : Prop} (h : x = true ↔ A) : (!x) = true ↔ ¬ A := by rw [Bool.not_eq_true', ← Bool.not_eq_true, h]

section
variable (hX : Config X) (h : Fm ω X p q a b c d) (hpq : p ≠ q) (gn : Gen4 X C) (R : Rel X C p q tp tq a b c d L)
  (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
include hX h hpq gn R ok cl

/-- face `abc` as a fan triangle; corners: opposite the diagonal, the first and the second side -/
lemma face0_ft (hb : brd L.f0 = true) : FT X C q p b c a (ng0 L) ∧ (Nat.beq L.f0 2 = true ↔ IsFacet X (insert q {b, c, a})) := by
  have s := h.six hX hpq
  have m2 := (h.sames (C := C) hX hpq).2
  simp only [okL, Bool.and_eq_true] at ok
  have k0 := ok.1.1.1.2
  have c1 := cl d (by simp)
  rw [show ({a, b, c, d} : Finset V5).erase d = {a, b, c} from erase_of (set_last a b c d) (by simp [Ne.symm s.ad, Ne.symm s.bd, Ne.symm s.cd])] at c1
  obtain ⟨v1, v2⟩ := okF_brd k0 hb
  obtain ⟨u1, u2⟩ := R.g0.brd' hb
  have cc := c1.2 u1
  rw [← s3_1 a b c] at u1 u2 cc
  refine ⟨⟨?_, u1, cc, ?_, ?_, ?_⟩, u2⟩
  · simp [Ne.symm hpq, s.qb, s.qc, s.qa, s.pb, s.pc, s.pa, s.bc, Ne.symm s.ab, Ne.symm s.ac]
  · rw [swap2, swap3]; exact ngB R.ac
  · rw [swap2, swap3]; exact negQ R.e0 v1
  · rw [swap2, ← m2]; exact negQ R.e1 v2

end

lemma face2_ft_aux (h1 : (Nat.beq L.f2 2 = true ↔ IsFacet X (insert p {d, a, b}))) : (Nat.beq L.f2 2 = true ↔ IsFacet X (insert p {a, b, d})) := by
  rwa [← s3_1 d a b] at h1

section
variable (hX : Config X) (h : Fm ω X p q a b c d) (hpq : p ≠ q) (gn : Gen4 X C) (R : Rel X C p q tp tq a b c d L)
  (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
include hX h hpq gn R ok cl

/-- face `cda` -/
lemma face1_ft (hb : brd L.f1 = true) : FT X C q p d a c (ng1 L) ∧ (Nat.beq L.f1 2 = true ↔ IsFacet X (insert q {d, a, c})) := by
  have s := h.six hX hpq
  have m4 := (h.rot.rot.sames (C := C) hX hpq).2
  have o1 := h.opp hX gn hpq
  simp only [okL, Bool.and_eq_true] at ok
  have k0 := ok.1.1.2
  have c1 := cl b (by simp)
  rw [show ({a, b, c, d} : Finset V5).erase b = {c, d, a} from erase_of (s4_b a b c d) (by simp [Ne.symm s.ab, s.bc, s.bd])] at c1
  obtain ⟨v1, v2⟩ := okF_brd k0 hb
  obtain ⟨u1, u2⟩ := R.g1.brd' hb
  have cc := c1.2 u1
  rw [← s3_1 c d a] at u1 u2 cc
  refine ⟨⟨?_, u1, cc, ?_, ?_, ?_⟩, u2⟩
  · simp [Ne.symm hpq, s.qd, s.qc, s.qa, s.pd, s.pc, s.pa, Ne.symm s.cd, Ne.symm s.ad, s.ac]
  · rw [swap2, o1, not_not]; exact R.ac
  · rw [swap2, swap3]; exact negQ R.e2 v1
  · rw [swap2, ← m4]; exact negQ R.e3 v2

/-- face `dab` -/
lemma face2_ft (hb : brd L.f2 = true) : FT X C p q a b d (ng2 L) ∧ (Nat.beq L.f2 2 = true ↔ IsFacet X (insert p {a, b, d})) := by
  have s := h.six hX hpq
  have m1 := (h.sames (C := C) hX hpq).1
  simp only [okL, Bool.and_eq_true] at ok
  have k0 := ok.1.2
  have c1 := cl c (by simp)
  rw [show ({a, b, c, d} : Finset V5).erase c = {d, a, b} from erase_of (s4_c a b c d) (by simp [Ne.symm s.ac, Ne.symm s.bc, s.cd])] at c1
  obtain ⟨v1, v2⟩ := okF_brd k0 hb
  obtain ⟨u1, u2⟩ := R.g2.brd' hb
  have cc := c1.1 u1
  rw [← s3_1 d a b] at u1 u2 cc
  refine ⟨⟨?_, u1, cc, ?_, ?_, ?_⟩, u2⟩
  · simp [hpq, s.qd, s.qb, s.qa, s.pd, s.pb, s.pa, s.ab, s.ad, s.bd]
  · exact ngB R.bd
  · rw [swap3]; exact negP R.e3 v1
  · rw [← m1]; exact negP R.e0 v2

/-- face `bcd` -/
lemma face3_ft (hb : brd L.f3 = true) : FT X C p q c d b (ng3 L) ∧ (Nat.beq L.f3 2 = true ↔ IsFacet X (insert p {c, d, b})) := by
  have s := h.six hX hpq
  have m3 := (h.rot.rot.sames (C := C) hX hpq).1
  have o2 := h.rot.opp hX gn hpq.symm
  rw [swap2] at o2
  simp only [okL, Bool.and_eq_true] at ok
  have k0 := ok.2
  have c1 := cl a (by simp)
  rw [show ({a, b, c, d} : Finset V5).erase a = {b, c, d} from erase_of rfl (by simp [s.ab, s.ac, s.ad])] at c1
  obtain ⟨v1, v2⟩ := okF_brd k0 hb
  obtain ⟨u1, u2⟩ := R.g3.brd' hb
  have cc := c1.1 u1
  rw [← s3_1 b c d] at u1 u2 cc
  refine ⟨⟨?_, u1, cc, ?_, ?_, ?_⟩, u2⟩
  · simp [hpq, s.qd, s.qc, s.qb, s.pd, s.pc, s.pb, s.cd, Ne.symm s.bc, Ne.symm s.bd]
  · rw [swap3, ← o2]; exact R.bd
  · rw [swap3]; exact negP R.e1 v1
  · rw [← m3]; exact negP R.e2 v2

end

/-- the claim of a pattern about one of its triangles -/
def TriC (X : Finset V5) (C : V5 → V4) (P Q : V5) (φ : ℕ → V5) (t : Bool × List ℕ × Option (List Bool)) : Prop :=
  (t.1 = true → insert Q (im φ t.2.1) ∈ fan X P Q) ∧ (t.1 = false → insert P (im φ t.2.1) ∈ fan X Q P) ∧
  ∀ l, t.2.2 = some l → ∀ i < 5, Pos C (im (nam P Q φ) (dropAt (0 :: 1 :: sh t.2.1) i)) (nam P Q φ (nt (0 :: 1 :: sh t.2.1) i)) ↔ nb l i = true

lemma eqB_iff {l m : List Bool} (h : eqB l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons _ _ => cases h
  | cons a l ih => cases m with
    | nil => cases h
    | cons b m => simp only [eqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, ih h.2]

lemma isF_im {x : ℕ × ℕ × ℕ} {τ : List ℕ} {φ : ℕ → V5} (h : isF x τ = true) (nd : [φ x.1, φ x.2.1, φ x.2.2].Nodup) :
    (∃ u v w, τ = [u, v, w]) ∧ im φ τ = {φ x.1, φ x.2.1, φ x.2.2} ∧ ∀ y ∈ τ, y = x.1 ∨ y = x.2.1 ∨ y = x.2.2 := by
  classical
  simp only [isF, Bool.and_eq_true, isIn_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h4 := Nat.eq_of_beq_eq_true h4
  have c3 : ({x.1, x.2.1, x.2.2} : Finset ℕ).card = 3 := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at nd
    refine card_eq_three.mpr ⟨_, _, _, fun e => nd.1.1 (by rw [e]), fun e => nd.1.2 (by rw [e]), fun e => nd.2.1 (by rw [e]), rfl⟩
  have e : ({x.1, x.2.1, x.2.2} : Finset ℕ) = τ.toFinset := by
    apply eq_of_subset_of_card_le
    · intro y hy; simp only [mem_insert, mem_singleton] at hy
      rw [List.mem_toFinset]; rcases hy with rfl | rfl | rfl <;> assumption
    · rw [c3, ← h4]; exact List.toFinset_card_le _
  refine ⟨List.length_eq_three.mp h4, ?_, fun y hy => ?_⟩
  · ext v; rw [mem_im]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have := List.mem_toFinset.mpr hi; rw [← e] at this
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl <;> simp
    · intro hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩, ⟨_, h3, rfl⟩]
  · have := List.mem_toFinset.mpr hy; rw [← e] at this; simpa using this

/-- **A triangle of a pattern found at a real fan triangle.** -/
theorem tri_real {e r P Q : V5} {x : ℕ × ℕ × ℕ} {g : Bool × Bool × Bool} {φ : ℕ → V5} (F : FT X C e r (φ x.1) (φ x.2.1) (φ x.2.2) g)
    {t : Bool × List ℕ × Option (List Bool)} (hF : isF x t.2.1 = true) (hP : P = cond t.1 e r) (hQ : Q = cond t.1 r e)
    (hk : ∀ l, t.2.2 = some l → eqB l (fvL x g t.1 t.2.1) = true) : TriC X C P Q φ t := by
  obtain ⟨own, τ, kd⟩ := t
  dsimp only at hF hP hQ hk
  have nd := F.nd
  have nd3 : [φ x.1, φ x.2.1, φ x.2.2].Nodup := nd.sublist (by simp)
  obtain ⟨⟨u, v, w, rfl⟩, i1, i2⟩ := isF_im hF nd3
  refine ⟨fun ho => ?_, fun ho => ?_, fun l hl i hi => ?_⟩
  · dsimp only at ho; subst ho; dsimp only [cond] at hP hQ; subst hP hQ; rw [i1]; exact F.fan
  · dsimp only at ho; subst ho; dsimp only [cond] at hP hQ; subst hP hQ; rw [i1]; exact F.fan
  · rw [eqB_iff (hk l hl)]
    obtain ⟨s1, s2⟩ := clean_sg nd F.cl F.gx F.gy F.gz
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at nd3
    obtain ⟨⟨a1, a2⟩, a3, _⟩ := nd3
    have ng : ∀ {x : Bool} {A : Prop}, (x = true ↔ ¬ A) → (A ↔ (!x) = true) := fun {x A} h => by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, h, not_not]
    -- the sign opposite a corner of the triangle
    have cor : ∀ y ∈ [u, v, w], ∀ S : Finset V5, S = (im φ [u, v, w]).erase (φ y) → (Pos C (insert P (insert Q S)) (φ y) ↔ sgC x g y = true) := by
      intro y hy S hS
      have PQ : insert P (insert Q S) = insert e (insert r S) := by
        cases own <;> dsimp only [cond] at hP hQ <;> subst hP hQ
        · exact insert_comm _ _ _
        · rfl
      rw [PQ, hS, i1]
      have b1 : Nat.beq x.2.1 x.1 = false := by
        cases h : Nat.beq x.2.1 x.1 with
        | false => rfl
        | true => exact absurd (by rw [Nat.eq_of_beq_eq_true h]) a1
      have b2 : Nat.beq x.2.2 x.1 = false := by
        cases h : Nat.beq x.2.2 x.1 with
        | false => rfl
        | true => exact absurd (by rw [Nat.eq_of_beq_eq_true h]) a2
      have b3 : Nat.beq x.2.2 x.2.1 = false := by
        cases h : Nat.beq x.2.2 x.2.1 with
        | false => rfl
        | true => exact absurd (by rw [Nat.eq_of_beq_eq_true h]) a3
      rcases i2 y hy with rfl | rfl | rfl
      · rw [erase_of (T := {φ x.2.1, φ x.2.2}) rfl (by simp [a1, a2]), ng F.gx]
        unfold sgC; rw [Nat.beq_refl]; rfl
      · rw [erase_of (T := {φ x.1, φ x.2.2}) (by rw [insert_comm]) (by simp [Ne.symm a1, a3]), ng F.gy]
        unfold sgC; rw [b1, Nat.beq_refl]; rfl
      · rw [erase_of (T := {φ x.1, φ x.2.1}) (s3_2 _ _ _) (by simp [Ne.symm a2, Ne.symm a3]), ng F.gz]
        unfold sgC; rw [b2, b3]; rfl
    have ndτ : (φ u ≠ φ v ∧ φ u ≠ φ w) ∧ φ v ≠ φ w := by
      have : (im φ [u, v, w]).card = 3 := by rw [i1]; exact card_eq_three.mpr ⟨_, _, _, a1, a2, a3, rfl⟩
      have e3 : im φ [u, v, w] = {φ u, φ v, φ w} := by ext z; simp [mem_im, eq_comm]
      rw [e3] at this
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> rw [h] at this
      · rw [insert_eq_of_mem (by simp)] at this; have := card_le_two (a := φ v) (b := φ w); omega
      · rw [insert_eq_of_mem (by simp)] at this; have := card_le_two (a := φ v) (b := φ w); omega
      · rw [insert_eq_of_mem (a := φ w) (s := {φ w}) (by simp)] at this; have := card_le_two (a := φ u) (b := φ w); omega
    have e3 : im φ [u, v, w] = {φ u, φ v, φ w} := by ext z; simp [mem_im, eq_comm]
    match i, hi with
    | 0, _ =>
      show Pos C (im (nam P Q φ) (1 :: sh [u, v, w])) P ↔ cond own (Nat.beq (nn3 g) 0) (Nat.beq (nn3 g) 0 || Nat.beq (nn3 g) 3) = true
      rw [im_cons, im_sh, i1]; dsimp only [nam]
      cases own <;> dsimp only [cond] at hP hQ ⊢ <;> subst hP hQ
      exacts [s2, s1]
    | 1, _ =>
      show Pos C (im (nam P Q φ) (0 :: sh [u, v, w])) Q ↔ cond own (Nat.beq (nn3 g) 0 || Nat.beq (nn3 g) 3) (Nat.beq (nn3 g) 0) = true
      rw [im_cons, im_sh, i1]; dsimp only [nam]
      cases own <;> dsimp only [cond] at hP hQ ⊢ <;> subst hP hQ
      exacts [s1, s2]
    | 2, _ =>
      show Pos C (im (nam P Q φ) (0 :: 1 :: sh [v, w])) (φ u) ↔ sgC x g u = true
      rw [im_cons, im_cons]
      refine cor u (by simp) (im (nam P Q φ) (sh [v, w])) ?_
      rw [im_sh, e3, erase_of (T := {φ v, φ w}) rfl (by simp [ndτ.1.1, ndτ.1.2])]; ext z; simp [mem_im, eq_comm]
    | 3, _ =>
      show Pos C (im (nam P Q φ) (0 :: 1 :: sh [u, w])) (φ v) ↔ sgC x g v = true
      rw [im_cons, im_cons]
      refine cor v (by simp) (im (nam P Q φ) (sh [u, w])) ?_
      rw [im_sh, e3, erase_of (T := {φ u, φ w}) (by rw [insert_comm]) (by simp [Ne.symm ndτ.1.1, ndτ.2])]; ext z; simp [mem_im, eq_comm]
    | 4, _ =>
      show Pos C (im (nam P Q φ) (0 :: 1 :: sh [u, v])) (φ w) ↔ sgC x g w = true
      rw [im_cons, im_cons]
      refine cor w (by simp) (im (nam P Q φ) (sh [u, v])) ?_
      rw [im_sh, e3, erase_of (T := {φ u, φ v}) (s3_2 _ _ _) (by simp [Ne.symm ndτ.1.2, Ne.symm ndτ.2])]; ext z; simp [mem_im, eq_comm]

end Shapes.P707
#print axioms Shapes.P707.tri_real
