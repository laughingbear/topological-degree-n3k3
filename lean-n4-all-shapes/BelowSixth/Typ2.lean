import BelowSixth.Typ1

/-!
# P707, section 6: the certificates of the table speak about real tetrahedra
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop}

/-- if the two literals fail, the sign number is the real one -/
lemma face_word (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q) (hw : ω * ω = 1) (hF : Fm ω X p q a b c d) {g : ℕ} (hg : z g = true) {i j k : ℕ}
    (hi : i < j) (hj : j < k) (hk : k < 4) (h : 0 < ω * d5 p q (phi a b c d i) (phi a b c d j) (phi a b c d k)) {s s' : ℕ}
    (hs : SLab C p q {phi a b c d i, phi a b c d j, phi a b c d k} s) (hs' : s' < 4)
    (hc : ¬ CHolds (asg ω X C (nam p q (phi a b c d)) 4) (exF g [i, j, k] s')) : s' = s := by
  have F := phi_fr hX hpq hF
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := nam p q (phi a b c d)) (N := 4 + 2) (n := 4) (by norm_num)
  unfold exF at hc
  rw [hg] at hc
  simp only [cond_true] at hc
  rw [cholds_cons, cholds_cons] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, _⟩ := hc
  have pw : ∀ e < 2, (e :: sh [i, j, k]).Pairwise (· < ·) ∧ (∀ x ∈ e :: sh [i, j, k], x < 4 + 2) ∧ (e :: sh [i, j, k]).length = 4 := by
    intro e he
    refine ⟨by simp [sh]; omega, by simp [sh]; omega, rfl⟩
  have cd : ∀ e < 2, (im (nam p q (phi a b c d)) (e :: sh [i, j, k])).card = 4 := fun e he => by
    rw [im_card F (pw e he).2.1 ((pw e he).1.imp fun h => ne_of_lt h), (pw e he).2.2]
  have c0 := cd 0 (by norm_num); have c1 := cd 1 (by norm_num)
  rw [show (0 :: sh [i, j, k]) = [0, i + 2, j + 2, k + 2] from rfl, im4] at c0
  rw [show (1 :: sh [i, j, k]) = [1, i + 2, j + 2, k + 2] from rfl, im4] at c1
  obtain ⟨f1, f2⟩ := face_signs (C := C) hX hpq hw hF h c0 c1
  have ne := fun e he => vl_ne (C := C) (ne0 hw) hX gn F ((pw e he).1.imp fun h => ne_of_lt h) (pw e he).2.1 (Or.inl (pw e he).2.2)
  rw [holds_or (hE _ (pw 0 (by norm_num)).1 (pw 0 (by norm_num)).2.1 (Or.inl rfl)) (ne 0 (by norm_num))] at h1
  rw [holds_or (hE _ (pw 1 (by norm_num)).1 (pw 1 (by norm_num)).2.1 (Or.inl rfl)) (ne 1 (by norm_num))] at h2
  have h1 := (sgn_or (ne 0 (by norm_num)) _).resolve_left h1
  have h2 := (sgn_or (ne 1 (by norm_num)) _).resolve_left h2
  rw [Bool.not_not] at h1
  obtain ⟨s4, sA, sB⟩ := hs
  have e0 : vl ω C (nam p q (phi a b c d)) (0 :: sh [i, j, k]) = - (ω * D (C p) (C (phi a b c d i)) (C (phi a b c d j)) (C (phi a b c d k))) := rfl
  have e1 : vl ω C (nam p q (phi a b c d)) (1 :: sh [i, j, k]) = - (ω * D (C q) (C (phi a b c d i)) (C (phi a b c d j)) (C (phi a b c d k))) := rfl
  rw [e0] at h1; rw [e1] at h2
  have a1 : Nat.beq (Nat.div s' 2) 1 = true ↔ s / 2 = 1 := by
    rw [sA, f1]
    cases e : Nat.beq (Nat.div s' 2) 1 with
    | true => rw [e, sgn_true] at h1; simp; linarith
    | false => rw [e, sgn_false] at h1; simp; linarith
  have a2 : Nat.beq (Nat.mod s' 2) 1 = true ↔ s % 2 = 1 := by
    rw [sB, f2]
    cases e : Nat.beq (Nat.mod s' 2) 1 with
    | true => rw [e, Bool.not_true, sgn_false] at h2; simp; linarith
    | false => rw [e, Bool.not_false, sgn_true] at h2; simp; linarith
  have b1 : s' / 2 = 1 ↔ s / 2 = 1 := by rw [← a1]; exact ⟨fun h => by rw [show Nat.div s' 2 = 1 from h]; rfl, fun h => Nat.eq_of_beq_eq_true h⟩
  have b2 : s' % 2 = 1 ↔ s % 2 = 1 := by rw [← a2]; exact ⟨fun h => by rw [show Nat.mod s' 2 = 1 from h]; rfl, fun h => Nat.eq_of_beq_eq_true h⟩
  omega

/-- what an entry `(t, m)` of the table says about real tetrahedra -/
def Good (t : TK) (m : ℕ) : Prop :=
  ∀ (X : Finset V5) (C : V5 → V4) (p q a b c d : V5) (ω : ℝ) (tp tq : V5 → V5 → Prop) (L : NL), Config X → 5 ≤ X.card → AllEdges X → Gen4 X C → p ≠ q →
    ω * ω = 1 → Fm ω X p q a b c d → Rel X C p q tp tq a b c d L → okL L = true → CleanAt X C p q {a, b, c, d} → tkOf L = t →
    ¬ BadPart X C p q {{a, b, c, d}} → bt m (wdOf L) = true

theorem good_of {t : TK} {ws : List ℕ} {k : Cert} {xs : List (List ℕ × ℕ)} {m : ℕ} (h : tchk t ws k xs m = true) : Good t m := by
  classical
  simp only [tchk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro X C p q a b c d ω tp tq L hX h5 hall gn hpq hw hF R hL hc ht hb
  subst ht
  have O := ty_occ hX gn hpq hw hF R hL hc
  obtain ⟨hp, hq, _⟩ := ball_vals hX hF.ball hF.card
  have e : ((tyObj (tkOf L)).tets.toFinset.image fun t => im (phi a b c d) t) = {{a, b, c, d}} := by
    show (([[0, 1, 2, 3]] : List (List ℕ)).toFinset.image fun t => im (phi a b c d) t) = _
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, image_singleton, im4]; rfl
  have hconn : Conn ({{a, b, c, d}} : Finset (Finset V5)) := by
    intro U' hU' hne _
    exact (subset_singleton_iff.mp hU').resolve_left hne.ne_empty
  obtain ⟨cl, hcl, hn⟩ := occ_false hX h1 O hp hq hpq hw h5 hall gn h3 (by rw [e]; exact hconn) (by rw [e]; exact hb)
  obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp hcl
  have ow := List.all_eq_true.mp h2 w hwm
  simp only [okW, Bool.and_eq_true, Nat.blt_eq] at ow
  obtain ⟨⟨⟨⟨⟨w1, w2⟩, o0⟩, o1⟩, o2⟩, o3⟩ := ow
  unfold tyEx at hn
  rw [cholds_app, cholds_app, cholds_app] at hn
  simp only [not_or] at hn
  obtain ⟨m0, m1, m2, m3⟩ := hn
  have hn4 : (tyObj (tkOf L)).n = 4 := rfl
  have dl : ∀ i, dg w i < 4 := fun i => Nat.mod_lt _ (by norm_num)
  have s1 : ({c, d, a} : Finset V5) = {a, c, d} := cy3 c d a
  have s2 : ({d, a, b} : Finset V5) = {a, b, d} := (cy3 a b d).symm
  have g0 := flab_word R.g0; have g1 := flab_word R.g1; have g2 := flab_word R.g2; have g3 := flab_word R.g3
  rw [s1] at g1; rw [s2] at g2
  have zz : ∀ {n : ℕ}, z n = true → n = 0 := fun h => Nat.eq_of_beq_eq_true h
  have d0 : dg w 0 = L.s0 := by
    cases e : z (tcf L.f0) with
    | true => exact face_word hX gn hpq hw hF e (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) hF.abc (g0.1 e) (dl 0) m0
    | false => rw [show z (tkOf L).g0 = false from e, Bool.false_or] at o0; rw [zz o0, g0.2 e]
  have d1 : dg w 1 = L.s1 := by
    cases e : z (tcf L.f1) with
    | true => exact face_word hX gn hpq hw hF e (i := 0) (j := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) hF.acd (g1.1 e) (dl 1) m1
    | false => rw [show z (tkOf L).g1 = false from e, Bool.false_or] at o1; rw [zz o1, g1.2 e]
  have d2 : dg w 2 = L.s2 := by
    cases e : z (tcf L.f2) with
    | true => exact face_word hX gn hpq hw hF e (i := 0) (j := 1) (k := 3) (by norm_num) (by norm_num) (by norm_num) hF.abd (g2.1 e) (dl 2) m2
    | false => rw [show z (tkOf L).g2 = false from e, Bool.false_or] at o2; rw [zz o2, g2.2 e]
  have d3 : dg w 3 = L.s3 := by
    cases e : z (tcf L.f3) with
    | true => exact face_word hX gn hpq hw hF e (i := 1) (j := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) hF.bcd (g3.1 e) (dl 3) m3
    | false => rw [show z (tkOf L).g3 = false from e, Bool.false_or] at o3; rw [zz o3, g3.2 e]
  have : wdOf L = w := by
    show L.s0 + (4 * L.s1 + (16 * L.s2 + 64 * L.s3)) = w
    rw [← d0, ← d1, ← d2, ← d3]
    show w / 4 ^ 0 % 4 + (4 * (w / 4 ^ 1 % 4) + (16 * (w / 4 ^ 2 % 4) + 64 * (w / 4 ^ 3 % 4))) = w
    norm_num; omega
  rw [this]; exact w2

end Shapes.P707
#print axioms Shapes.P707.good_of
