import Priced.OccP
import BelowSixth.TypT

/-!
# P881, (P-price) for a single tetrahedron: an excluded label costs at least 3
`GoodP`: what an entry of the table of P707 says with prices.  The table itself (`TyLL`, 2,200 types) is the one of P707.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop}

/-- certificate for a type with price 3: `ws` = possible words, `m` = their bit mask -/
def tchkP (t : TK) (ws : List ℕ) (k : CertP) (xs : List (List ℕ × ℕ)) (m : ℕ) : Bool :=
  okObj (tyObj t) && ws.all (okW t m) && certP (mkCtx (tyObj t)) 3 k (ws.map (tyEx t)) xs

/-- what the type table needs to know about the label of a side: its sign, and that a side called "ring side" is one.
(A ring side `c c'` with `p q c c'` negative may be called "side of a fan, negative".) -/
def ELabW (X : Finset V5) (C : V5 → V4) (p q x y z' : V5) (n : ℕ) : Prop :=
  n ≤ 4 ∧ (is1 (tcd n) = false ↔ Pos C {p, q, x, y} z') ∧ (z (tcd n) = true → IsFacet X {p, q, x, y})

/-- the label as far as the type table needs it -/
structure RelW (X : Finset V5) (C : V5 → V4) (p q a b c d : V5) (L : NL) : Prop where
  e0 : ELabW X C p q a b c L.l0
  e1 : ELabW X C p q b c d L.l1
  e2 : ELabW X C p q c d a L.l2
  e3 : ELabW X C p q d a b L.l3
  ac : L.ac = true ↔ Pos C {p, q, a, c} b
  bd : L.bd = true ↔ Pos C {p, q, b, d} a
  g0 : FLab X C p q q p {a, b, c} d L.f0 L.s0 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c b u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a b u)
  g1 : FLab X C p q q p {c, d, a} b L.f1 L.s1 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a d u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c d u)
  g2 : FLab X C p q p q {d, a, b} c L.f2 L.s2 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b a u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d a u)
  g3 : FLab X C p q p q {b, c, d} a L.f3 L.s3 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d c u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b c u)

lemma Rel.weak {L : NL} (R : Rel X C p q tp tq a b c d L) : RelW X C p q a b c d L :=
  ⟨elab_code R.e0, elab_code R.e1, elab_code R.e2, elab_code R.e3, R.ac, R.bd, R.g0, R.g1, R.g2, R.g3⟩

set_option maxHeartbeats 2000000 in
theorem tyW_occ (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q) (hw : ω * ω = 1) (hF : Fm ω X p q a b c d) {L : NL} (R : RelW X C p q a b c d L)
    (hL : okL L = true) (hc : CleanAt X C p q {a, b, c, d}) : Occ ω X C p q (phi a b c d) (tyObj (tkOf L)) := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX hF.ball hF.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne hF.card
  have F := phi_fr hX hpq hF
  obtain ⟨⟨u1, u1'⟩, ⟨u2, u2'⟩, ⟨u3, u3'⟩, ⟨u4, u4'⟩, ⟨u5, u5'⟩, ⟨u6, u6'⟩⟩ := side_signs (C := C) hX hpq hw hF
  have da : ({p, q, d, a} : Finset V5) = {p, q, a, d} := by rw [pair_comm d a]
  obtain ⟨l0, c0, r0⟩ := (show ELabW _ _ _ _ _ _ _ _ from R.e0)
  obtain ⟨l1, c1, r1⟩ := (show ELabW _ _ _ _ _ _ _ _ from R.e1)
  obtain ⟨l2, c2, r2⟩ := (show ELabW _ _ _ _ _ _ _ _ from R.e2)
  obtain ⟨l3, c3, r3⟩ := (show ELabW _ _ _ _ _ _ _ _ from R.e3)
  rw [da] at c3 r3
  simp only [okL, Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨_, k0⟩, k1⟩, k2⟩, k3⟩ := hL
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  have c5 : ∀ {x y v : V5}, x ∈ ({a, b, c, d} : Finset V5) → y ∈ ({a, b, c, d} : Finset V5) → v ∈ ({a, b, c, d} : Finset V5) → x ≠ y → x ≠ v → y ≠ v →
      ({p, q, x, y, v} : Finset V5).card = 5 := by
    intro x y v hx hy hv h1 h2 h3
    have pn : ∀ {t}, t ∈ ({a, b, c, d} : Finset V5) → p ≠ t := fun ht e => (ball_vals hX hF.ball hF.card).2.2.1 (e ▸ ht)
    have qn : ∀ {t}, t ∈ ({a, b, c, d} : Finset V5) → q ≠ t := fun ht e => (ball_vals hX hF.ball hF.card).2.2.2.1 (e ▸ ht)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h3
    · simp [h1, h2]
    · simp [qn hx, qn hy, qn hv]
    · simp [hpq, pn hx, pn hy, pn hv]
  have era : ({a, b, c, d} : Finset V5).erase a = {b, c, d} := erase_insert (by simp [n1, n2, n3])
  have erb : ({a, b, c, d} : Finset V5).erase b = {a, c, d} := by
    rw [show ({a, b, c, d} : Finset V5) = insert b {a, c, d} by rw [insert_comm]]; exact erase_insert (by simp [Ne.symm n1, n4, n5])
  have erc : ({a, b, c, d} : Finset V5).erase c = {a, b, d} := by
    rw [show ({a, b, c, d} : Finset V5) = insert c {a, b, d} from pl3 a b c d]; exact erase_insert (by simp [Ne.symm n2, Ne.symm n4, n6])
  have erd : ({a, b, c, d} : Finset V5).erase d = {a, b, c} := by
    rw [show ({a, b, c, d} : Finset V5) = insert d {a, b, c} from pl4 a b c d]; exact erase_insert (by simp [Ne.symm n3, Ne.symm n5, Ne.symm n6])
  have s1 : ({c, d, a} : Finset V5) = {a, c, d} := cy3 c d a
  have s2 : ({d, a, b} : Finset V5) = {a, b, d} := (cy3 a b d).symm
  have g0 := R.g0; have g1 := R.g1; have g2 := R.g2; have g3 := R.g3
  rw [s1] at g1; rw [s2] at g2
  have cl0 := (hc d (by simp)).2; rw [erd] at cl0
  have cl1 := (hc b (by simp)).2; rw [erb] at cl1
  have cl2 := (hc c (by simp)).1; rw [erc] at cl2
  have cl3 := (hc a (by simp)).1; rw [era] at cl3
  have acn : ∀ {A : Prop} {b : Bool}, (b = true ↔ A) → ((!b) = false ↔ A) := fun {A b} h => by rw [← h]; cases b <;> simp
  have hac := acn R.ac
  have hbd := acn R.bd
  have dn : ∀ {x y : V5}, x ∈ X → y ∈ X → p ≠ x → p ≠ y → q ≠ x → q ≠ y → x ≠ y → ω * D (C p) (C q) (C x) (C y) ≠ 0 := fun hx hy h1 h2 h3 h4 h5 =>
    mul_ne_zero (ne0 hw) (gn p hp q hq _ hx _ hy hpq h1 h2 h3 h4 h5)
  have Xa := sX (show a ∈ _ by simp); have Xb := sX (show b ∈ _ by simp); have Xc := sX (show c ∈ _ by simp); have Xd := sX (show d ∈ _ by simp)
  have flip : ∀ {A : Prop} {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ A) → (A ↔ r < 0) → (b = false ↔ 0 < r) := fun {A b r} h0 h1 h2 => by
    rw [← Bool.not_eq_true, h1, h2, not_lt]; exact ⟨fun h => lt_of_le_of_ne h (Ne.symm h0), le_of_lt⟩
  have flip' : ∀ {A : Prop} {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ A) → (A ↔ 0 < r) → (b = false ↔ r < 0) := fun {A b r} h0 h1 h2 => by
    rw [← Bool.not_eq_true, h1, h2, not_lt]; exact ⟨fun h => lt_of_le_of_ne h h0, le_of_lt⟩
  have dac := dn Xa Xc hpS.1 hpS.2.2.1 hqS.1 hqS.2.2.1 n2
  have dbd := dn Xb Xd hpS.2.1 hpS.2.2.2 hqS.2.1 hqS.2.2.2 n5
  have hac' : L.ac = false ↔ Pos C {p, q, a, c} d := (flip dac R.ac u5).trans u5'.symm
  have hbd' : L.bd = false ↔ Pos C {p, q, b, d} c := (flip' dbd R.bd u6).trans u6'.symm
  have ma : a ∈ ({a, b, c, d} : Finset V5) := by simp
  have mb : b ∈ ({a, b, c, d} : Finset V5) := by simp
  have mc : c ∈ ({a, b, c, d} : Finset V5) := by simp
  have md : d ∈ ({a, b, c, d} : Finset V5) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi : i < 4 := hi
    interval_cases i
    exacts [⟨Xa, Ne.symm hpS.1, Ne.symm hqS.1⟩, ⟨Xb, Ne.symm hpS.2.1, Ne.symm hqS.2.1⟩, ⟨Xc, Ne.symm hpS.2.2.1, Ne.symm hqS.2.2.1⟩, ⟨Xd, Ne.symm hpS.2.2.2, Ne.symm hqS.2.2.2⟩]
  · intro i hi j hj e
    have hi : i < 4 := hi
    have hj : j < 4 := hj
    have := F.inj (i + 2) (by omega) (j + 2) (by omega) e; omega
  · intro t ht
    rw [List.mem_singleton.mp ht, im4]; exact hF.ball
  · intro t ht x y v hm
    rw [List.mem_singleton.mp ht] at hm
    simp only [trip, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [hF.bcd, hF.acd, hF.abd, hF.abc]
  · intro t ht
    simp only [tyObj, List.mem_append, mem_cond1] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨fun h => by simp at h, fun _ => by rw [im3]; exact (flab_border g0 h).1⟩
    · exact ⟨fun h => by simp at h, fun _ => by rw [im3]; exact (flab_border g1 h).1⟩
    · exact ⟨fun _ => by rw [im3]; exact (flab_border g2 h).1, fun h => by simp at h⟩
    · exact ⟨fun _ => by rw [im3]; exact (flab_border g3 h).1, fun h => by simp at h⟩
  · intro t ht l hl
    simp only [tyObj, List.mem_append, mem_cond1] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [← Option.some.inj hl]
    · obtain ⟨b1, b2⟩ := flab_border g0 h
      obtain ⟨o1, o2, o3⟩ := okF_border k0 b2
      simp only [ng0, neQ_code l0 o1, neQ_code l1 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 1) (k := 2) (c5 ma mb mc n1 n2 n4) (fun h => by simp at h) (fun _ => cl0 b1)
        (c1.trans (u2.trans u2'.symm)).symm hac.symm c0.symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g1 h
      obtain ⟨o1, o2, o3⟩ := okF_border k1 b2
      simp only [ng1, neQ_code l2 o1, neQ_code l3 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 2) (k := 3) (c5 ma mc md n2 n3 n6) (fun h => by simp at h) (fun _ => cl1 b1)
        c2.symm (c3.trans (u4.trans u4'.symm)).symm hac'.symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g2 h
      obtain ⟨o1, o2, o3⟩ := okF_border k2 b2
      simp only [ng2, neP_code l3 o1, neP_code l0 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 0) (j := 1) (k := 3) (c5 ma mb md n1 n3 n5) (fun _ => cl2 b1) (fun h => by simp at h)
        hbd.symm c3.symm (c0.trans (u1.trans u1'.symm)).symm (by simp only [tkOf]; omega)
    · obtain ⟨b1, b2⟩ := flab_border g3 h
      obtain ⟨o1, o2, o3⟩ := okF_border k3 b2
      simp only [ng3, neP_code l1 o1, neP_code l2 o2] at o3
      exact kind_ok (φ := phi a b c d) (i := 1) (j := 2) (k := 3) (c5 mb mc md n4 n5 n6) (fun _ => cl3 b1) (fun h => by simp at h)
        (c2.trans (u3.trans u3'.symm)).symm hbd'.symm c1.symm (by simp only [tkOf]; omega)
  · intro t ht
    simp only [tyObj, List.mem_append, mem_cond2] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [im3]
    exacts [flab_surf g0 h, flab_surf g1 h, flab_surf g2 h, flab_surf g3 h]
  · intro e he
    simp only [tyObj, List.mem_append, mem_cond2] at he
    rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [r0 h, r3 h, r1 h, r2 h]
  · have v4 : ∀ i j, vl ω C (nam p q (phi a b c d)) [0, 1, i + 2, j + 2] = - (ω * D (C p) (C q) (C (phi a b c d i)) (C (phi a b c d j))) := fun _ _ => rfl
    have dab := dn Xa Xb hpS.1 hpS.2.1 hqS.1 hqS.2.1 n1
    have dbc := dn Xb Xc hpS.2.1 hpS.2.2.1 hqS.2.1 hqS.2.2.1 n4
    have dcd := dn Xc Xd hpS.2.2.1 hpS.2.2.2 hqS.2.2.1 hqS.2.2.2 n6
    have dad := dn Xa Xd hpS.1 hpS.2.2.2 hqS.1 hqS.2.2.2 n3
    have f1 : ∀ {b : Bool} {r : ℝ}, r ≠ 0 → (b = false ↔ 0 < r) → Sgn (-r) b := fun {b r} h0 h => by
      cases b with
      | true => rw [sgn_true]; have : ¬ 0 < r := fun k => by simpa using h.mpr k
                have := lt_of_le_of_ne (not_lt.mp this) h0; linarith
      | false => rw [sgn_false]; have := h.mp rfl; linarith
    have f2 : ∀ {b : Bool} {r : ℝ}, r ≠ 0 → (b = true ↔ r < 0) → Sgn (-r) b := fun {b r} h0 h => by
      cases b with
      | true => rw [sgn_true]; have := h.mp rfl; linarith
      | false => rw [sgn_false]; have : ¬ r < 0 := fun k => by simpa using h.mpr k
                 have := lt_of_le_of_ne (not_lt.mp this) (Ne.symm h0); linarith
    have nt' : ∀ {n : Bool}, n = false ↔ (!n) = true := by intro n; cases n <;> simp
    intro e he
    simp only [tyObj, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [v4]
    · exact f1 dab (c0.trans u1)
    · exact f1 dbc (c1.trans u2)
    · exact f1 dcd (c2.trans u3)
    · exact f2 dad (nt'.symm.trans (c3.trans u4))
    · exact f2 dac (R.ac.trans u5)
    · exact f1 dbd ((by cases L.bd <;> simp : (!L.bd) = false ↔ L.bd = true).trans (R.bd.trans u6))

/-- entry `(t, m)` with prices: a clean tetrahedron with damage less than 3 has an allowed sign word -/
def GoodP (t : TK) (m : ℕ) : Prop :=
  ∀ (X : Finset V5) (C : V5 → V4) (p q a b c d : V5) (ω : ℝ) (L : NL), Star X C p q →
    ω * ω = 1 → Fm ω X p q a b c d → RelW X C p q a b c d L → okL L = true → CleanAt X C p q {a, b, c, d} → tkOf L = t →
    dmg X C p q {a, b, c, d} < 3 → bt m (wdOf L) = true

theorem goodP_of {t : TK} {ws : List ℕ} {k : CertP} {xs : List (List ℕ × ℕ)} {m : ℕ} (h : tchkP t ws k xs m = true) : GoodP t m := by
  classical
  simp only [tchkP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro X C p q a b c d ω L s hw hF R hL hc ht hb
  have hX := s.hX; have gn := s.gen; have hpq := s.hpq
  subst ht
  have O := tyW_occ hX gn hpq hw hF R hL hc
  have e : part (phi a b c d) (tyObj (tkOf L)) = {{a, b, c, d}} := by
    show (([[0, 1, 2, 3]] : List (List ℕ)).toFinset.image fun t => im (phi a b c d) t) = _
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, image_singleton, im4]; rfl
  have hconn : Conn ({{a, b, c, d}} : Finset (Finset V5)) := by
    intro U' hU' hne _
    exact (subset_singleton_iff.mp hU').resolve_left hne.ne_empty
  have hex : ¬ ∀ e ∈ ws.map (tyEx (tkOf L)), CHolds (asg ω X C (nam p q (phi a b c d)) (tyObj (tkOf L)).n) e := fun hex => by
    have := price_of s h1 O hw (by rw [e]; exact hconn) (by rw [e]; intro S hS; rw [mem_singleton.mp hS]; exact hc) le_rfl h3 hex
    rw [e, sum_singleton] at this; omega
  push Not at hex
  obtain ⟨cl, hcl, hn⟩ := hex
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

/-- **An excluded label costs at least 3**: a real tetrahedron of the star with clean border triangles and damage less than 3 has an
allowed sign word (same table as in P707). -/
theorem tyP_ok (all : ∀ l ∈ TyLL, ∀ e ∈ l, GoodP e.1 e.2) {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {L : NL}
    (s : Star X C p q) (hw : ω * ω = 1) (hF : Fm ω X p q a b c d) (R : RelW X C p q a b c d L) (hL : okL L = true)
    (hc : CleanAt X C p q {a, b, c, d}) (hb : dmg X C p q {a, b, c, d} < 3) : tyOK L = true := by
  have h := ty_found (okT_of hL) (tcd_le _) (tcd_le _) (tcd_le _) (tcd_le _) (tcf_le _) (tcf_le _) (tcf_le _) (tcf_le _)
  have g : GoodP (tkOf L) (TyT.get 0 (Nat.succ (keyT (tkOf L)))) := by
    obtain ⟨e, he, h1⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at h1
    rcases nd_cases [] TyLL (TyI.get 0 (Nat.succ (keyT (tkOf L)))) with m | m
    · have := all _ m e he
      rwa [teq_eq h1.1, Nat.eq_of_beq_eq_true h1.2] at this
    · rw [m] at he; simp at he
  exact g X C p q a b c d ω L s hw hF R hL hc rfl hb

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.tyP_ok
