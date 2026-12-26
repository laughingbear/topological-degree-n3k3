import Priced.LabP

/-!
# P881, (H), translation part 2: one tetrahedron with its four faces, clean or not
`OkW`: what holds for the label of every tetrahedron.  `rel_existsP`: every tetrahedron of a real star has a label; it is one of the
program's labels (`okL`) if all its fan triangles are clean.  `node_valP`: its weight, face by face.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {κ : Prop} {L : NL}
variable (w : IW)

/-- what holds for the label of every tetrahedron, clean or not -/
structure OkW (L : NL) : Prop where
  l0 : L.l0 ≤ 4
  l1 : L.l1 ≤ 4
  l2 : L.l2 ≤ 4
  l3 : L.l3 ≤ 4
  s0 : L.s0 ≤ 3
  s1 : L.s1 ≤ 3
  s2 : L.s2 ≤ 3
  s3 : L.s3 ≤ 3
  g03 : L.f0 = 3 → isP L.l0 = true
  g04 : L.f0 = 4 → isP L.l1 = true
  g13 : L.f1 = 3 → isP L.l2 = true
  g14 : L.f1 = 4 → isP L.l3 = true
  g23 : L.f2 = 3 → isQ L.l3 = true
  g24 : L.f2 = 4 → isQ L.l0 = true
  g33 : L.f3 = 3 → isQ L.l1 = true
  g34 : L.f3 = 4 → isQ L.l2 = true

lemma _root_.Shapes.P707.FLab.le4 {e r v : V5} {τ : Finset V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ v n s f1 f2) : n ≤ 4 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- lower bound for the weight of a border face with these labels: the weight of a clean triangle, if one may have them, or the weight `OM` of an
unclean one -/
def bval (n : ℕ) (s1 s2 : Bool) (t : Bool × Bool × Bool) (i : ℕ) : ℤ := cond (okB s1 s2 t n) (min w.OM (wFP w n i (nn3 t))) w.OM

def bvf (L : NL) (f : ℕ) : ℤ := match f with
  | 0 => bval w L.f0 (sq L.l0) (sq L.l1) (ng0 L) (nz L.l0 + nz L.l1) | 1 => bval w L.f1 (sq L.l2) (sq L.l3) (ng1 L) (nz L.l2 + nz L.l3)
  | 2 => bval w L.f2 (sp L.l3) (sp L.l0) (ng2 L) (nz L.l3 + nz L.l0) | _ => bval w L.f3 (sp L.l1) (sp L.l2) (ng3 L) (nz L.l1 + nz L.l2)

/-- weight of all border faces of a clean tetrahedron -/
def wNP (L : NL) : ℤ :=
  wFP w L.f0 (nz L.l0 + nz L.l1) (nn3 (ng0 L)) + wFP w L.f1 (nz L.l2 + nz L.l3) (nn3 (ng1 L)) +
  wFP w L.f2 (nz L.l3 + nz L.l0) (nn3 (ng2 L)) + wFP w L.f3 (nz L.l1 + nz L.l2) (nn3 (ng3 L))

open Classical in
/-- weight of the fan triangles on one tetrahedron, in whole numbers -/
noncomputable def nWtI (X : Finset V5) (C : V5 → V4) (p q : V5) (S : Finset V5) : ℤ :=
  ∑ a ∈ S, ((if insert q (S.erase a) ∈ fan X p q then wtI w X C p q (insert q (S.erase a)) else 0)
    + (if insert p (S.erase a) ∈ fan X q p then wtI w X C q p (insert p (S.erase a)) else 0))

lemma wFP_big {n : ℕ} (h : n = 0 ∨ n = 3 ∨ n = 4) (i m : ℕ) : wFP w n i m = 0 := by
  unfold wFP; split <;> first | rfl | omega

/-- what one face gives -/
lemma bval_le {n i : ℕ} {s1 s2 : Bool} {t : Bool × Bool × Bool} {v : ℤ} {K A : Prop} (hn : n = 1 ∨ n = 2)
    (h : A ∧ (K → (∀ g1 g2, okF n s1 s2 g1 g2 t = true) ∧ v = wFP w n i (nn3 t)) ∧ (¬ K → v = w.OM)) : bval w n s1 s2 t i ≤ v := by
  by_cases k : K
  · obtain ⟨h1, h2⟩ := h.2.1 k
    have h1 := h1 true true
    have : okB s1 s2 t n = true := by rcases hn with rfl | rfl <;> exact h1
    unfold bval; rw [this, h2]; exact min_le_right _ _
  · rw [h.2.2 k]; unfold bval
    cases okB s1 s2 t n
    · exact le_rfl
    · exact min_le_left _ _

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)
variable {l0 l1 l2 l3 : ℕ} {ac bd : Bool}

include hX h8 hall gn in
/-- **every tetrahedron of a real star has a label**, and a clean one has a label of the program -/
theorem rel_existsP (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (hw : ω * ω = 1) (h : Fm ω X p q a b c d) :
    ∃ L, Rel X C p q tp tq a b c d L ∧ OkW L ∧ L.f0 ≠ 0 ∧ L.f1 ≠ 0 ∧ L.f2 ≠ 0 ∧ L.f3 ≠ 0 ∧ (CleanAt X C p q {a, b, c, d} → okL L = true) := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  obtain ⟨l0, l1, l2, l3, ac, bd, S⟩ := sds_ex hX h8 hall hr h hpq
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  have w' : -ω * -ω = 1 := by linarith
  have w'' : - -ω * - -ω = 1 := by linarith
  have w3 : - - -ω * - - -ω = 1 := by linarith
  obtain ⟨f0, s0, z1, z2, z3, z5, z6, z4⟩ := face_exP hX h8 hall gn hw hr h hpq S.v0
  obtain ⟨f1, s1, a1, a2, a3, a5, a6, a4⟩ := face_exP hX h8 hall gn w'' hr h.ac.bd hpq (S.v1 hX gn h hpq)
  obtain ⟨f2, s2, b1, b2, b3, b5, b6, b4⟩ := face_exP hX h8 hall gn w3 hr.exch h.rot.ac.bd hpq.symm S.v2
  obtain ⟨f3, s3, d1, d2, d3, d5, d6, d4⟩ := face_exP hX h8 hall gn w' hr.exch h.rot hpq.symm (S.v3 hX gn h hpq)
  obtain ⟨u1, u2, _, u4⟩ := sq_sw l0 m0
  obtain ⟨v1, v2, _, v4⟩ := sq_sw l1 m1
  obtain ⟨w1, w2, _, w4⟩ := sq_sw l2 m2
  obtain ⟨x1, x2, _, x4⟩ := sq_sw l3 m3
  rw [Bool.not_not] at a3 d3
  rw [x1, x2, x4, u1, u2, u4] at b3
  rw [v1, v2, v4, w1, w2, w4] at d3
  rw [x4] at b5; rw [u4] at b6; rw [v4] at d5; rw [w4] at d6
  refine ⟨⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, swS s2, swS s3⟩, ⟨S.e0, S.e1, S.e2, S.e3, S.ac, S.bd, z4, a4, b4.exch, d4.exch⟩,
    ⟨m0, m1, m2, m3, z2, a2, (swS_swS s2 b2).2, (swS_swS s3 d2).2, z5, z6, a5, a6, b5, b6, d5, d6⟩, z1, a1, b1, d1, fun hc => ?_⟩
  obtain ⟨c0, c1, c2, c3⟩ := hc.faces h.card
  simp only [okL, Bool.and_eq_true, Nat.ble_eq, ng0, ng1, ng2, ng3]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, z2⟩, a2⟩, (swS_swS s2 b2).2⟩, (swS_swS s3 d2).2⟩, z3 c0⟩, a3 c1⟩, b3 c2⟩, d3 c3⟩

include hX h8 hall gn in
/-- the same with face 0 as entry -/
theorem rel_exists_entryP (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (hw : ω * ω = 1) (h : Fm ω X p q a b c d)
    (ht : tp a b) :
    ∃ L, Rel X C p q tp tq a b c d L ∧ OkW L ∧ L.f0 = 0 ∧ L.f1 ≠ 0 ∧ L.f2 ≠ 0 ∧ L.f3 ≠ 0 ∧ (L.l0 = 1 ∨ L.l0 = 2) ∧
      (CleanAt X C p q {a, b, c, d} → okL L = true) := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  obtain ⟨L, R, O, f0, f1, f2, f3, cl⟩ := rel_existsP hX h8 hall gn hp hq hpq0 hR hw h
  have s := h.six hX hpq
  obtain ⟨s0, hs⟩ := slab_ex (C := C) (p := p) (q := q) {a, b, c}
  have t0 : s0 ≤ 3 := by have := hs.1; omega
  have e := isP_of hX h8 hall hr gn h.ball hpq (by simp) (by simp) (by simp) s.ab (Ne.symm s.ac) (Ne.symm s.bc) R.e0 ht
  obtain ⟨l0, l1, l2, l3, ac, bd, g0, g1, g2, g3, t, t1, t2, t3⟩ := L
  refine ⟨⟨l0, l1, l2, l3, ac, bd, 0, g1, g2, g3, s0, t1, t2, t3⟩, ⟨R.e0, R.e1, R.e2, R.e3, R.ac, R.bd, Or.inl ⟨rfl, hs⟩, R.g1, R.g2, R.g3⟩,
    { O with s0 := t0, g03 := fun e => absurd (show (0:ℕ) = 3 from e) (by decide), g04 := fun e => absurd (show (0:ℕ) = 4 from e) (by decide) }, rfl, f1, f2, f3, e.imp And.left And.left, fun hc => ?_⟩
  have := cl hc
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at this ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, _⟩, t1⟩, t2⟩, t3⟩, _⟩, k1⟩, k2⟩, k3⟩ := this
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, t0⟩, t1⟩, t2⟩, t3⟩, rfl⟩, k1⟩, k2⟩, k3⟩

include hX h8 hall gn in
set_option maxHeartbeats 1000000 in
/-- **the weight of a tetrahedron, face by face**: a glued face gives nothing, a border face at least `bvf`; a clean tetrahedron has the weight of
its label; an unclean one has a border face with the weight `OM` -/
theorem node_valP (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (h0 : L.f0 = 0 → ∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q)
    (h1 : L.f1 ≠ 0) (h2 : L.f2 ≠ 0) (h3 : L.f3 ≠ 0) :
    ∃ v : ℕ → ℤ, nWtI w X C p q {a, b, c, d} = v 0 + v 1 + v 2 + v 3 ∧
      (∀ f < 4, (vw L).f f = 0 ∨ (vw L).f f = 3 ∨ (vw L).f f = 4 → v f = 0) ∧
      (∀ f < 4, (vw L).f f = 1 ∨ (vw L).f f = 2 → bvf w L f ≤ v f) ∧
      (CleanAt X C p q {a, b, c, d} → nWtI w X C p q {a, b, c, d} = wNP w L) ∧
      (¬ CleanAt X C p q {a, b, c, d} → ∃ f < 4, ((vw L).f f = 1 ∨ (vw L).f f = 2) ∧ v f = w.OM) := by
  classical
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have s := h.six hX hpq
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨p0', v0, w0, r0, t0⟩ := face_val w hX h8 hall gn hr h hpq S.v0 R.g0 h0
  obtain ⟨p1', v1, w1, r1, t1⟩ := face_val w hX h8 hall gn hr h.ac.bd hpq (S.v1 hX gn h hpq) R.g1 (fun e => absurd e h1)
  obtain ⟨p2', v2, w2, r2, t2⟩ := face_val w hX h8 hall gn hr.exch h.rot.ac.bd hpq.symm S.v2 R.g2.exch (fun e => absurd e h2)
  obtain ⟨p3', v3, w3, r3, t3⟩ := face_val w hX h8 hall gn hr.exch h.rot hpq.symm (S.v3 hX gn h hpq) R.g3.exch (fun e => absurd e h3)
  obtain ⟨a1, a2, a3, _⟩ := sq_sw L.l0 m0
  obtain ⟨b1, b2, b3, _⟩ := sq_sw L.l1 m1
  obtain ⟨c1, c2, c3, _⟩ := sq_sw L.l2 m2
  obtain ⟨d1, d2, d3, _⟩ := sq_sw L.l3 m3
  rw [a1, a2, a3, d1, d2, d3] at t2
  rw [Bool.not_not, b1, b2, b3, c1, c2, c3] at t3
  rw [Bool.not_not] at t1
  obtain ⟨e1, e2, e3, e4⟩ := er_d h.card
  have key : nWtI w X C p q {a, b, c, d} = v0 + v1 + v2 + v3 := by
    unfold nWtI
    rw [sum_insert (by simp [s.ab, s.ac, s.ad]), sum_insert (by simp [s.bc, s.bd]), sum_insert (by simp [s.cd]), sum_singleton, e1, e2, e3, e4]
    linarith
  have n0 := R.g0.le4; have n1 := R.g1.le4; have n2 := R.g2.le4; have n3 := R.g3.le4
  have cs : ∀ {n : ℕ}, n ≤ 4 → (n = 1 ∨ n = 2) ∨ (n = 0 ∨ n = 3 ∨ n = 4) := fun h => by omega
  refine ⟨fun f => match f with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3, key, fun f hf hn => ?_, fun f hf hn => ?_, fun hc => ?_, fun hc => ?_⟩
  · interval_cases f
    exacts [(r0 hn).1, (r1 hn).1, (r2 hn).1, (r3 hn).1]
  · interval_cases f
    exacts [bval_le w hn (t0 hn), bval_le w hn (t1 hn), bval_le w hn (t2 hn), bval_le w hn (t3 hn)]
  · obtain ⟨c0, c1, c2, c3⟩ := hc.faces h.card
    have g : ∀ {n i : ℕ} {t : Bool × Bool × Bool} {v : ℤ} {K A B : Prop} {s1 s2 : Bool}, n ≤ 4 → (A → K) → (n = 0 ∨ n = 3 ∨ n = 4 → v = 0 ∧ B) →
        (n = 1 ∨ n = 2 → A ∧ (K → (∀ g1 g2, okF n s1 s2 g1 g2 t = true) ∧ v = wFP w n i (nn3 t)) ∧ (¬ K → v = w.OM)) → v = wFP w n i (nn3 t) := by
      intro n i t v K A B s1 s2 hn hK hr ht
      rcases cs hn with k | k
      · exact ((ht k).2.1 (hK (ht k).1)).2
      · rw [(hr k).1, wFP_big w k]
    rw [key, g n0 c0 r0 t0, g n1 c1 r1 t1, g n2 c2 r2 t2, g n3 c3 r3 t3]
    rfl
  · by_contra hcon
    push Not at hcon
    apply hc
    have g : ∀ {n : ℕ} {v : ℤ} {K A B : Prop}, n ≤ 4 → (n = 1 ∨ n = 2 → v ≠ w.OM) → (n = 0 ∨ n = 3 ∨ n = 4 → v = 0 ∧ ¬ A) →
        (n = 1 ∨ n = 2 → A ∧ B ∧ (¬ K → v = w.OM)) → A → K := by
      intro n v K A B hn h1 h2 h3 hA
      rcases cs hn with k | k
      · by_contra hK; exact h1 k ((h3 k).2.2 hK)
      · exact absurd hA (h2 k).2
    have k0 := g n0 (hcon 0 (by omega)) r0 t0
    have k1 := g n1 (hcon 1 (by omega)) r1 t1
    have k2 := g n2 (hcon 2 (by omega)) r2 t2
    have k3 := g n3 (hcon 3 (by omega)) r3 t3
    have q0 := h.not_fan hX hpq
    have q1 := h.ac.bd.not_fan hX hpq
    have q2 := h.rot.ac.bd.not_fan hX hpq.symm
    have q3 := h.rot.not_fan hX hpq.symm
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [e4]; exact ⟨k3, fun m => absurd (mem_fan.mp m).1 q3⟩
    · rw [e2]; exact ⟨fun m => absurd (mem_fan.mp m).1 q1, k1⟩
    · rw [e3]; exact ⟨k2, fun m => absurd (mem_fan.mp m).1 q2⟩
    · rw [e1]; exact ⟨fun m => absurd (mem_fan.mp m).1 q0, k0⟩

end
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.rel_existsP
#print axioms Shapes.P707.Priced.rel_exists_entryP
#print axioms Shapes.P707.Priced.node_valP
