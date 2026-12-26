import BelowSixth.LabA2

/-!
# P707, step 3: labels of real tetrahedra, part 3: all faces
`rel_exists`, `rel_exists_entry`: every tetrahedron of the ball has a well formed label;
`node_wt`: its weight is that of the label; `child…`: the state behind a glued face.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {κ : Prop}

lemma sq_sw : ∀ l ≤ 4, sq (sw l) = sp l ∧ neQ (sw l) = neP l ∧ nz (sw l) = nz l ∧ isP (sw l) = isQ l := by decide
lemma cb_sw : ∀ x ≤ 4, ∀ y ≤ 4, ∀ s ≤ 3, ∀ t, cbQ (sw x) (sw y) (swS s) t = cbP x y s t := by decide
lemma swS_swS : ∀ s ≤ 3, swS (swS s) = s ∧ swS s ≤ 3 := by decide

lemma SLab.exch {τ : Finset V5} {s : ℕ} (h : SLab C p q τ s) : SLab C q p τ (swS s) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : swS s = s % 2 * 2 + s / 2 := rfl
  refine ⟨by omega, ?_, ?_⟩
  · rw [← h3, e]; omega
  · rw [← h2, e]; omega

lemma slab_ex (τ : Finset V5) : ∃ s, SLab C p q τ s := by
  obtain ⟨x, hx⟩ := exists_flag (Pos C (insert p τ) q)
  obtain ⟨y, hy⟩ := exists_flag (Pos C (insert q τ) p)
  refine ⟨2 * b2n x + b2n y, ?_, ?_, ?_⟩
  · cases x <;> cases y <;> decide
  · rw [← hx]; cases x <;> cases y <;> decide
  · rw [← hy]; cases x <;> cases y <;> decide

lemma FLab.exch {e r w : V5} {τ : Finset V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) :
    FLab X C q p e r τ w n (swS s) f1 f2 := by
  rcases h with ⟨h, k⟩ | ⟨h, k, m⟩ | ⟨h, k, m⟩ | ⟨h, k, m⟩ | ⟨h, k, m⟩
  · exact Or.inl ⟨h, k.exch⟩
  · exact Or.inr (Or.inl ⟨h, by rw [k]; rfl, m⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [k]; rfl, m⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k.exch, by rwa [ball_comm]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k.exch, by rwa [ball_comm]⟩)))

lemma wF_big {n : ℕ} (h : n = 0 ∨ n = 3 ∨ n = 4) (i m : ℕ) : wF n i m = 0 := by
  unfold wF; split <;> first | rfl | omega

lemma er_d (h : ({a, b, c, d} : Finset V5).card = 4) : ({a, b, c, d} : Finset V5).erase d = {a, b, c} ∧ ({a, b, c, d} : Finset V5).erase b = {c, d, a} ∧
    ({a, b, c, d} : Finset V5).erase c = {d, a, b} ∧ ({a, b, c, d} : Finset V5).erase a = {b, c, d} := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind

lemma set_last (a b c d : V5) : insert d ({a, b, c} : Finset V5) = {a, b, c, d} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)

include hX in
lemma VwA.flip (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t) :
    VwA X C p q tp tq c b a d y x t :=
  ⟨(V.E2.seen (h.sames hX hpq).2).symm hr, (V.E1.seen (h.sames hX hpq).1).symm hr, by rw [swap3 p q a c]; exact V.D⟩

/-- frames of the neighbour across `abc` -/
def Nb (X : Finset V5) (q p a c b : V5) (u : V5) : Prop := ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c b u

include hX h8 in
/-- the corner of a neighbour is unique -/
lemma nb_uniq (h : Fm ω X p q a b c d) (hpq : p ≠ q) {u v : V5} (hu : u ≠ d) (hv : v ≠ d) (bu : insert u ({a, b, c} : Finset V5) ∈ ball X p q)
    (bv : insert v ({a, b, c} : Finset V5) ∈ ball X p q) : u = v := by
  have s := h.six hX hpq
  have h3 := c3_of s.ab s.ac s.bc
  have nt : ∀ {w}, insert w ({a, b, c} : Finset V5) ∈ ball X p q → w ∉ ({a, b, c} : Finset V5) := fun {w} hw hm => by
    have := ((mem_ball_iff hX).mp hw).2.1
    rw [insert_eq_of_mem hm, h3] at this; omega
  have hd : insert d ({a, b, c} : Finset V5) ∈ ball X p q := by rw [set_last]; exact h.ball
  rcases face_cases hX h8 hpq h3 (nt hd) hd with ⟨⟨w, _, _, _, k⟩, _⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩
  · rw [(k u (nt bu) bu).resolve_left hu, (k v (nt bv) bv).resolve_left hv]
  · exact absurd (k u (nt bu) bu) hu
  · exact absurd (k u (nt bu) bu) hu

include hX h8 in
/-- a glued face is no fan triangle -/
lemma nb_nofan (h : Fm ω X p q a b c d) (hpq : p ≠ q) {u : V5} (hu : u ≠ d) (bu : insert u ({a, b, c} : Finset V5) ∈ ball X p q) :
    insert p ({a, b, c} : Finset V5) ∉ fan X q p := by
  have s := h.six hX hpq
  have h3 := c3_of s.ab s.ac s.bc
  have hd : insert d ({a, b, c} : Finset V5) ∈ ball X p q := by rw [set_last]; exact h.ball
  have nt : u ∉ ({a, b, c} : Finset V5) := fun hm => by
    have := ((mem_ball_iff hX).mp bu).2.1
    rw [insert_eq_of_mem hm, h3] at this; omega
  rcases face_cases hX h8 hpq h3 (by simp [Ne.symm s.ad, Ne.symm s.bd, Ne.symm s.cd]) hd with ⟨_, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩
  · exact fun m => k (mem_fan.mp m).1
  · exact absurd (k u nt bu) hu
  · exact absurd (k u nt bu) hu

include hX h8 hall gn in
/-- **every face has a number and a sign, and they are allowed** -/
theorem face_ex (hw : ω * ω = 1) (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hc : insert p ({a, b, c} : Finset V5) ∈ fan X q p → Clean X C q (insert p {a, b, c})) :
    ∃ n s, n ≠ 0 ∧ s ≤ 3 ∧ okF n (sq x) (sq y) (isP x) (isP y) (!t, neQ x, neQ y) = true ∧
      FLab X C p q q p {a, b, c} d n s (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c b u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a b u) := by
  have sx := h.six hX hpq
  have h3 := c3_of sx.ab sx.ac sx.bc
  have hd : insert d ({a, b, c} : Finset V5) ∈ ball X p q := by rw [set_last]; exact h.ball
  rcases face_cases hX h8 hpq h3 (by simp [Ne.symm sx.ad, Ne.symm sx.bd, Ne.symm sx.cd]) hd with ⟨⟨u, u1, u2, u3, _⟩, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · obtain ⟨s, hs⟩ := slab_ex (C := C) (p := p) (q := q) {a, b, c}
    have hs3 : s ≤ 3 := by have := hs.1; omega
    have u3' := u3
    rw [set_last] at u3'
    have c4 := ((mem_ball_iff hX).mp u3').2.1
    rcases h.glue hX h8 hall hpq hw u2 u3' c4 with k | k
    · have := (face_child hX h8 hall gn hr h hpq V hs k).1
      exact ⟨3, s, by decide, hs3, this, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs, u, u2, u3, ω, hw, k⟩)))⟩
    · have hs' : SLab C p q {c, b, a} s := by rwa [show ({c, b, a} : Finset V5) = {a, b, c} by ext z; simp only [mem_insert, mem_singleton]; tauto]
      have := (face_child hX h8 hall gn hr h.ac hpq (V.flip hX hr h hpq) hs' k).1
      exact ⟨4, s, by decide, hs3, this, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs, u, u2, u3, -ω, by linarith, k⟩)))⟩
  · exact absurd k (h.not_fan hX hpq)
  · have kf : insert p ({a, b, c} : Finset V5) ∈ fan X q p := mem_fan.mpr ⟨k, mem_insert_self _ _⟩
    obtain ⟨hh, H⟩ := exists_flag (IsFacet X (insert q {a, b, c}))
    have := (face_border hX h8 hall gn hr h hpq V kf (hc kf) H (isP x) (isP y)).1
    cases hh with
    | true => exact ⟨2, 0, by decide, by decide, this, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, kf, H.mp rfl⟩))⟩
    | false => exact ⟨1, 0, by decide, by decide, this, Or.inr (Or.inl ⟨rfl, rfl, kf, fun k => by have := H.mpr k; cases this⟩)⟩

include hX h8 hall gn in
open Classical in
/-- **weight of one face** -/
theorem face_wt (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hc : insert p ({a, b, c} : Finset V5) ∈ fan X q p → Clean X C q (insert p {a, b, c})) {n s : ℕ} {f1 f2 : V5 → Prop}
    (hF : FLab X C p q q p {a, b, c} d n s f1 f2) (h0 : n = 0 → ∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q) :
    (if insert q ({a, b, c} : Finset V5) ∈ fan X p q then wt X C p q (insert q {a, b, c}) else 0) = 0 ∧
      (if insert p ({a, b, c} : Finset V5) ∈ fan X q p then wt X C q p (insert p {a, b, c}) else 0) = wF n (nz x + nz y) (nn3 (!t, neQ x, neQ y)) := by
  refine ⟨ite_eq_right fun m => h.not_fan hX hpq (mem_fan.mp m).1, ?_⟩
  have gl : (n = 0 ∨ n = 3 ∨ n = 4) → (∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q) →
      (if insert p ({a, b, c} : Finset V5) ∈ fan X q p then wt X C q p (insert p {a, b, c}) else 0) = wF n (nz x + nz y) (nn3 (!t, neQ x, neQ y)) := by
    rintro hn ⟨u, u1, u2⟩
    rw [ite_eq_right (nb_nofan hX h8 h hpq u1 u2), wF_big hn]
  rcases hF with ⟨h1, _⟩ | ⟨h1, _, k, m⟩ | ⟨h1, _, k, m⟩ | ⟨h1, _, u, u1, u2, _⟩ | ⟨h1, _, u, u1, u2, _⟩
  · exact gl (Or.inl h1) (h0 h1)
  · rw [ite_eq_left k, h1]
    exact (face_border hX h8 hall gn hr h hpq V k (hc k) (hh := false) (by simp [m]) true true).2
  · rw [ite_eq_left k, h1]
    exact (face_border hX h8 hall gn hr h hpq V k (hc k) (hh := true) (by simp [m]) true true).2
  · exact gl (Or.inr (Or.inl h1)) ⟨u, u1, u2⟩
  · exact gl (Or.inr (Or.inr h1)) ⟨u, u1, u2⟩

/-! ## The four turned frames -/

/-- the side labels and the signs of the diagonals -/
structure Sds (X : Finset V5) (C : V5 → V4) (p q : V5) (tp tq : V5 → V5 → Prop) (a b c d : V5) (l0 l1 l2 l3 : ℕ) (ac bd : Bool) : Prop where
  e0 : ELab X C p q tp tq a b c l0
  e1 : ELab X C p q tp tq b c d l1
  e2 : ELab X C p q tp tq c d a l2
  e3 : ELab X C p q tp tq d a b l3
  ac : ac = true ↔ Pos C {p, q, a, c} b
  bd : bd = true ↔ Pos C {p, q, b, d} a

lemma Rel.sds {L : NL} (R : Rel X C p q tp tq a b c d L) : Sds X C p q tp tq a b c d L.l0 L.l1 L.l2 L.l3 L.ac L.bd := ⟨R.e0, R.e1, R.e2, R.e3, R.ac, R.bd⟩

variable {l0 l1 l2 l3 : ℕ} {ac bd : Bool}

lemma Sds.v0 (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) : VwA X C p q tp tq a b c d l0 l1 ac := ⟨S.e0, S.e1, S.ac⟩

include hX gn in
lemma Sds.v1 (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) (h : Fm ω X p q a b c d) (hpq : p ≠ q) : VwA X C p q tp tq c d a b l2 l3 (!ac) :=
  ⟨S.e2, S.e3, by rw [swap3 p q a c, h.opp hX gn hpq, ← S.ac]; cases ac <;> simp⟩

lemma Sds.v2 (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) : VwA X C q p tq tp d a b c (sw l3) (sw l0) bd :=
  ⟨S.e3.exch, S.e0.exch, by rw [swap2, swap3 p q b d]; exact S.bd⟩

include hX gn in
lemma Sds.v3 (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) (h : Fm ω X p q a b c d) (hpq : p ≠ q) : VwA X C q p tq tp b c d a (sw l1) (sw l2) (!bd) :=
  ⟨S.e1.exch, S.e2.exch, by
    have := h.rot.opp hX gn hpq.symm
    rw [swap2] at this ⊢
    have k := S.bd
    rw [this] at k; revert k; cases bd <;> simp⟩

lemma Sds.le (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) : l0 ≤ 4 ∧ l1 ≤ 4 ∧ l2 ≤ 4 ∧ l3 ≤ 4 := ⟨S.e0.le, S.e1.le, S.e2.le, S.e3.le⟩

include hX h8 hall in
lemma sds_ex (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) : ∃ l0 l1 l2 l3 ac bd, Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd := by
  have s := h.six hX hpq
  obtain ⟨l0, e0⟩ := elab_ex hX h8 hall hr hpq h.ball (x := a) (y := b) (z := c) (by simp) (by simp) s.ab
    (by simp [s.hc, Ne.symm s.pc, Ne.symm s.qc, Ne.symm s.ac, Ne.symm s.bc])
  obtain ⟨l1, e1⟩ := elab_ex hX h8 hall hr hpq h.ball (x := b) (y := c) (z := d) (by simp) (by simp) s.bc
    (by simp [s.hd, Ne.symm s.pd, Ne.symm s.qd, Ne.symm s.bd, Ne.symm s.cd])
  obtain ⟨l2, e2⟩ := elab_ex hX h8 hall hr hpq h.ball (x := c) (y := d) (z := a) (by simp) (by simp) s.cd
    (by simp [s.ha, Ne.symm s.pa, Ne.symm s.qa, s.ac, s.ad])
  obtain ⟨l3, e3⟩ := elab_ex hX h8 hall hr hpq h.ball (x := d) (y := a) (z := b) (by simp) (by simp) (Ne.symm s.ad)
    (by simp [s.hb, Ne.symm s.pb, Ne.symm s.qb, Ne.symm s.ab, s.bd])
  obtain ⟨ac, h1⟩ := exists_flag (Pos C {p, q, a, c} b)
  obtain ⟨bd, h2⟩ := exists_flag (Pos C {p, q, b, d} a)
  exact ⟨l0, l1, l2, l3, ac, bd, e0, e1, e2, e3, h1, h2⟩

/-- the four faces of a clean tetrahedron -/
lemma CleanAt.faces (h4 : ({a, b, c, d} : Finset V5).card = 4) (hc : CleanAt X C p q {a, b, c, d}) :
    (insert p ({a, b, c} : Finset V5) ∈ fan X q p → Clean X C q (insert p {a, b, c})) ∧ (insert p ({c, d, a} : Finset V5) ∈ fan X q p → Clean X C q (insert p {c, d, a})) ∧
    (insert q ({d, a, b} : Finset V5) ∈ fan X p q → Clean X C p (insert q {d, a, b})) ∧ (insert q ({b, c, d} : Finset V5) ∈ fan X p q → Clean X C p (insert q {b, c, d})) := by
  obtain ⟨e1, e2, e3, e4⟩ := er_d h4
  have k1 := (hc d (by simp)).2; have k2 := (hc b (by simp)).2; have k3 := (hc c (by simp)).1; have k4 := (hc a (by simp)).1
  rw [e1] at k1; rw [e2] at k2; rw [e3] at k3; rw [e4] at k4
  exact ⟨k1, k2, k3, k4⟩

include hX h8 hall gn in
/-- numbers for the faces 1, 2, 3 -/
lemma faces123 (hw : ω * ω = 1) (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) (hc : CleanAt X C p q {a, b, c, d})
    (S : Sds X C p q tp tq a b c d l0 l1 l2 l3 ac bd) : ∃ f1 s1 f2 s2 f3 s3, f1 ≠ 0 ∧ f2 ≠ 0 ∧ f3 ≠ 0 ∧ s1 ≤ 3 ∧ s2 ≤ 3 ∧ s3 ≤ 3 ∧
      okF f1 (sq l2) (sq l3) (isP l2) (isP l3) (ac, neQ l2, neQ l3) = true ∧ okF f2 (sp l3) (sp l0) (isQ l3) (isQ l0) (!bd, neP l3, neP l0) = true ∧
      okF f3 (sp l1) (sp l2) (isQ l1) (isQ l2) (bd, neP l1, neP l2) = true ∧
      FLab X C p q q p {c, d, a} b f1 s1 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a d u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c d u) ∧
      FLab X C p q p q {d, a, b} c f2 s2 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b a u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d a u) ∧
      FLab X C p q p q {b, c, d} a f3 s3 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d c u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b c u) := by
  obtain ⟨_, c1, c2, c3⟩ := hc.faces h.card
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  have w' : -ω * -ω = 1 := by linarith
  have w'' : - -ω * - -ω = 1 := by linarith
  have w3 : - - -ω * - - -ω = 1 := by linarith
  obtain ⟨f1, s1, a1, a2, a3, a4⟩ := face_ex hX h8 hall gn w'' hr h.ac.bd hpq (S.v1 hX gn h hpq) c1
  obtain ⟨f2, s2, b1, b2, b3, b4⟩ := face_ex hX h8 hall gn w3 hr.exch h.rot.ac.bd hpq.symm S.v2 c2
  obtain ⟨f3, s3, d1, d2, d3, d4⟩ := face_ex hX h8 hall gn w' hr.exch h.rot hpq.symm (S.v3 hX gn h hpq) c3
  obtain ⟨u1, u2, _, u4⟩ := sq_sw l0 m0
  obtain ⟨v1, v2, _, v4⟩ := sq_sw l1 m1
  obtain ⟨w1, w2, _, w4⟩ := sq_sw l2 m2
  obtain ⟨x1, x2, _, x4⟩ := sq_sw l3 m3
  rw [Bool.not_not] at a3 d3
  rw [x1, x2, x4, u1, u2, u4] at b3
  rw [v1, v2, v4, w1, w2, w4] at d3
  exact ⟨f1, s1, f2, swS s2, f3, swS s3, a1, b1, d1, a2, (swS_swS s2 b2).2, (swS_swS s3 d2).2, a3, b3, d3, a4, b4.exch, d4.exch⟩

variable {p0 q0 : V5}

include hX h8 hall gn in
/-- **every clean tetrahedron of the ball has a well formed label** -/
theorem rel_exists (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (hw : ω * ω = 1) (h : Fm ω X p q a b c d)
    (hc : CleanAt X C p q {a, b, c, d}) :
    ∃ L, Rel X C p q tp tq a b c d L ∧ okL L = true ∧ L.f0 ≠ 0 ∧ L.f1 ≠ 0 ∧ L.f2 ≠ 0 ∧ L.f3 ≠ 0 := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  obtain ⟨l0, l1, l2, l3, ac, bd, S⟩ := sds_ex hX h8 hall hr h hpq
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨f1, s1, f2, s2, f3, s3, a1, a2, a3, t1, t2, t3, k1, k2, k3, g1, g2, g3⟩ := faces123 hX h8 hall gn hw hr h hpq hc S
  obtain ⟨f0, s0, a0, t0, k0, g0⟩ := face_ex hX h8 hall gn hw hr h hpq S.v0 (hc.faces h.card).1
  refine ⟨⟨l0, l1, l2, l3, ac, bd, f0, f1, f2, f3, s0, s1, s2, s3⟩, ⟨S.e0, S.e1, S.e2, S.e3, S.ac, S.bd, g0, g1, g2, g3⟩, ?_, a0, a1, a2, a3⟩
  simp only [okL, Bool.and_eq_true, Nat.ble_eq, ng0, ng1, ng2, ng3]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, t0⟩, t1⟩, t2⟩, t3⟩, k0⟩, k1⟩, k2⟩, k3⟩

include hX h8 hall gn in
/-- the same with face 0 as entry -/
theorem rel_exists_entry (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (hw : ω * ω = 1) (h : Fm ω X p q a b c d)
    (hc : CleanAt X C p q {a, b, c, d}) (ht : tp a b) :
    ∃ L, Rel X C p q tp tq a b c d L ∧ okL L = true ∧ L.f0 = 0 ∧ L.f1 ≠ 0 ∧ L.f2 ≠ 0 ∧ L.f3 ≠ 0 ∧ (L.l0 = 1 ∨ L.l0 = 2) := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  obtain ⟨l0, l1, l2, l3, ac, bd, S⟩ := sds_ex hX h8 hall hr h hpq
  have s := h.six hX hpq
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨f1, s1, f2, s2, f3, s3, a1, a2, a3, t1, t2, t3, k1, k2, k3, g1, g2, g3⟩ := faces123 hX h8 hall gn hw hr h hpq hc S
  obtain ⟨s0, hs⟩ := slab_ex (C := C) (p := p) (q := q) {a, b, c}
  have t0 : s0 ≤ 3 := by have := hs.1; omega
  have e := isP_of hX h8 hall hr gn h.ball hpq (by simp) (by simp) (by simp) s.ab (Ne.symm s.ac) (Ne.symm s.bc) S.e0 ht
  refine ⟨⟨l0, l1, l2, l3, ac, bd, 0, f1, f2, f3, s0, s1, s2, s3⟩, ⟨S.e0, S.e1, S.e2, S.e3, S.ac, S.bd, Or.inl ⟨rfl, hs⟩, g1, g2, g3⟩, ?_, rfl, a1, a2, a3,
    e.imp And.left And.left⟩
  simp only [okL, Bool.and_eq_true, Nat.ble_eq, ng0, ng1, ng2, ng3]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, t0⟩, t1⟩, t2⟩, t3⟩, rfl⟩, k1⟩, k2⟩, k3⟩

include hX h8 hall gn in
/-- **the weight of a tetrahedron is the weight of its label** -/
theorem node_wt (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hc : CleanAt X C p q {a, b, c, d}) (h0 : L.f0 = 0 → ∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q)
    (h1 : L.f1 ≠ 0) (h2 : L.f2 ≠ 0) (h3 : L.f3 ≠ 0) : nWt X C p q {a, b, c, d} = wN L := by
  classical
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have s := h.six hX hpq
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨c0, c1, c2, c3⟩ := hc.faces h.card
  have w0 := face_wt hX h8 hall gn hr h hpq S.v0 c0 R.g0 h0
  have w1 := face_wt hX h8 hall gn hr h.ac.bd hpq (S.v1 hX gn h hpq) c1 R.g1 (fun e => absurd e h1)
  have w2 := face_wt hX h8 hall gn hr.exch h.rot.ac.bd hpq.symm S.v2 c2 R.g2.exch (fun e => absurd e h2)
  have w3 := face_wt hX h8 hall gn hr.exch h.rot hpq.symm (S.v3 hX gn h hpq) c3 R.g3.exch (fun e => absurd e h3)
  obtain ⟨_, u2, u3, _⟩ := sq_sw L.l0 m0
  obtain ⟨_, v2, v3, _⟩ := sq_sw L.l1 m1
  obtain ⟨_, x2, x3, _⟩ := sq_sw L.l2 m2
  obtain ⟨_, y2, y3, _⟩ := sq_sw L.l3 m3
  rw [u2, u3, y2, y3] at w2
  rw [Bool.not_not, v2, v3, x2, x3] at w3
  rw [Bool.not_not] at w1
  obtain ⟨e1, e2, e3, e4⟩ := er_d h.card
  have key : nWt X C p q {a, b, c, d} = wF L.f3 (nz L.l1 + nz L.l2) (nn3 (ng3 L)) + (wF L.f1 (nz L.l2 + nz L.l3) (nn3 (ng1 L)) +
      (wF L.f2 (nz L.l3 + nz L.l0) (nn3 (ng2 L)) + wF L.f0 (nz L.l0 + nz L.l1) (nn3 (ng0 L)))) := by
    unfold nWt
    rw [sum_insert (by simp [s.ab, s.ac, s.ad]), sum_insert (by simp [s.bc, s.bd]), sum_insert (by simp [s.cd]), sum_singleton, e1, e2, e3, e4]
    unfold ng0 ng1 ng2 ng3
    rw [← w0.2, ← w1.2, ← w2.2, ← w3.2]
    have z0 := w0.1; have z1 := w1.1; have z2 := w2.1; have z3 := w3.1
    linarith
  rw [key]; unfold wN; ring

include hX h8 hall gn in
/-- common part of the eight statements about neighbours: frame turned so that the glued face is `abc` with diagonal `ab` -/
lemma child_core (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y s : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hs : SLab C p q {a, b, c} s) {u : V5} (k : ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c b u) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X q p a c b u) ∧ Role X C p0 q0 q p tq tp ∧ tq a c ∧
      ∀ L', Rel X C q p tq tp a c b u L' → L'.f0 = 0 → bas L' = cbQ x y s (!t) := by
  obtain ⟨κ, hr⟩ := hR.ro
  obtain ⟨ω', w, k⟩ := k
  obtain ⟨_, h2, h3⟩ := face_child hX h8 hall gn hr h hpq V hs k
  exact ⟨⟨ω', w, k⟩, hR.exch, h2, h3⟩

omit h8 hall gn hX in
lemma flab3 {e r w : V5} {τ : Finset V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) (hn : n = 3) :
    SLab C p q τ s ∧ ∃ u, u ≠ w ∧ insert u τ ∈ ball X p q ∧ f1 u := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | omega
omit h8 hall gn hX in
lemma flab4 {e r w : V5} {τ : Finset V5} {n s : ℕ} {f1 f2 : V5 → Prop} (h : FLab X C p q e r τ w n s f1 f2) (hn : n = 4) :
    SLab C p q τ s ∧ ∃ u, u ≠ w ∧ insert u τ ∈ ball X p q ∧ f2 u := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | omega

omit h8 hall gn hX in
lemma set_rev (a b c : V5) : ({c, b, a} : Finset V5) = {a, b, c} := by ext z; simp only [mem_insert, mem_singleton]; tauto

include hX h8 hall gn in
theorem child0_3 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f0 = 3) {u : V5} (hu : u ≠ d) (bu : insert u ({a, b, c} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X q p a c b u) ∧ Role X C p0 q0 q p tq tp ∧ tq a c ∧
      ∀ L', Rel X C q p tq tp a c b u L' → L'.f0 = 0 → bas L' = cb0 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab3 R.g0 hf
  obtain rfl := nb_uniq hX h8 h hpq hu v1 bu v2
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR h hpq S.v0 hs v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  unfold cb0; rw [hf]; rfl

include hX h8 hall gn in
theorem child0_4 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f0 = 4) {u : V5} (hu : u ≠ d) (bu : insert u ({a, b, c} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X q p c a b u) ∧ Role X C p0 q0 q p tq tp ∧ tq c a ∧
      ∀ L', Rel X C q p tq tp c a b u L' → L'.f0 = 0 → bas L' = cb0 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab4 R.g0 hf
  obtain rfl := nb_uniq hX h8 h hpq hu v1 bu v2
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR h.ac hpq (S.v0.flip hX hr h hpq) (by rw [set_rev]; exact hs) v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  unfold cb0; rw [hf]; rfl

include hX h8 hall gn in
theorem child1_3 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f1 = 3) {u : V5} (hu : u ≠ b) (bu : insert u ({c, d, a} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X q p c a d u) ∧ Role X C p0 q0 q p tq tp ∧ tq c a ∧
      ∀ L', Rel X C q p tq tp c a d u L' → L'.f0 = 0 → bas L' = cb1 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab3 R.g1 hf
  obtain rfl := nb_uniq hX h8 h.ac.bd hpq hu v1 bu v2
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR h.ac.bd hpq (S.v1 hX gn h hpq) hs v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  unfold cb1; rw [Bool.not_not, hf]; rfl

include hX h8 hall gn in
theorem child1_4 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f1 = 4) {u : V5} (hu : u ≠ b) (bu : insert u ({c, d, a} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X q p a c d u) ∧ Role X C p0 q0 q p tq tp ∧ tq a c ∧
      ∀ L', Rel X C q p tq tp a c d u L' → L'.f0 = 0 → bas L' = cb1 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab4 R.g1 hf
  obtain rfl := nb_uniq hX h8 h.ac.bd hpq hu v1 bu v2
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR h.ac.bd.ac hpq ((S.v1 hX gn h hpq).flip hX hr h.ac.bd hpq) (by rw [set_rev]; exact hs) v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  unfold cb1; rw [Bool.not_not, hf]; rfl

include hX h8 hall gn in
theorem child2_3 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f2 = 3) {u : V5} (hu : u ≠ c) (bu : insert u ({d, a, b} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X p q d b a u) ∧ Role X C p0 q0 p q tp tq ∧ tp d b ∧
      ∀ L', Rel X C p q tp tq d b a u L' → L'.f0 = 0 → bas L' = cb2 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab3 R.g2 hf
  obtain rfl := nb_uniq hX h8 h.rot.ac.bd hpq.symm hu v1 (by rw [ball_comm]; exact bu) (by rw [ball_comm]; exact v2)
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR.exch h.rot.ac.bd hpq.symm S.v2 hs.exch v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  have sl : L.s2 ≤ 3 := by have := hs.1; omega
  rw [cb_sw _ (by assumption) _ (by assumption) _ sl]
  unfold cb2; rw [hf]; rfl

include hX h8 hall gn in
theorem child2_4 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f2 = 4) {u : V5} (hu : u ≠ c) (bu : insert u ({d, a, b} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X p q b d a u) ∧ Role X C p0 q0 p q tp tq ∧ tp b d ∧
      ∀ L', Rel X C p q tp tq b d a u L' → L'.f0 = 0 → bas L' = cb2 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab4 R.g2 hf
  obtain rfl := nb_uniq hX h8 h.rot.ac.bd hpq.symm hu v1 (by rw [ball_comm]; exact bu) (by rw [ball_comm]; exact v2)
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR.exch h.rot.ac.bd.ac hpq.symm (S.v2.flip hX hr.exch h.rot.ac.bd hpq.symm) (by rw [set_rev]; exact hs.exch) v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  have sl : L.s2 ≤ 3 := by have := hs.1; omega
  rw [cb_sw _ (by assumption) _ (by assumption) _ sl]
  unfold cb2; rw [hf]; rfl

include hX h8 hall gn in
theorem child3_3 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f3 = 3) {u : V5} (hu : u ≠ a) (bu : insert u ({b, c, d} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X p q b d c u) ∧ Role X C p0 q0 p q tp tq ∧ tp b d ∧
      ∀ L', Rel X C p q tp tq b d c u L' → L'.f0 = 0 → bas L' = cb3 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab3 R.g3 hf
  obtain rfl := nb_uniq hX h8 h.rot hpq.symm hu v1 (by rw [ball_comm]; exact bu) (by rw [ball_comm]; exact v2)
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR.exch h.rot hpq.symm (S.v3 hX gn h hpq) hs.exch v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  have sl : L.s3 ≤ 3 := by have := hs.1; omega
  rw [cb_sw _ (by assumption) _ (by assumption) _ sl]
  unfold cb3; rw [Bool.not_not, hf]; rfl

include hX h8 hall gn in
theorem child3_4 (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq0 : p0 ≠ q0) (hR : Role X C p0 q0 p q tp tq) (h : Fm ω X p q a b c d) {L : NL}
    (R : Rel X C p q tp tq a b c d L) (hf : L.f3 = 4) {u : V5} (hu : u ≠ a) (bu : insert u ({b, c, d} : Finset V5) ∈ ball X p q) :
    (∃ ω', ω' * ω' = 1 ∧ Fm ω' X p q d b c u) ∧ Role X C p0 q0 p q tp tq ∧ tp d b ∧
      ∀ L', Rel X C p q tp tq d b c u L' → L'.f0 = 0 → bas L' = cb3 L := by
  obtain ⟨_, _, hpq⟩ := hR.ends hp hq hpq0
  obtain ⟨κ, hr⟩ := hR.ro
  have S := R.sds
  obtain ⟨m0, m1, m2, m3⟩ := S.le
  obtain ⟨hs, v, v1, v2, v3⟩ := flab4 R.g3 hf
  obtain rfl := nb_uniq hX h8 h.rot hpq.symm hu v1 (by rw [ball_comm]; exact bu) (by rw [ball_comm]; exact v2)
  obtain ⟨k1, k2, k3, k4⟩ := child_core hX h8 hall gn hR.exch h.rot.ac hpq.symm ((S.v3 hX gn h hpq).flip hX hr.exch h.rot hpq.symm) (by rw [set_rev]; exact hs.exch) v3
  refine ⟨k1, k2, k3, fun L' r e => ?_⟩
  rw [k4 L' r e]
  have sl : L.s3 ≤ 3 := by have := hs.1; omega
  rw [cb_sw _ (by assumption) _ (by assumption) _ sl]
  unfold cb3; rw [Bool.not_not, hf]; rfl

end
end Shapes.P707
#print axioms Shapes.P707.rel_exists
#print axioms Shapes.P707.rel_exists_entry
#print axioms Shapes.P707.node_wt
#print axioms Shapes.P707.child0_3
#print axioms Shapes.P707.child3_4
