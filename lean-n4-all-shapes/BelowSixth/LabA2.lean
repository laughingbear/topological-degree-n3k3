import BelowSixth.LabA

/-!
# P707, step 3: labels of real tetrahedra, part 2: one face
Everything is proved for the face `abc` of a frame; the other faces follow by turning the frame.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {κ : Prop}

/-- labels of the sides `ab`, `bc` and of the diagonal `ac` -/
structure VwA (X : Finset V5) (C : V5 → V4) (p q : V5) (tp tq : V5 → V5 → Prop) (a b c d : V5) (x y : ℕ) (t : Bool) : Prop where
  E1 : ELab X C p q tp tq a b c x
  E2 : ELab X C p q tp tq b c d y
  D : t = true ↔ Pos C {p, q, a, c} b

/-! ## Weight of a clean fan triangle -/

lemma subA (p a b c : V5) : ({p, a, b} : Finset V5) ⊆ insert p {a, b, c} := by
  intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; tauto
lemma subB (p a b c : V5) : ({p, b, c} : Finset V5) ⊆ insert p {a, b, c} := by
  intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; tauto

lemma exists_flag (P : Prop) : ∃ b : Bool, b = true ↔ P := by
  classical exact ⟨decide P, decide_eq_true_iff⟩

/-- the weight of a clean triangle, with the hidden face as a Boolean -/
lemma wt_of {T τ : Finset V5} {hh : Bool} (hc : Clean X C q T) (T0 : T.erase p = τ) (H : hh = true ↔ IsFacet X (insert q τ)) :
    (Pat5 C (insert q T) → wt X C q p T = if hh = true then (if innerSides X q p T = 3 then 3 else 0)
        else (if innerSides X q p T = 1 then 32 else if innerSides X q p T = 2 then 25 else if innerSides X q p T = 3 then 23 else 0)) ∧
      (¬ Pat5 C (insert q T) → Pat1 C (insert q T) p → wt X C q p T = if hh = true then -21 else 2) ∧
      (¬ Pat5 C (insert q T) → ¬ Pat1 C (insert q T) p → wt X C q p T = if innerSides X q p T = 2 then 19 else 16) := by
  unfold wt
  rw [ite_eq_left hc, T0]
  refine ⟨fun h => ?_, fun h k => ?_, fun h k => ?_⟩
  · rw [ite_eq_left h]
    cases hh with
    | true => rw [ite_eq_left (H.mp rfl), ite_eq_left rfl]
    | false => rw [ite_eq_right (fun k => by have := H.mpr k; cases this), ite_eq_right (show ¬ (false = true) by decide)]
  · rw [ite_eq_right h, ite_eq_left k]
    cases hh with
    | true => rw [ite_eq_left (H.mp rfl), ite_eq_left rfl]
    | false => rw [ite_eq_right (fun k => by have := H.mpr k; cases this), ite_eq_right (show ¬ (false = true) by decide)]
  · rw [ite_eq_right h, ite_eq_right k]

set_option maxHeartbeats 2000000 in
theorem clean_wt (h : [p, q, a, b, c].Nodup) (hc : Clean X C q (insert p {a, b, c})) (gd : ¬ IsFacet X {p, q, a, c}) {b1 b2 b3 fa fc hh : Bool}
    (B1 : b1 = true ↔ ¬ Pos C {p, q, b, c} a) (B2 : b2 = true ↔ ¬ Pos C {p, q, a, c} b) (B3 : b3 = true ↔ ¬ Pos C {p, q, a, b} c)
    (Fa : fa = true ↔ IsFacet X {p, q, b, c}) (Fc : fc = true ↔ IsFacet X {p, q, a, b}) (H : hh = true ↔ IsFacet X (insert q {a, b, c})) :
    (fa = true → b1 = false) ∧ (fc = true → b3 = false) ∧ nn3 (b2, b3, b1) ≠ 1 ∧ (nn3 (b2, b3, b1) = 2 → hh = false) ∧
      wt X C q p (insert p {a, b, c}) = wF (cond hh 2 1) (cond fc 0 1 + cond fa 0 1) (nn3 (b2, b3, b1)) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false, List.nodup_nil, and_true] at h
  obtain ⟨⟨pq, pa, pb, pc⟩, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩ := h
  set T : Finset V5 := insert p {a, b, c} with hT
  have T0 : T.erase p = {a, b, c} := by rw [hT, erase_insert (by simp [pa, pb, pc])]
  have Ta : insert q (T.erase a) = {p, q, b, c} := by ext z; simp only [hT, mem_insert, mem_erase, mem_singleton]; grind
  have Tb : insert q (T.erase b) = {p, q, a, c} := by ext z; simp only [hT, mem_insert, mem_erase, mem_singleton]; grind
  have Tc : insert q (T.erase c) = {p, q, a, b} := by ext z; simp only [hT, mem_insert, mem_erase, mem_singleton]; grind
  have qT : q ∉ T := by simp [hT, Ne.symm pq, qa, qb, qc]
  have S : ∀ v ∈ T, (insert q T).erase v = insert q (T.erase v) := fun v hv => by
    rw [erase_insert_of_ne (fun e : q = v => qT (by rw [e]; exact hv))]
  have ps : ∀ v ∈ T, v ∈ posSet C (insert q T) ↔ Pos C (insert q (T.erase v)) v := fun v hv => by
    unfold posSet; rw [mem_filter, S v hv]; simp [hv]
  have mp : p ∈ T := by simp [hT]
  have ma : a ∈ T := by simp [hT]
  have mb : b ∈ T := by simp [hT]
  have mc : c ∈ T := by simp [hT]
  have pa' := ps a ma; have pb' := ps b mb; have pc' := ps c mc
  rw [Ta] at pa'; rw [Tb] at pb'; rw [Tc] at pc'
  -- number of inner sides
  have inn : innerSides X q p T = 1 + (cond fc 0 1 + cond fa 0 1) := by
    unfold innerSides
    rw [T0, card_filter, sum_insert (by simp [ab, ac]), sum_insert (by simp [bc]), sum_singleton, Ta, Tb, Tc, ← Fa, ← Fc, ite_eq_left gd]
    cases fa <;> cases fc <;> simp
  obtain ⟨w5, w1, w0⟩ := wt_of hc T0 H
  rcases hc with h5 | ⟨w, hw1, hw2, hw3⟩
  · have al : ∀ v ∈ T, v ∈ posSet C (insert q T) := fun v hv => by unfold Pat5 at h5; rw [h5]; exact mem_insert_of_mem hv
    have e1 : b1 = false := by have := pa'.mp (al a ma); cases b1 <;> simp_all
    have e2 : b2 = false := by have := pb'.mp (al b mb); cases b2 <;> simp_all
    have e3 : b3 = false := by have := pc'.mp (al c mc); cases b3 <;> simp_all
    subst e1 e2 e3
    refine ⟨fun _ => rfl, fun _ => rfl, by decide, fun h => absurd h (by decide), ?_⟩
    rw [w5 h5, inn]
    cases hh <;> cases fa <;> cases fc <;> decide
  · have n5 : ¬ Pat5 C (insert q T) := fun h => by
      unfold Pat5 at h; unfold Pat1 at hw2; rw [hw2] at h
      have : q ∈ ({w} : Finset V5) := by rw [h]; exact mem_insert_self _ _
      exact qT (by rwa [mem_singleton.mp this])
    have mw : ∀ v, v ∈ posSet C (insert q T) ↔ v = w := fun v => by unfold Pat1 at hw2; rw [hw2, mem_singleton]
    have P1 : Pat1 C (insert q T) p ↔ p = w := by
      unfold Pat1 at hw2 ⊢; rw [hw2, singleton_inj, eq_comm]
    rw [mw] at pa' pb' pc'
    have ga := hw3 a ma; have gc := hw3 c mc; have gp := hw3 p mp
    rw [Ta, ← Fa] at ga; rw [Tc, ← Fc] at gc; rw [T0, ← H] at gp
    rw [← pa'] at B1; rw [← pb'] at B2; rw [← pc'] at B3
    have w1 := w1 n5
    have w0 := w0 n5
    rw [P1] at w1 w0
    rw [inn] at w0
    have cases4 : w = p ∨ w = a ∨ w = b ∨ w = c := by simpa [hT] using hw1
    rcases cases4 with rfl | rfl | rfl | rfl
    · have e1 := B1.mpr (Ne.symm pa); have e2 := B2.mpr (Ne.symm pb); have e3 := B3.mpr (Ne.symm pc)
      have g1 := ga (Ne.symm pa); have g3 := gc (Ne.symm pc)
      simp only [Bool.not_eq_true] at g1 g3
      subst e1 e2 e3 g1 g3
      rw [w1 rfl]; cases hh <;> simp <;> decide
    · have e1 : b1 = false := by cases b1 <;> simp_all
      have e2 := B2.mpr (Ne.symm ab); have e3 := B3.mpr (Ne.symm ac)
      have g3 := gc (Ne.symm ac); have g0 := gp pa
      simp only [Bool.not_eq_true] at g3 g0
      subst e1 e2 e3 g3 g0
      rw [w0 pa]; cases fa <;> simp <;> decide
    · have e2 : b2 = false := by cases b2 <;> simp_all
      have e1 := B1.mpr ab; have e3 := B3.mpr (Ne.symm bc)
      have g1 := ga ab; have g3 := gc (Ne.symm bc); have g0 := gp pb
      simp only [Bool.not_eq_true] at g1 g3 g0
      subst e1 e2 e3 g1 g3 g0
      rw [w0 pb]; simp <;> decide
    · have e3 : b3 = false := by cases b3 <;> simp_all
      have e1 := B1.mpr ac; have e2 := B2.mpr bc
      have g1 := ga ac; have g0 := gp pc
      simp only [Bool.not_eq_true] at g1 g0
      subst e1 e2 e3 g1 g0
      rw [w0 pc]; cases fc <;> simp <;> decide

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)

include hX h8 hall in
lemma inS_ex (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : V5} (hx : x ∈ ({a, b, c, d} : Finset V5)) (hy : y ∈ ({a, b, c, d} : Finset V5)) (hxy : x ≠ y)
    (k : InS X p q x y) (k' : InS X q p x y) : False := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX h.ball h.card
  exact inS_excl hX h8 hall hp hq hpq (sX hx) (sX hy) hxy (fun e => hpS (e ▸ hx)) (fun e => hpS (e ▸ hy)) (fun e => hqS (e ▸ hx)) (fun e => hqS (e ▸ hy)) k k'

include hX h8 hall gn in
/-- uniqueness for the sides of a frame -/
lemma uniq_in (hr : Ro X C κ p q tp tq) {S : Finset V5} (hS : S ∈ ball X p q) (hpq : p ≠ q) {x y z : V5} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y)
    (h1 : z ≠ x) (h2 : z ≠ y) {n m : ℕ} (h : ELab X C p q tp tq x y z n) (k : ELab X C p q tp tq x y z m) : n = m := by
  obtain ⟨sX, _, hp, hpS, hq, hqS, _⟩ := (mem_ball_iff hX).mp hS
  refine ELab.uniq hX h8 hall gn hr hp hq hpq (sX hx) (sX hy) hxy (fun e => hpS (e ▸ hx)) (fun e => hpS (e ▸ hy)) (fun e => hqS (e ▸ hx)) (fun e => hqS (e ▸ hy)) ?_ h k
  rw [mem_sdiff]; refine ⟨sX hz, ?_⟩
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨fun e => hpS (e ▸ hz), fun e => hqS (e ▸ hz), h1, h2⟩

include hX in
/-- a `q`-face is no triangle of the fan at `p` -/
lemma Fm.not_fan (h : Fm ω X p q a b c d) (hpq : p ≠ q) : insert q ({a, b, c} : Finset V5) ∉ hole X p := by
  intro hT
  have s := h.six hX hpq
  obtain ⟨_, _, _, y, y0, y1, y2⟩ := mem_hole.mp hT
  have r := h.rel hX hpq y
  rw [y0 q (by simp), y0 a (by simp), y0 b (by simp), y0 c (by simp)] at r
  have k0 := mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.qq) (y1 p (by simp))
  have k2 := mul_pos h.abc (y2 d s.hd (by simp [Ne.symm s.qd, Ne.symm s.ad, Ne.symm s.bd, Ne.symm s.cd]) (by simp [Ne.symm s.pd]))
  linarith

/-- label of a side of a border `q`-face -/
lemma border_side (hr : Ro X C κ p q tp tq) {x y z : V5} {n : ℕ} {f g : Bool} (f1 : f = true ↔ IsFacet X {p, q, x, y}) (g1 : g = true ↔ ¬ Pos C {p, q, x, y} z)
    (fg : f = true → g = false) (hT : ∃ T ∈ hole X q, ({p, x, y} : Finset V5) ⊆ T)
    (u : ∀ m, ELab X C p q tp tq x y z m → n = m) : sq n = true ∧ neQ n = g ∧ nz n = cond f 0 1 := by
  cases f with
  | true =>
    have gf := fg rfl
    subst gf
    have := u 0 (Or.inl ⟨rfl, f1.mp rfl, by simpa using g1⟩)
    subst this; decide
  | false =>
    have nf : ¬ IsFacet X {p, q, x, y} := fun h => by have := f1.mpr h; cases this
    have i : tq x y := (hr.Q x y).mpr (Or.inl ⟨by rwa [swap2], hT⟩)
    cases g with
    | true => have := u 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, g1.mp rfl⟩)))); subst this; decide
    | false => have := u 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, i, by simpa using g1⟩)))); subst this; decide

omit hX h8 hall gn in
lemma okF_fin : ∀ hh g1 g2 u1 u2 u3 : Bool, nn3 (u1, u2, u3) ≠ 1 → (nn3 (u1, u2, u3) = 2 → hh = false) →
    okF (cond hh 2 1) true true g1 g2 (u1, u2, u3) = true := by decide

include hX h8 hall gn in
/-- **a border face**: its labels are allowed, and its weight is the one of the table -/
theorem face_border (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hT : insert p ({a, b, c} : Finset V5) ∈ fan X q p) (hc : Clean X C q (insert p {a, b, c})) {hh : Bool}
    (H : hh = true ↔ IsFacet X (insert q {a, b, c})) (g1 g2 : Bool) :
    okF (cond hh 2 1) (sq x) (sq y) g1 g2 (!t, neQ x, neQ y) = true ∧
      wt X C q p (insert p {a, b, c}) = wF (cond hh 2 1) (nz x + nz y) (nn3 (!t, neQ x, neQ y)) := by
  have s := h.six hX hpq
  obtain ⟨fa, Fa⟩ := exists_flag (IsFacet X {p, q, b, c})
  obtain ⟨fc, Fc⟩ := exists_flag (IsFacet X {p, q, a, b})
  obtain ⟨b1, B1⟩ := exists_flag (¬ Pos C {p, q, b, c} a)
  obtain ⟨b3, B3⟩ := exists_flag (¬ Pos C {p, q, a, b} c)
  have B2 : (!t) = true ↔ ¬ Pos C {p, q, a, c} b := by rw [← V.D]; cases t <;> simp
  obtain ⟨k1, k2, k3, k4, k5⟩ := clean_wt (by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false, List.nodup_nil, and_true]
    exact ⟨⟨s.pq, s.pa, s.pb, s.pc⟩, ⟨s.qa, s.qb, s.qc⟩, ⟨s.ab, s.ac⟩, s.bc⟩) hc (h.diag hX hall hpq).1 B1 B2 B3 Fa Fc H
  have hT' := (mem_fan.mp hT).1
  obtain ⟨x1, x2, x3⟩ := border_side hr Fc B3 k2 ⟨_, hT', subA p a b c⟩
    (fun m hm => uniq_in hX h8 hall gn hr h.ball hpq (by simp) (by simp) (by simp) s.ab (Ne.symm s.ac) (Ne.symm s.bc) V.E1 hm)
  obtain ⟨y1, y2, y3⟩ := border_side hr Fa B1 k1 ⟨_, hT', subB p a b c⟩
    (fun m hm => uniq_in hX h8 hall gn hr h.ball hpq (by simp) (by simp) (by simp) s.bc s.ab s.ac (V.E2.seen (h.sames hX hpq).2) hm)
  rw [x1, x2, x3, y1, y2, y3]
  exact ⟨okF_fin _ _ _ _ _ _ k3 k4, k5⟩

include hX h8 hall in
/-- type of a side that is the diagonal of the neighbour -/
lemma isP_of (hr : Ro X C κ p q tp tq) (gn : Gen4 X C) {S : Finset V5} (hS : S ∈ ball X p q) (hpq : p ≠ q) {x y z : V5} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y)
    (h1 : z ≠ x) (h2 : z ≠ y) {n : ℕ} (h : ELab X C p q tp tq x y z n) (ht : tp x y) :
    (n = 1 ∧ Pos C {p, q, x, y} z) ∨ (n = 2 ∧ ¬ Pos C {p, q, x, y} z) := by
  by_cases g : Pos C {p, q, x, y} z
  · exact Or.inl ⟨uniq_in hX h8 hall gn hr hS hpq hx hy hz hxy h1 h2 h (Or.inr (Or.inl ⟨rfl, ht, g⟩)), g⟩
  · exact Or.inr ⟨uniq_in hX h8 hall gn hr hS hpq hx hy hz hxy h1 h2 h (Or.inr (Or.inr (Or.inl ⟨rfl, ht, g⟩))), g⟩

include hX h8 hall in
/-- the diagonal `ac` counts for the fan at `q` -/
lemma Fm.tq_ac (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) : InS X q p a c ∧ tq a c := by
  have s := h.six hX hpq
  obtain ⟨d1, d2⟩ := h.diag hX hall hpq
  have : InS X q p a c := by
    rcases side_type hX h8 hall h.ball hpq (x := a) (y := c) (by simp) (by simp) s.ac with k | k | k
    · exact absurd k d1
    · obtain ⟨_, T, hT, hs⟩ := k; exact absurd hs (d2 T hT)
    · exact k
  exact ⟨this, (hr.Q _ _).mpr (Or.inl this)⟩

include hX h8 hall gn in
/-- **the state behind the glued face `abc`**, neighbour with diagonal `ab` -/
theorem face_child (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y s : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hs : SLab C p q {a, b, c} s) {u : V5} {ω' : ℝ} (k : Fm ω' X q p a c b u) :
    isP x = true ∧ tq a c ∧ ∀ L', Rel X C q p tq tp a c b u L' → L'.f0 = 0 → bas L' = cbQ x y s (!t) := by
  have sx := h.six hX hpq
  have sk := k.six hX hpq.symm
  have tac := (h.tq_ac hX h8 hall hr hpq).2
  have tab : tp a b := (k.tq_ac hX h8 hall hr.exch hpq.symm).2
  have hx := isP_of hX h8 hall hr gn h.ball hpq (by simp) (by simp) (by simp) sx.ab (Ne.symm sx.ac) (Ne.symm sx.bc) V.E1 tab
  refine ⟨by rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl, tac, fun L' R h0 => ?_⟩
  have h0' := isP_of hX h8 hall hr.exch gn k.ball hpq.symm (by simp) (by simp) (by simp) sx.ac (Ne.symm sx.ab) sx.bc R.e0 tac
  have h1' : L'.l1 = sw y := by
    have e1 := V.E2.seen (h.sames hX hpq).2
    have e2 := (e1.symm hr).exch
    have e3 := R.e1.seen (k.sames hX hpq.symm).2
    exact uniq_in hX h8 hall gn hr.exch k.ball hpq.symm (by simp) (by simp) (by simp) (Ne.symm sx.bc) sx.ac sx.ab e3 e2
  have hsl : SLab C q p {a, c, b} L'.s0 := by
    rcases R.g0 with ⟨_, r⟩ | ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩
    · exact r
    all_goals (rw [h0] at r; omega)
  rw [show ({a, c, b} : Finset V5) = {a, b, c} by rw [pair_comm]] at hsl
  obtain ⟨m1, m2, m3⟩ := hsl
  obtain ⟨n1, n2, n3⟩ := hs
  have hs' : L'.s0 = swS s := by
    show L'.s0 = s % 2 * 2 + s / 2
    have i1 : L'.s0 / 2 = 1 ↔ s % 2 = 1 := by rw [m2, n3]
    have i2 : L'.s0 % 2 = 1 ↔ s / 2 = 1 := by rw [m3, n2]
    omega
  have hac : b2n L'.ac = b2n (Nat.beq x 1) := by
    have := R.ac
    rw [swap2] at this
    rcases hx with ⟨rfl, g⟩ | ⟨rfl, g⟩
    · rw [this.mpr g]; rfl
    · rw [show L'.ac = false by cases e : L'.ac with
        | false => rfl
        | true => exact absurd (this.mp e) g]; rfl
  have hl0 : b2n (Nat.beq L'.l0 2) = b2n (!t) := by
    have := V.D
    rw [swap2] at h0'
    rcases h0' with ⟨e, g⟩ | ⟨e, g⟩
    · rw [e, this.mpr g]; rfl
    · rw [e, show t = false by cases e : t with
        | false => rfl
        | true => exact absurd (this.mp e) g]; rfl
  unfold bas cbQ
  rw [hac, hl0, h1', hs']

end
end Shapes.P707
