import BelowSixth.Child
import Priced.Statement
import Priced.AutoP

/-!
# P881, (H), translation part 1: labels and weights of ALL tetrahedra of a real star, clean or not
`IW`: the weights as whole numbers (data).  `wtI`: the weight of a fan triangle in whole numbers, unclean ones included.
`face_exP`: every face has a number and a sign, clean or not; `face_val`: its weight.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {κ : Prop}

/-- the weights as whole numbers -/
structure IW where
  (c0 m u a1 a2 bs bi M b2 Xb h OM : ℤ)

/-- `w` is `N` times the weights `W` -/
structure IW.Fits (w : IW) (N : ℕ) (W : Wts) : Prop where
  c0 : (w.c0 : ℝ) = N * W.c0
  m : (w.m : ℝ) = N * W.m
  u : (w.u : ℝ) = N * W.u
  a1 : (w.a1 : ℝ) = N * W.a1
  a2 : (w.a2 : ℝ) = N * W.a2
  bs : (w.bs : ℝ) = N * W.bs
  bi : (w.bi : ℝ) = N * W.bi
  M : (w.M : ℝ) = N * W.M
  b2 : (w.b2 : ℝ) = N * W.b2
  Xb : (w.Xb : ℝ) = N * W.Xb
  h : (w.h : ℝ) = N * W.h
  OM : (w.OM : ℝ) = N * W.OM

variable (w : IW)

open Classical in
/-- `wtP` in whole numbers -/
noncomputable def wtI (X : Finset V5) (C : V5 → V4) (p q : V5) (T : Finset V5) : ℤ :=
  if Clean X C p T then
    if Pat5 C (insert p T) then
      if IsFacet X (insert p (T.erase q)) then
        (if innerSides X p q T = 1 then w.m else if innerSides X p q T = 2 then w.a1 else if innerSides X p q T = 3 then w.bs else 0)
      else
        (if innerSides X p q T = 1 then w.u else if innerSides X p q T = 2 then w.a2 else if innerSides X p q T = 3 then w.bi else 0)
    else if Pat1 C (insert p T) q then
      (if IsFacet X (insert p (T.erase q)) then w.Xb else w.h)
    else (if innerSides X p q T = 2 then w.M else w.b2)
  else w.OM

lemma wtI_cast {w : IW} {N : ℕ} {W : Wts} (F : w.Fits N W) (T : Finset V5) : (wtI w X C p q T : ℝ) = N * wtP W X C p q T := by
  unfold wtI wtP
  split_ifs <;> first | exact F.m | exact F.a1 | exact F.bs | exact F.u | exact F.a2 | exact F.bi | exact F.Xb | exact F.h | exact F.M | exact F.b2 | exact F.OM | simp

lemma wtI_unclean {T : Finset V5} (h : ¬ Clean X C p T) : wtI w X C p q T = w.OM := by unfold wtI; rw [ite_eq_right h]

/-- weight of a clean border face: `n` = 1 inner, 2 surface hidden face, `i` = number of its sides that are no ring sides (without the
diagonal), `k` = number of negative sides -/
def wFP (n i k : ℕ) : ℤ :=
  match n, k, i with
  | 1, 0, 0 => w.u | 1, 0, 1 => w.a2 | 1, 0, 2 => w.bi
  | 2, 0, 0 => w.m | 2, 0, 1 => w.a1 | 2, 0, 2 => w.bs
  | 1, 2, 1 => w.M | 1, 2, 2 => w.b2
  | 1, 3, 2 => w.h | 2, 3, 2 => w.Xb
  | _, _, _ => 0

/-- the weight of a clean triangle, with the hidden face as a Boolean -/
lemma wtI_of {T τ : Finset V5} {hh : Bool} (hc : Clean X C q T) (T0 : T.erase p = τ) (H : hh = true ↔ IsFacet X (insert q τ)) :
    (Pat5 C (insert q T) → wtI w X C q p T = if hh = true then (if innerSides X q p T = 1 then w.m else if innerSides X q p T = 2 then w.a1 else if innerSides X q p T = 3 then w.bs else 0)
        else (if innerSides X q p T = 1 then w.u else if innerSides X q p T = 2 then w.a2 else if innerSides X q p T = 3 then w.bi else 0)) ∧
      (¬ Pat5 C (insert q T) → Pat1 C (insert q T) p → wtI w X C q p T = if hh = true then w.Xb else w.h) ∧
      (¬ Pat5 C (insert q T) → ¬ Pat1 C (insert q T) p → wtI w X C q p T = if innerSides X q p T = 2 then w.M else w.b2) := by
  unfold wtI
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
theorem clean_wtI (h : [p, q, a, b, c].Nodup) (hc : Clean X C q (insert p {a, b, c})) (gd : ¬ IsFacet X {p, q, a, c}) {b1 b2 b3 fa fc hh : Bool}
    (B1 : b1 = true ↔ ¬ Pos C {p, q, b, c} a) (B2 : b2 = true ↔ ¬ Pos C {p, q, a, c} b) (B3 : b3 = true ↔ ¬ Pos C {p, q, a, b} c)
    (Fa : fa = true ↔ IsFacet X {p, q, b, c}) (Fc : fc = true ↔ IsFacet X {p, q, a, b}) (H : hh = true ↔ IsFacet X (insert q {a, b, c})) :
    (fa = true → b1 = false) ∧ (fc = true → b3 = false) ∧ nn3 (b2, b3, b1) ≠ 1 ∧ (nn3 (b2, b3, b1) = 2 → hh = false) ∧
      wtI w X C q p (insert p {a, b, c}) = wFP w (cond hh 2 1) (cond fc 0 1 + cond fa 0 1) (nn3 (b2, b3, b1)) := by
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
  obtain ⟨w5, w1, w0⟩ := wtI_of w hc T0 H
  rcases hc with h5 | ⟨w, hw1, hw2, hw3⟩
  · have al : ∀ v ∈ T, v ∈ posSet C (insert q T) := fun v hv => by unfold Pat5 at h5; rw [h5]; exact mem_insert_of_mem hv
    have e1 : b1 = false := by have := pa'.mp (al a ma); cases b1 <;> simp_all
    have e2 : b2 = false := by have := pb'.mp (al b mb); cases b2 <;> simp_all
    have e3 : b3 = false := by have := pc'.mp (al c mc); cases b3 <;> simp_all
    subst e1 e2 e3
    refine ⟨fun _ => rfl, fun _ => rfl, by decide, fun h => absurd h (by decide), ?_⟩
    rw [w5 h5, inn]
    cases hh <;> cases fa <;> cases fc <;> simp [nn3, b2n, wFP]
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
      rw [w1 rfl]; cases hh <;> simp [nn3, b2n, wFP]
    · have e1 : b1 = false := by cases b1 <;> simp_all
      have e2 := B2.mpr (Ne.symm ab); have e3 := B3.mpr (Ne.symm ac)
      have g3 := gc (Ne.symm ac); have g0 := gp pa
      simp only [Bool.not_eq_true] at g3 g0
      subst e1 e2 e3 g3 g0
      rw [w0 pa]; cases fa <;> simp [nn3, b2n, wFP]
    · have e2 : b2 = false := by cases b2 <;> simp_all
      have e1 := B1.mpr ab; have e3 := B3.mpr (Ne.symm bc)
      have g1 := ga ab; have g3 := gc (Ne.symm bc); have g0 := gp pb
      simp only [Bool.not_eq_true] at g1 g3 g0
      subst e1 e2 e3 g1 g3 g0
      rw [w0 pb]; simp [nn3, b2n, wFP]
    · have e3 : b3 = false := by cases b3 <;> simp_all
      have e1 := B1.mpr ac; have e2 := B2.mpr bc
      have g1 := ga ac; have g0 := gp pc
      simp only [Bool.not_eq_true] at g1 g0
      subst e1 e2 e3 g1 g0
      rw [w0 pc]; cases fc <;> simp [nn3, b2n, wFP]

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)

include hX h8 hall gn in
/-- **a border face**: its labels are allowed, and its weight is the one of the table -/
theorem face_borderI (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    (hT : insert p ({a, b, c} : Finset V5) ∈ fan X q p) (hc : Clean X C q (insert p {a, b, c})) {hh : Bool}
    (H : hh = true ↔ IsFacet X (insert q {a, b, c})) (g1 g2 : Bool) :
    okF (cond hh 2 1) (sq x) (sq y) g1 g2 (!t, neQ x, neQ y) = true ∧
      wtI w X C q p (insert p {a, b, c}) = wFP w (cond hh 2 1) (nz x + nz y) (nn3 (!t, neQ x, neQ y)) := by
  have s := h.six hX hpq
  obtain ⟨fa, Fa⟩ := exists_flag (IsFacet X {p, q, b, c})
  obtain ⟨fc, Fc⟩ := exists_flag (IsFacet X {p, q, a, b})
  obtain ⟨b1, B1⟩ := exists_flag (¬ Pos C {p, q, b, c} a)
  obtain ⟨b3, B3⟩ := exists_flag (¬ Pos C {p, q, a, b} c)
  have B2 : (!t) = true ↔ ¬ Pos C {p, q, a, c} b := by rw [← V.D]; cases t <;> simp
  obtain ⟨k1, k2, k3, k4, k5⟩ := clean_wtI w (by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false, List.nodup_nil, and_true]
    exact ⟨⟨s.pq, s.pa, s.pb, s.pc⟩, ⟨s.qa, s.qb, s.qc⟩, ⟨s.ab, s.ac⟩, s.bc⟩) hc (h.diag hX hall hpq).1 B1 B2 B3 Fa Fc H
  have hT' := (mem_fan.mp hT).1
  obtain ⟨x1, x2, x3⟩ := border_side hr Fc B3 k2 ⟨_, hT', subA p a b c⟩
    (fun m hm => uniq_in hX h8 hall gn hr h.ball hpq (by simp) (by simp) (by simp) s.ab (Ne.symm s.ac) (Ne.symm s.bc) V.E1 hm)
  obtain ⟨y1, y2, y3⟩ := border_side hr Fa B1 k1 ⟨_, hT', subB p a b c⟩
    (fun m hm => uniq_in hX h8 hall gn hr h.ball hpq (by simp) (by simp) (by simp) s.bc s.ab s.ac (V.E2.seen (h.sames hX hpq).2) hm)
  rw [x1, x2, x3, y1, y2, y3]
  exact ⟨okF_fin _ _ _ _ _ _ k3 k4, k5⟩

include hX h8 hall gn in
/-- **every face has a number and a sign**, clean or not; if it is no unclean fan triangle, they are allowed -/
theorem face_exP (hw : ω * ω = 1) (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t) :
    ∃ n s, n ≠ 0 ∧ s ≤ 3 ∧ ((insert p ({a, b, c} : Finset V5) ∈ fan X q p → Clean X C q (insert p {a, b, c})) →
        okF n (sq x) (sq y) (isP x) (isP y) (!t, neQ x, neQ y) = true) ∧ (n = 3 → isP x = true) ∧ (n = 4 → isP y = true) ∧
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
      exact ⟨3, s, by decide, hs3, fun _ => this, fun _ => this, fun e => absurd e (by decide), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs, u, u2, u3, ω, hw, k⟩)))⟩
    · have hs' : SLab C p q {c, b, a} s := by rwa [show ({c, b, a} : Finset V5) = {a, b, c} by ext z; simp only [mem_insert, mem_singleton]; tauto]
      have := (face_child hX h8 hall gn hr h.ac hpq (V.flip hX hr h hpq) hs' k).1
      exact ⟨4, s, by decide, hs3, fun _ => this, fun e => absurd e (by decide), fun _ => this, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs, u, u2, u3, -ω, by linarith, k⟩)))⟩
  · exact absurd k (h.not_fan hX hpq)
  · have kf : insert p ({a, b, c} : Finset V5) ∈ fan X q p := mem_fan.mpr ⟨k, mem_insert_self _ _⟩
    obtain ⟨hh, H⟩ := exists_flag (IsFacet X (insert q {a, b, c}))
    have := fun hc : (insert p ({a, b, c} : Finset V5) ∈ fan X q p → Clean X C q (insert p {a, b, c})) => (face_border hX h8 hall gn hr h hpq V kf (hc kf) H (isP x) (isP y)).1
    cases hh with
    | true => exact ⟨2, 0, by decide, by decide, this, fun e => absurd e (by decide), fun e => absurd e (by decide), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, kf, H.mp rfl⟩))⟩
    | false => exact ⟨1, 0, by decide, by decide, this, fun e => absurd e (by decide), fun e => absurd e (by decide), Or.inr (Or.inl ⟨rfl, rfl, kf, fun k => by have := H.mpr k; cases this⟩)⟩

include hX h8 hall gn in
open Classical in
/-- **weight of one face**, clean or not -/
theorem face_val (hr : Ro X C κ p q tp tq) (h : Fm ω X p q a b c d) (hpq : p ≠ q) {x y : ℕ} {t : Bool} (V : VwA X C p q tp tq a b c d x y t)
    {n s : ℕ} {f1 f2 : V5 → Prop}
    (hF : FLab X C p q q p {a, b, c} d n s f1 f2) (h0 : n = 0 → ∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q) :
    (if insert q ({a, b, c} : Finset V5) ∈ fan X p q then wtI w X C p q (insert q {a, b, c}) else 0) = 0 ∧
      ∃ v, (if insert p ({a, b, c} : Finset V5) ∈ fan X q p then wtI w X C q p (insert p {a, b, c}) else 0) = v ∧
        (n = 0 ∨ n = 3 ∨ n = 4 → v = 0 ∧ insert p ({a, b, c} : Finset V5) ∉ fan X q p) ∧
        (n = 1 ∨ n = 2 → insert p ({a, b, c} : Finset V5) ∈ fan X q p ∧
          (Clean X C q (insert p {a, b, c}) → (∀ g1 g2, okF n (sq x) (sq y) g1 g2 (!t, neQ x, neQ y) = true) ∧ v = wFP w n (nz x + nz y) (nn3 (!t, neQ x, neQ y))) ∧
          (¬ Clean X C q (insert p {a, b, c}) → v = w.OM)) := by
  refine ⟨ite_eq_right fun m => h.not_fan hX hpq (mem_fan.mp m).1, _, rfl, fun hn => ?_, fun hn => ?_⟩
  · have : ∃ u, u ≠ d ∧ insert u ({a, b, c} : Finset V5) ∈ ball X p q := by
      rcases hF with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, u, u1, u2, _⟩ | ⟨_, _, u, u1, u2, _⟩
      · exact h0 h1
      · omega
      · omega
      · exact ⟨u, u1, u2⟩
      · exact ⟨u, u1, u2⟩
    obtain ⟨u, u1, u2⟩ := this
    have := nb_nofan hX h8 h hpq u1 u2
    exact ⟨ite_eq_right this, this⟩
  · have key : insert p ({a, b, c} : Finset V5) ∈ fan X q p ∧ ∃ hh : Bool, n = cond hh 2 1 ∧ (hh = true ↔ IsFacet X (insert q {a, b, c})) := by
      rcases hF with ⟨h1, _⟩ | ⟨h1, _, k, m⟩ | ⟨h1, _, k, m⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨k, false, h1, by simp [m]⟩
      · exact ⟨k, true, h1, by simp [m]⟩
      · omega
      · omega
    obtain ⟨k, hh, rfl, H⟩ := key
    rw [ite_eq_left k]
    exact ⟨k, fun hc => ⟨fun g1 g2 => (face_borderI w hX h8 hall gn hr h hpq V k hc H g1 g2).1, (face_borderI w hX h8 hall gn hr h hpq V k hc H true true).2⟩, wtI_unclean w⟩

end
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.face_exP
#print axioms Shapes.P707.Priced.face_val
