import BelowSixth.Match2

/-!
# P707, section 6: pieces of patterns in a real part of the ball
`ClP`: the claims of a piece about real corners `φ`.  `Ev`: the piece hangs in the part `V` behind the triangle `x0 x1 x2`.
`node_ev`: a piece whose own tetrahedron and whose sub-pieces are found, is found.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL}

def T1 (o : Obj) (t : ℕ) : List ℕ := nd [] o.tets t
noncomputable def imt (φ : ℕ → V5) (o : Obj) (t : ℕ) : Finset V5 := im φ (T1 o t)

structure ClP (X : Finset V5) (C : V5 → V4) (P Q : V5) (ω : ℝ) (o : Obj) (r : Rep) (φ : ℕ → V5) (V : Finset (Finset V5)) : Prop where
  tet : ∀ t ∈ r.cmp, imt φ o t ∈ V ∧ ∀ a b c, [a, b, c] ∈ trip (T1 o t) → 0 < ω * d5 P Q (φ a) (φ b) (φ c)
  nd : (r.cmp.map (imt φ o)).Nodup
  cn : ∀ U : Finset (Finset V5), (∀ S, S ∈ U ↔ S ∈ r.cmp.map (imt φ o)) → Conn U
  tri : ∀ i ∈ r.trs, TriC X C P Q φ (fan1 o i)
  srf : ∀ i ∈ r.sfs, IsFacet X (insert (cond (srf1 o i).1 P Q) (im φ (srf1 o i).2))
  rng : ∀ i ∈ r.rgs, IsFacet X {P, Q, φ (rng1 o i).1, φ (rng1 o i).2}

def Ev (X : Finset V5) (C : V5 → V4) (PO : ℕ → Obj) (p q : V5) (r : Rep) (x0 x1 x2 : V5) (V : Finset (Finset V5)) : Prop :=
  ∃ (φ0 : ℕ → V5) (ω : ℝ), ω * ω = 1 ∧ φ0 r.n0 = x0 ∧ φ0 r.n1 = x1 ∧ φ0 r.n2 = x2 ∧ 0 < ω * (sg (r.rf == r.sw) * d5 p q x0 x1 x2) ∧
    ∀ φ, (∀ i ∈ r.nms, φ i = φ0 i) → ClP X C (cond r.sw q p) (cond r.sw p q) ω (PO r.k) r φ V

/-- further check of the pieces: faces in increasing order, senses of rotation -/
def oriOk (RT : ℕ → Rep) (r : Rep) : Bool :=
  inc 4 (r.ch.map fun x => x.1) && r.ch.all fun x => (RT x.2.2).rf == xor r.rf (Nat.beq x.2.1 3) && (Nat.beq x.2.1 3 || Nat.beq x.2.1 4)

/-! ## The tetrahedron itself -/

lemma eqL_cons4 {a b c d x y z w : ℕ} (h : eqL [a, b, c, d] [x, y, z, w] = true) : a = x ∧ b = y ∧ c = z ∧ d = w := by
  have := eqL_iff h; simpa using this

/-- names `n0..n3` for the corners `a b c d`: the set, and the sense of rotation of the increasing triples -/
lemma dih_real (h : Fm ω X p q a b c d) {T : List ℕ} {rf : Bool} {n0 n1 n2 n3 : ℕ} (hd : dih T rf [n0, n1, n2, n3] = true) {φ : ℕ → V5}
    (h0 : φ n0 = a) (h1 : φ n1 = b) (h2 : φ n2 = c) (h3 : φ n3 = d) :
    im φ T = {a, b, c, d} ∧ ∀ x y z, [x, y, z] ∈ trip T → 0 < (ω * sg (!rf)) * d5 p q (φ x) (φ y) (φ z) := by
  obtain ⟨_, _, k1, k2, k3, k4, _, _⟩ := h
  obtain ⟨t0, t1, t2, t3, rfl⟩ : ∃ t0 t1 t2 t3, T = [t0, t1, t2, t3] := by
    match T, hd with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have set4 : ∀ x y z w : ℕ, im φ [x, y, z, w] = {φ x, φ y, φ z, φ w} := fun x y z w => by ext v; simp [mem_im, eq_comm]
  have rot : ∀ x y z : V5, d5 p q y z x = d5 p q x y z := fun x y z => by rw [d5_sw4, d5_sw3]; ring
  have flip : ∀ x y z : V5, d5 p q z y x = - d5 p q x y z := fun x y z => by rw [d5_sw3, d5_sw4, d5_sw3]; ring
  subst h0 h1 h2 h3
  cases rf with
  | false =>
    simp only [dih, cond_false, Bool.or_eq_true] at hd
    rw [Bool.not_false, show sg true = 1 by simp [sg], mul_one]
    rcases hd with ((hd | hd) | hd) | hd <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := eqL_cons4 hd <;> refine ⟨?_, fun x y z ht => ?_⟩
    · exact set4 _ _ _ _
    · simp only [trip, List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    · rw [set4]; first | exact set_last _ _ _ _ | exact s4_b _ _ _ _ | exact s4_c _ _ _ _
    · simp only [trip, List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | assumption | (rw [← rot]; assumption) | (rw [rot]; assumption)
    · rw [set4]; first | exact set_last _ _ _ _ | exact s4_b _ _ _ _ | exact s4_c _ _ _ _
    · simp only [trip, List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | assumption | (rw [← rot]; assumption) | (rw [rot]; assumption)
    · rw [set4]; first | exact set_last _ _ _ _ | exact s4_b _ _ _ _ | exact s4_c _ _ _ _
    · simp only [trip, List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | assumption | (rw [← rot]; assumption) | (rw [rot]; assumption)
  | true =>
    simp only [dih, cond_true, Bool.or_eq_true] at hd
    rw [Bool.not_true, show sg false = -1 by simp [sg]]
    have neg : ∀ {x y z : V5}, 0 < ω * d5 p q z y x → 0 < ω * -1 * d5 p q x y z := fun {x y z} h => by rw [flip x y z] at h; linarith
    rcases hd with ((hd | hd) | hd) | hd <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := eqL_cons4 hd <;> refine ⟨?_, fun x y z ht => ?_⟩
    all_goals first
      | (rw [set4]; ext v; simp only [mem_insert, mem_singleton]; tauto)
      | (simp only [trip, List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at ht
         rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine neg ?_ <;>
           first | assumption | (rw [← rot]; assumption) | (rw [rot]; assumption))

/-- the three first corners of the neighbour behind face `f` with number `k` -/
def fco (a b c d : V5) (f k : ℕ) : V5 × V5 × V5 :=
  match f, k with
  | 0, 3 => (a, c, b) | 0, 4 => (c, a, b)
  | 1, 3 => (c, a, d) | 1, 4 => (a, c, d)
  | 2, 3 => (d, b, a) | 2, 4 => (b, d, a)
  | 3, 3 => (b, d, c) | _, _ => (d, b, c)

/-- sense of rotation of the neighbour's first three corners -/
lemma fco_ori (h : Fm ω X p q a b c d) {f k : ℕ} (hf : f < 4) (hk : k = 3 ∨ k = 4) (rf sw : Bool) :
    0 < (ω * sg (rf == sw)) * (sg ((xor rf (Nat.beq k 3)) == xor sw (Nat.blt f 2)) *
      d5 (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (fco a b c d f k).1 (fco a b c d f k).2.1 (fco a b c d f k).2.2) := by
  obtain ⟨_, _, k1, k2, k3, k4, _, _⟩ := h
  have sq : ∀ b : Bool, sg b * sg b = 1 := fun b => by cases b <;> simp [sg]
  have key : ∀ (e : Bool) (r : ℝ), (ω * sg (rf == sw)) * (sg ((rf == sw) == e) * r) = ω * (sg e * r) := fun e r => by
    rw [sg_beq (rf == sw) e]; linear_combination (ω * sg e * r) * sq (rf == sw)
  have ex : ∀ u v : Bool, ((xor rf u) == xor sw v) = ((rf == sw) == !(xor u v)) := by cases rf <;> cases sw <;> decide
  rw [ex, key]
  have rot : ∀ x y z : V5, d5 p q y z x = d5 p q x y z := fun x y z => by rw [d5_sw4, d5_sw3]; ring
  rcases hk with rfl | rfl <;> interval_cases f
  · show 0 < ω * (sg true * d5 q p a c b); rw [show sg true = 1 by simp [sg], d5_sw1, d5_sw4]; linarith
  · show 0 < ω * (sg true * d5 q p c a d); rw [show sg true = 1 by simp [sg], d5_sw1, d5_sw3]; linarith
  · show 0 < ω * (sg false * d5 p q d b a); rw [show sg false = -1 by simp [sg], d5_sw3, d5_sw4, d5_sw3]; linarith
  · show 0 < ω * (sg false * d5 p q b d c); rw [show sg false = -1 by simp [sg], d5_sw4]; linarith
  · show 0 < ω * (sg false * d5 q p c a b); rw [show sg false = -1 by simp [sg], d5_sw1, d5_sw3, d5_sw4]; linarith
  · show 0 < ω * (sg false * d5 q p a c d); rw [show sg false = -1 by simp [sg], d5_sw1]; linarith
  · show 0 < ω * (sg true * d5 p q b d a); rw [show sg true = 1 by simp [sg], rot a b d]; linarith
  · show 0 < ω * (sg true * d5 p q d b c); rw [show sg true = 1 by simp [sg], d5_sw3, d5_sw4]; linarith

lemma same_sense {u v r : ℝ} (hu : u * u = 1) (hv : v * v = 1) (h1 : 0 < u * r) (h2 : 0 < v * r) : u = v := by
  have a : (u - v) * (u + v) = 0 := by linear_combination hu - hv
  rcases mul_eq_zero.mp a with h | h
  · linarith
  · exfalso; have : (u + v) * r = 0 := by rw [h, zero_mul]
    linarith

end Shapes.P707
