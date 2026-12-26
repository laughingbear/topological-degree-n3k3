import BelowSixth.Child
import BelowSixth.Shape1
import BelowSixth.PieceOk
import BelowSixth.Match5

/-!
# P707, section 6: from a real part of the ball to a tree of forms
`EvS s ...`: all events of the number `s` hold in a branch.
-/
open Finset TwoPolygons Auto
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {U V : Finset (Finset V5)}

/-- the glued entry states of a label -/
def cbs (L : NL) : List ℕ := (glu (vw L)).map (cbf L)

/-- all events of `s` hold in the branch `V` seen through the triangle `x` -/
def EvS (X : Finset V5) (C : V5 → V4) (P Q : V5) (s : ℕ) (x : V5 × V5 × V5) (V : Finset (Finset V5)) : Prop :=
  ∀ e, s.testBit e = true → e < W ∧ ∀ j ∈ ER e, Ev X C PO P Q (RT j) x.1 x.2.1 x.2.2 V

open Classical in
/-- number of open ends at one tetrahedron -/
noncomputable def opc (X : Finset V5) (p q : V5) (U : Finset (Finset V5)) (S : Finset V5) : ℕ := (S.filter fun a => ∃ S' ∈ ball X p q, S' ∉ U ∧ S.erase a ⊆ S').card

/-- weight of a part, an open end counted as 200 -/
noncomputable def Tw (X : Finset V5) (C : V5 → V4) (p q : V5) (U V : Finset (Finset V5)) : ℤ := ∑ S ∈ V, (nWt X C p q S + 200 * (opc X p q U S : ℤ))

/-- the branches behind the glued faces of a tetrahedron -/
structure Bch (X : Finset V5) (C : V5 → V4) (p q a b c d : V5) (L : NL) (V : Finset (Finset V5)) (s : ℕ → ℕ) (B : ℕ → Finset (Finset V5)) : Prop where
  mS : {a, b, c, d} ∈ V
  c4 : ∀ S ∈ V, S.card = 4
  sub : ∀ f ∈ glu (vw L), B f ⊆ V ∧ {a, b, c, d} ∉ B f
  dis : ∀ f ∈ glu (vw L), ∀ g ∈ glu (vw L), f ≠ g → Disjoint (B f) (B g)
  ev : ∀ f ∈ glu (vw L), EvS X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (s f) (fco a b c d f ((vw L).f f)) (B f)

section
variable (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q)
include hX gn hpq

/-- a piece asked for by a form is there -/
lemma piece_ev (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch X C p q a b c d L V s B) {nd : List (ℕ × ℕ)}
    (hnd : ∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) {j : ℕ} (hj : neR (RT j) = true) (h1 : nodeOk PO (vw L) (RT j) = true)
    (h2 : chOk ER (vw L) nd (RT j) = true) :
    ∃ (φ0 : ℕ → V5) (ω0 : ℝ), ω0 * ω0 = 1 ∧ φ0 (RT j).n0 = a ∧ φ0 (RT j).n1 = b ∧ φ0 (RT j).n2 = c ∧ φ0 (RT j).n3 = d ∧
      0 < ω0 * (sg ((RT j).rf == (RT j).sw) * d5 p q a b c) ∧
      ∀ φ, (∀ i ∈ (RT j).nms, φ i = φ0 i) → ClP X C (cond (RT j).sw q p) (cond (RT j).sw p q) ω0 (PO (RT j).k) (RT j) φ V := by
  obtain ⟨r1, r2, r3, _⟩ := RT_all hj
  have hc : ∀ x ∈ (RT j).ch, x.1 ∈ glu (vw L) ∧ (vw L).f x.1 = x.2.1 ∧ ∃ e, (s x.1).testBit e = true ∧ x.2.2 ∈ ER e := by
    intro x hx
    have := List.all_eq_true.mp h2 x hx
    simp only [Bool.and_eq_true, List.any_eq_true, isIn_iff] at this
    obtain ⟨⟨a1, a2⟩, y, hy, a3, a4⟩ := this
    have a3 : y.1 = x.1 := Nat.eq_of_beq_eq_true a3
    obtain ⟨b1, b2, b3⟩ := hnd y hy
    rw [a3] at b1 b2 b3
    exact ⟨glu_mem.mpr ⟨b1, b2⟩, Nat.eq_of_beq_eq_true a1, y.2, b3, a4⟩
  refine node_ev hX gn hpq hw h R ok cl r1 r2 r3 h1 bc.mS bc.c4 B (fun x hx => bc.sub _ (hc x hx).1) (fun x hx y hy hne => bc.dis _ (hc x hx).1 _ (hc y hy).1 hne) fun x hx => ?_
  obtain ⟨g1, g2, e, g3, g4⟩ := hc x hx
  have := (bc.ev _ g1 e g3).2 _ g4
  rwa [g2] at this

/-- all events that the form claims hold -/
lemma evs_ev (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch X C p q a b c d L V s B) {sh : Shp} (hs : shpOk PO RT ER sh = true) (hv : sh.v = vw L) :
    EvS X C p q (evs sh.g.own sh.g.cond (Sx s 0 (glu (vw L)))) (a, b, c) V := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  simp only [shpOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, _⟩, s5⟩, s6⟩, _⟩, _⟩ := hs
  have s5 : sh.g.own = mkE sh.own := Nat.eq_of_beq_eq_true s5
  have s6 := eqP_iff s6
  rw [hv] at s1 s3 s6
  have get : ∀ {nd : List (ℕ × ℕ)} {es : List ℕ}, evOk PO RT ER (vw L) nd es = true → (∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) →
      ∀ e ∈ es, ∀ j ∈ ER e, Ev X C PO p q (RT j) a b c V := by
    intro nd es h1 h2 e he j hj
    have := List.all_eq_true.mp (List.all_eq_true.mp h1 e he) j hj
    rw [Bool.and_eq_true] at this
    obtain ⟨φ0, ω0, k1, k2, k3, k4, _, k6, k7⟩ := piece_ev hX gn hpq hw h R ok cl bc h2 (ER_ne hj) this.1 this.2
    exact ⟨φ0, ω0, k1, k2, k3, k4, k6, k7⟩
  intro e he
  rcases evs_bit he with he | ⟨x, hx, h1, h2⟩
  · rw [s5, mkE_bit] at he
    exact ⟨Nat.blt_eq.mp (List.all_eq_true.mp s2 e he), get s1 (by simp) e he⟩
  · rw [s6] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := List.all_eq_true.mp s3 y hy
    simp only [Bool.and_eq_true] at this
    rw [mkE_bit] at h2
    exact ⟨Nat.blt_eq.mp (List.all_eq_true.mp this.2 e h2), get this.1.1 (need_ok hlt this.1.2 h1) e h2⟩

variable (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X)
include h8 hall hp hq

/-- no forbidden combination holds in a part without bad part -/
lemma forb_no (pc : ∀ k < 134, ∃ c, certOk (mkCtx (PO k)) c [] [] = true) (hV : V ⊆ ball X p q) (hb : ∀ A ⊆ V, ¬ BadPart X C p q A)
    (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : Bch X C p q a b c d L V s B) {sh : Shp} (hs : shpOk PO RT ER sh = true) (hv : sh.v = vw L) :
    ∀ n ∈ sh.g.forb, sub n (Sx s 0 (glu (vw L))) = false := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  simp only [shpOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨_, s4⟩, _⟩, _⟩, s7⟩, _⟩ := hs
  have s7 := eqL_iff s7
  rw [hv] at s4 s7
  intro n hn
  rw [s7] at hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  by_contra hsub
  rw [Bool.not_eq_false] at hsub
  have := List.all_eq_true.mp s4 x hx
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := this
  have hj : neR (RT x.1) = true := by
    refine (RT_or x.1).resolve_right fun e => ?_
    rw [e] at g4
    exact absurd g4 (by rw [show rep0.k = 0 from rfl, whole0]; decide)
  obtain ⟨φ0, ω0, k1, _, _, _, _, _, k7⟩ := piece_ev hX gn hpq hw h R ok cl bc (need_ok hlt g3 hsub) hj g1 g2
  obtain ⟨_, _, _, po, k134⟩ := RT_all hj
  obtain ⟨c, hc⟩ := pc _ k134
  refine whole_false hX h8 hall gn hp hq hpq k1 hV hb ?_ (k7 φ0 fun _ _ => rfl) g4 po hc
  cases (RT x.1).sw
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end
end Shapes.P707
