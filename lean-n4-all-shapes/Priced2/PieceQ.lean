import Priced.MainP
import Priced.CovP

/-!
# P882, (H), part 1: pieces of patterns that carry the total damage of their tetrahedra
For CERT2 a tetrahedron with damage 1 or 2 may not simply be forgotten.  A piece `j` is "found in `V`" if it lies in a part `U` of `V` whose total
damage is at most `CP j`.  The matching theorem `node_ev` of P707 is used unchanged, on the smaller set `U`.
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 4000

namespace Shapes.P707.Priced
open Auto (sub sub_iff)

/-- patterns, pieces, events; `CP j` = damage allowed for the piece `j`, `PR k` = damage allowed for the pattern `k` (its price minus 1) -/
structure QData extends PData where
  CP : ℕ → ℕ
  PR : ℕ → ℕ

/-- damage `δ` of the tetrahedron and the damages allowed behind the faces fit into `CP j` -/
def slk (D : QData) (δ : ℕ) (j : ℕ) : Bool := Nat.ble (Nat.add δ (((D.RT j).ch.map fun x => D.CP x.2.2).sum)) (D.CP j)

def evOkQ (D : QData) (δ : ℕ) (v : Vw) (nd : List (ℕ × ℕ)) (es : List ℕ) : Bool :=
  es.all fun e => (D.ER e).all fun j => nodeOk D.PO v (D.RT j) && (chOk D.ER v nd (D.RT j) && slk D δ j)

/-- all conditions of the group are justified by the patterns, for a tetrahedron with damage `δ` -/
def shpOkQ (D : QData) (δ : ℕ) (s : Shp) : Bool :=
  evOkQ D δ s.v [] s.own && s.own.all (fun e => Nat.blt e AutoP.W) &&
  (s.cond.all fun c => evOkQ D δ s.v c.2 c.1 && ndOk AutoP.W s.v c.2 && c.1.all fun e => Nat.blt e AutoP.W) &&
  (s.forb.all fun c => nodeOk D.PO s.v (D.RT c.1) && chOk D.ER s.v c.2 (D.RT c.1) && ndOk AutoP.W s.v c.2 && whole (D.PO (D.RT c.1).k) (D.RT c.1) &&
    (slk D δ c.1 && Nat.ble (D.CP c.1) (D.PR (D.RT c.1).k))) &&
  Nat.beq s.g.own (mkE s.own) && eqP s.g.cond (s.cond.map fun c => (mkE c.1, mkN s.v c.2)) && eqL s.g.forb (s.forb.map fun c => mkN s.v c.2) &&
  eqL s.g.pos (List.range (gps s.v 4))

variable {X : Finset V5} {C : V5 → V4} {p q P Q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {U V : Finset (Finset V5)} {dm : Finset V5 → ℕ}

/-- the piece `j` is found in a part of `V` with total damage at most `CP j` -/
def EvC (D : QData) (X : Finset V5) (C : V5 → V4) (dm : Finset V5 → ℕ) (P Q : V5) (j : ℕ) (x0 x1 x2 : V5) (V : Finset (Finset V5)) : Prop :=
  ∃ U ⊆ V, Ev X C D.PO P Q (D.RT j) x0 x1 x2 U ∧ ∑ S ∈ U, dm S ≤ D.CP j

def EvSQ (D : QData) (X : Finset V5) (C : V5 → V4) (dm : Finset V5 → ℕ) (P Q : V5) (s : ℕ) (x : V5 × V5 × V5) (V : Finset (Finset V5)) : Prop :=
  ∀ e, s.testBit e = true → e < W ∧ ∀ j ∈ D.ER e, EvC D X C dm P Q j x.1 x.2.1 x.2.2 V

structure BchQ (D : QData) (X : Finset V5) (C : V5 → V4) (dm : Finset V5 → ℕ) (p q a b c d : V5) (L : NL) (V : Finset (Finset V5)) (s : ℕ → ℕ) (B : ℕ → Finset (Finset V5)) : Prop where
  mS : {a, b, c, d} ∈ V
  c4 : ∀ S ∈ V, S.card = 4
  sub : ∀ f ∈ glu (vw L), B f ⊆ V ∧ {a, b, c, d} ∉ B f
  dis : ∀ f ∈ glu (vw L), ∀ g ∈ glu (vw L), f ≠ g → Disjoint (B f) (B g)
  ev : ∀ f ∈ glu (vw L), EvSQ D X C dm (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) (s f) (fco a b c d f ((vw L).f f)) (B f)

section
variable {D : QData} (dk : D.Ok) (hX : Config X) (gn : Gen4 X C) (hpq : p ≠ q)
include dk hX gn hpq

/-- a piece asked for by a form is there, with its damage -/
lemma piece_evQ (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : BchQ D X C dm p q a b c d L V s B) {nd : List (ℕ × ℕ)}
    (hnd : ∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) {j : ℕ} (hj : neR (D.RT j) = true) (h1 : nodeOk D.PO (vw L) (D.RT j) = true)
    (h2 : chOk D.ER (vw L) nd (D.RT j) = true) (h3 : slk D (dm {a, b, c, d}) j = true) :
    ∃ U ⊆ V, ∑ S ∈ U, dm S ≤ D.CP j ∧ ∃ (φ0 : ℕ → V5) (ω0 : ℝ), ω0 * ω0 = 1 ∧ φ0 (D.RT j).n0 = a ∧ φ0 (D.RT j).n1 = b ∧ φ0 (D.RT j).n2 = c ∧ φ0 (D.RT j).n3 = d ∧
      0 < ω0 * (sg ((D.RT j).rf == (D.RT j).sw) * d5 p q a b c) ∧
      ∀ φ, (∀ i ∈ (D.RT j).nms, φ i = φ0 i) → P707.ClP X C (cond (D.RT j).sw q p) (cond (D.RT j).sw p q) ω0 (D.PO (D.RT j).k) (D.RT j) φ U := by
  classical
  obtain ⟨r1, r2, r3, _⟩ := dk.all hj
  have hc : ∀ x ∈ (D.RT j).ch, x.1 ∈ glu (vw L) ∧ (vw L).f x.1 = x.2.1 ∧ ∃ e, (s x.1).testBit e = true ∧ x.2.2 ∈ D.ER e := by
    intro x hx
    have := List.all_eq_true.mp h2 x hx
    simp only [Bool.and_eq_true, List.any_eq_true, isIn_iff] at this
    obtain ⟨⟨a1, a2⟩, y, hy, a3, a4⟩ := this
    have a3 : y.1 = x.1 := Nat.eq_of_beq_eq_true a3
    obtain ⟨b1, b2, b3⟩ := hnd y hy
    rw [a3] at b1 b2 b3
    exact ⟨glu_mem.mpr ⟨b1, b2⟩, Nat.eq_of_beq_eq_true a1, y.2, b3, a4⟩
  have inj : ∀ x ∈ (D.RT j).ch, ∀ y ∈ (D.RT j).ch, x.1 = y.1 → x = y := fun x hx y hy e =>
    List.inj_on_of_nodup_map (f := fun x : ℕ × ℕ × ℕ => x.1) (List.pairwise_map.mpr r1.inj) hx hy e
  have hU : ∀ f, ∃ Uf : Finset (Finset V5), ∀ x ∈ (D.RT j).ch, x.1 = f → Uf ⊆ B f ∧
      Ev X C D.PO (cond (Nat.blt x.1 2) q p) (cond (Nat.blt x.1 2) p q) (D.RT x.2.2) (fco a b c d x.1 x.2.1).1 (fco a b c d x.1 x.2.1).2.1
        (fco a b c d x.1 x.2.1).2.2 Uf ∧ ∑ S ∈ Uf, dm S ≤ D.CP x.2.2 := by
    intro f
    by_cases h : ∃ x ∈ (D.RT j).ch, x.1 = f
    · obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨g1, g2, e, g3, g4⟩ := hc x hx
      obtain ⟨Uf, u1, u2, u3⟩ := (bc.ev _ g1 e g3).2 _ g4
      refine ⟨Uf, fun y hy e => ?_⟩
      obtain rfl := inj y hy x hx e
      rw [g2] at u2
      exact ⟨u1, u2, u3⟩
    · exact ⟨∅, fun x hx e => absurd ⟨x, hx, e⟩ h⟩
  choose Uf hUf using hU
  have ndc : (D.RT j).ch.Nodup := r1.inj.imp fun h e => h (by rw [e])
  let U := insert {a, b, c, d} ((D.RT j).ch.toFinset.biUnion fun x => Uf x.1)
  have UV : U ⊆ V := by
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact bc.mS
    · obtain ⟨x, hx, hS⟩ := mem_biUnion.mp hS
      have hx := List.mem_toFinset.mp hx
      exact (bc.sub _ (hc x hx).1).1 ((hUf _ x hx rfl).1 hS)
  refine ⟨U, UV, ?_, ?_⟩
  · have n1 : {a, b, c, d} ∉ (D.RT j).ch.toFinset.biUnion fun x => Uf x.1 := fun m => by
      obtain ⟨x, hx, hS⟩ := mem_biUnion.mp m
      have hx := List.mem_toFinset.mp hx
      exact (bc.sub _ (hc x hx).1).2 ((hUf _ x hx rfl).1 hS)
    have n2 : ∑ S ∈ (D.RT j).ch.toFinset.biUnion (fun x => Uf x.1), dm S ≤ ((D.RT j).ch.map fun x => D.CP x.2.2).sum := by
      rw [sum_biUnion, ← List.sum_toFinset _ ndc]
      · exact sum_le_sum fun x hx => (hUf _ x (List.mem_toFinset.mp hx) rfl).2.2
      · intro x hx y hy hne
        have hx := List.mem_toFinset.mp (mem_coe.mp hx)
        have hy := List.mem_toFinset.mp (mem_coe.mp hy)
        exact Disjoint.mono (hUf _ x hx rfl).1 (hUf _ y hy rfl).1 (bc.dis _ (hc x hx).1 _ (hc y hy).1 fun e => hne (inj x hx y hy e))
    rw [sum_insert n1]
    have := Nat.ble_eq.mp h3
    exact (Nat.add_le_add_left n2 _).trans this
  · exact node_ev hX gn hpq hw h R ok cl r1 r2 r3 h1 (V := U) (mem_insert_self _ _) (fun S hS => bc.c4 S (UV hS)) Uf
      (fun x hx => ⟨fun S hS => mem_insert_of_mem (mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx, hS⟩), fun m => (bc.sub _ (hc x hx).1).2 ((hUf _ x hx rfl).1 m)⟩)
      (fun x hx y hy hne => Disjoint.mono (hUf _ x hx rfl).1 (hUf _ y hy rfl).1 (bc.dis _ (hc x hx).1 _ (hc y hy).1 hne)) fun x hx => (hUf _ x hx rfl).2.1

/-- all events that the form claims hold -/
lemma evs_evQ (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : BchQ D X C dm p q a b c d L V s B) {sh : Shp} (hs : shpOkQ D (dm {a, b, c, d}) sh = true) (hv : sh.v = vw L) :
    EvSQ D X C dm p q (evs sh.g.own sh.g.cond (Sx s 0 (glu (vw L)))) (a, b, c) V := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  simp only [shpOkQ, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, _⟩, s5⟩, s6⟩, _⟩, _⟩ := hs
  have s5 : sh.g.own = mkE sh.own := Nat.eq_of_beq_eq_true s5
  have s6 := eqP_iff s6
  rw [hv] at s1 s3 s6
  have get : ∀ {nd : List (ℕ × ℕ)} {es : List ℕ}, evOkQ D (dm {a, b, c, d}) (vw L) nd es = true → (∀ x ∈ nd, x.1 < 4 ∧ 3 ≤ (vw L).f x.1 ∧ (s x.1).testBit x.2 = true) →
      ∀ e ∈ es, ∀ j ∈ D.ER e, EvC D X C dm p q j a b c V := by
    intro nd es h1 h2 e he j hj
    have := List.all_eq_true.mp (List.all_eq_true.mp h1 e he) j hj
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    obtain ⟨U, u1, u2, φ0, ω0, k1, k2, k3, k4, _, k6, k7⟩ := piece_evQ dk hX gn hpq hw h R ok cl bc h2 (dk.ne hj) this.1 this.2.1 this.2.2
    exact ⟨U, u1, ⟨φ0, ω0, k1, k2, k3, k4, k6, k7⟩, u2⟩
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

/-- if a forbidden combination holds, a listed pattern occurs on a connected part of `V` with total damage below its price -/
lemma forb_occQ (hV : V ⊆ ball X p q)
    (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true) (cl : CleanAt X C p q {a, b, c, d})
    {s : ℕ → ℕ} {B : ℕ → Finset (Finset V5)} (bc : BchQ D X C dm p q a b c d L V s B) {sh : Shp} (hs : shpOkQ D (dm {a, b, c, d}) sh = true) (hv : sh.v = vw L) :
    (∀ n ∈ sh.g.forb, sub n (Sx s 0 (glu (vw L))) = false) ∨ ∃ k < D.np, ∃ (ω0 : ℝ) (φ0 : ℕ → V5), ω0 * ω0 = 1 ∧
      (Occ ω0 X C p q φ0 (D.PO k) ∨ Occ ω0 X C q p φ0 (D.PO k)) ∧ Conn (part φ0 (D.PO k)) ∧ part φ0 (D.PO k) ⊆ V ∧ (part φ0 (D.PO k)).Nonempty ∧
        ∑ S ∈ part φ0 (D.PO k), dm S ≤ D.PR k := by
  have hlt : ∀ f ∈ glu (vw L), ∀ e, (s f).testBit e = true → e < W := fun f hf e he => (bc.ev f hf e he).1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hcon, no⟩ := hcon
  apply hcon
  simp only [shpOkQ, Bool.and_eq_true] at hs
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
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5, g6⟩ := this
  have hj : neR (D.RT x.1) = true := by
    refine (dk.or x.1).resolve_right fun e => ?_
    rw [e] at g4
    exact absurd g4 (by rw [show rep0.k = 0 from rfl, dk.w0]; decide)
  obtain ⟨U, u1, u2, φ0, ω0, k1, _, _, _, _, _, k7⟩ := piece_evQ dk hX gn hpq hw h R ok cl bc (need_ok hlt g3 hsub) hj g1 g2 g5
  obtain ⟨_, _, _, po, kn⟩ := dk.all hj
  have cp := k7 φ0 fun _ _ => rfl
  apply no
  refine ⟨_, kn, ω0, φ0, k1, ?_⟩
  have le : ∀ A ⊆ U, ∑ S ∈ A, dm S ≤ D.PR (D.RT x.1).k := fun A hA => (sum_le_sum_of_subset hA).trans (u2.trans (Nat.ble_eq.mp g6))
  cases e : (D.RT x.1).sw
  · rw [e] at cp
    obtain ⟨o1, o2, o3, o4⟩ := whole_occ hX h8 hall hp hq hpq (u1.trans hV) cp g4 po
    exact ⟨Or.inl o1, o2, o3.trans u1, o4, le _ o3⟩
  · rw [e] at cp
    obtain ⟨o1, o2, o3, o4⟩ := whole_occ hX h8 hall hq hp hpq.symm (u1.trans (by rwa [ball_comm])) cp g4 po
    exact ⟨Or.inr o1, o2, o3.trans u1, o4, le _ o3⟩

end
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.evs_evQ
#print axioms Shapes.P707.Priced.forb_occQ
