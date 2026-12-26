import BelowSixth.Main1
import BelowSixth.TypT

/-!
# P707, section 6: branches behind the glued faces of a tetrahedron, their weights, and the induction
-/
open Finset TwoPolygons Auto
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {U V : Finset (Finset V5)}

/-- a list of shapes covers a label -/
def Hit (SL : List Shp) (L : NL) (b : ℕ) : Prop :=
  ∃ sh ∈ SL, sh.v = vw L ∧ wN L = (sh.g.wp : ℤ) - sh.g.wm ∧ ∃ i ∈ sh.g.insts, i.1 = b ∧ i.2.map Prod.fst = cbs L

/-- the sign numbers of fan triangles are written as 0 -/
def Nrm (L : NL) : Prop := (L.f0 = 1 ∨ L.f0 = 2 → L.s0 = 0) ∧ (L.f1 = 1 ∨ L.f1 = 2 → L.s1 = 0) ∧ (L.f2 = 1 ∨ L.f2 = 2 → L.s2 = 0) ∧ (L.f3 = 1 ∨ L.f3 = 2 → L.s3 = 0)

lemma Rel.nrm (R : Rel X C p q tp tq a b c d L) : Nrm L := by
  have key : ∀ {e r : V5} {τ : Finset V5} {w : V5} {n s : ℕ} {f1 f2 : V5 → Prop}, FLab X C p q e r τ w n s f1 f2 → n = 1 ∨ n = 2 → s = 0 := by
    intro e r τ w n s f1 f2 F hn
    rcases F with ⟨k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> omega
  exact ⟨key R.g0, key R.g1, key R.g2, key R.g3⟩

lemma cb_lt : (∀ x y s, x ≤ 4 → y ≤ 4 → s ≤ 3 → ∀ t, cbQ x y s t < 80 ∧ cbP x y s t < 80) := by
  intro x y s hx hy hs t; revert t; interval_cases x <;> interval_cases y <;> interval_cases s <;> decide

lemma cbf_lt (ok : okL L = true) {f : ℕ} (hf : f < 4) : cbf L f < 80 := by
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l0, l1⟩, l2⟩, l3⟩, s0⟩, s1⟩, s2⟩, s3⟩, _⟩, _⟩, _⟩, _⟩ := ok
  interval_cases f
  · show cb0 L < 80; unfold cb0; cases Nat.beq L.f0 3
    exacts [(cb_lt _ _ _ l1 l0 s0 _).1, (cb_lt _ _ _ l0 l1 s0 _).1]
  · show cb1 L < 80; unfold cb1; cases Nat.beq L.f1 3
    exacts [(cb_lt _ _ _ l3 l2 s1 _).1, (cb_lt _ _ _ l2 l3 s1 _).1]
  · show cb2 L < 80; unfold cb2; cases Nat.beq L.f2 3
    exacts [(cb_lt _ _ _ l0 l3 s2 _).2, (cb_lt _ _ _ l3 l0 s2 _).2]
  · show cb3 L < 80; unfold cb3; cases Nat.beq L.f3 3
    exacts [(cb_lt _ _ _ l2 l1 s3 _).2, (cb_lt _ _ _ l1 l2 s3 _).2]

/-! ## Exchanging the ends -/

lemma Role.pq (hR : Role X C p0 q0 p q tp tq) : (p = p0 ∧ q = q0) ∨ (p = q0 ∧ q = p0) := by
  rcases hR with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩; exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]
lemma Role.ball (hR : Role X C p0 q0 p q tp tq) : ball X p q = ball X p0 q0 := by
  rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, ball_comm ..]
lemma Role.nWt (hR : Role X C p0 q0 p q tp tq) (S : Finset V5) : nWt X C p q S = nWt X C p0 q0 S := by
  rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold P707.nWt; exact sum_congr rfl fun a _ => add_comm _ _
lemma Role.clean (hR : Role X C p0 q0 p q tp tq) {S : Finset V5} (h : CleanAt X C p0 q0 S) : CleanAt X C p q S := by
  rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact fun a ha => ⟨(h a ha).2, (h a ha).1⟩
lemma Role.bad (hR : Role X C p0 q0 p q tp tq) {A : Finset (Finset V5)} (h : ¬ BadPart X C p0 q0 A) : ¬ BadPart X C p q A := by
  rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact fun k => h (badPart_swap.mp k)

/-- the face `f` is an open end -/
def Opn (X : Finset V5) (p q : V5) (U : Finset (Finset V5)) (τ : Finset V5) : Prop := ∃ S' ∈ ball X p q, S' ∉ U ∧ τ ⊆ S'

/-- everything fixed during the induction -/
structure Cx (X : Finset V5) (C : V5 → V4) (p0 q0 : V5) (U : Finset (Finset V5)) (SP SR : List Shp) : Prop where
  hX : Config X
  h20 : 20 ≤ X.card
  hall : AllEdges X
  gn : Gen4 X C
  hp : p0 ∈ X
  hq : q0 ∈ X
  hpq : p0 ≠ q0
  hU : U ⊆ ball X p0 q0
  cl : ∀ S ∈ U, CleanAt X C p0 q0 S
  hb : ∀ A ⊆ U, ¬ BadPart X C p0 q0 A
  tr : Tree (ball X p0 q0)
  pc : ∀ k < 134, ∃ c, certOk (mkCtx (PO k)) c [] [] = true
  sp : ∀ s ∈ SP, shpOk PO RT ER s = true
  sr : ∀ s ∈ SR, shpOk PO RT ER s = true
  cp : ∀ L, okL L = true → tyOK L = true → Nrm L → L.f0 = 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → (L.l0 = 1 ∨ L.l0 = 2) → Hit SP L (bas L)
  cr : ∀ L, okL L = true → tyOK L = true → Nrm L → L.f0 ≠ 0 → L.f1 ≠ 0 → L.f2 ≠ 0 → L.f3 ≠ 0 → Hit SR L 0

/-- the claim of the induction for a branch -/
def BrC (X : Finset V5) (C : V5 → V4) (p0 q0 : V5) (U : Finset (Finset V5)) (SP : List Shp) (n : ℕ) : Prop :=
  ∀ (V : Finset (Finset V5)) (a b c d u p q : V5) (ω : ℝ) (tp tq : V5 → V5 → Prop), V.card < n → ω * ω = 1 → Fm ω X p q a b c d → Role X C p0 q0 p q tp tq → tp a b →
    Br U V {a, b, c, d} → u ≠ d → insert u {a, b, c} ∈ U → insert u {a, b, c} ∉ V →
    (∀ N ∈ U, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ≠ insert u {a, b, c} → N ∈ V) →
    ∃ L s k, Rel X C p q tp tq a b c d L ∧ L.f0 = 0 ∧ Der (FormsOf (SP.map Shp.g)) (bas L) s k ∧ EvS X C p q s (a, b, c) V ∧ k = Tw X C p0 q0 U V

section
variable {SP SR : List Shp} (cx : Cx X C p0 q0 U SP SR)
include cx

open Classical in
/-- **the branch behind one glued face** -/
lemma face_br (ih : BrC X C p0 q0 U SP V.card) (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L) (ok : okL L = true)
    (br : Br U V {a, b, c, d}) (hin : ∀ N ∈ U, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ∈ V ∨ L.f0 = 0 ∧ ({a, b, c} : Finset V5) ⊆ N)
    {f : ℕ} (hf : f ∈ glu (vw L)) :
    ∃ s k B, Der (FormsOf (SP.map Shp.g)) (cbf L f) s k ∧ EvS X C (cond (Nat.blt f 2) q p) (cond (Nat.blt f 2) p q) s (fco a b c d f ((vw L).f f)) B ∧ B ⊆ V ∧
      {a, b, c, d} ∉ B ∧ k = Tw X C p0 q0 U B + (if Opn X p0 q0 U (ft a b c d f) then 200 else 0) ∧
      (∀ v, v ≠ fw a b c d f → insert v (ft a b c d f) ∈ V → B = beh V {a, b, c, d} (insert v (ft a b c d f))) ∧
      (B.Nonempty → ∃ v, v ≠ fw a b c d f ∧ insert v (ft a b c d f) ∈ V ∧ B = beh V {a, b, c, d} (insert v (ft a b c d f))) := by
  obtain ⟨hf4, hk⟩ := glu_mem.mp hf
  have h8 : 8 ≤ X.card := le_trans (by omega) cx.h20
  obtain ⟨_, _, hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  obtain ⟨_, u, u1, u2, u3, ω', tp', tq', w1, w2, w3, w4, w5⟩ := child cx.hX h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R ok hf4 hk
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  have bu := u2; rw [hR.ball] at bu
  have h3 := ft_card h.card hf4
  obtain ⟨n1, n2⟩ := nb_adj h.card hf4 u1 (b4 _ bu)
  have one : ∀ v, v ≠ fw a b c d f → insert v (ft a b c d f) ∈ ball X p0 q0 → v = u := fun v hv bv =>
    nb_one cx.hX h8 cx.hall h hpq hf4 hv u1 (by rwa [hR.ball]) u2
  have hSU : ({a, b, c, d} : Finset V5) ∈ U := br.sub br.mem
  -- open or not
  have op : Opn X p0 q0 U (ft a b c d f) ↔ insert u (ft a b c d f) ∉ U := by
    constructor
    · rintro ⟨S', s1, s2, s3⟩ hu
      obtain ⟨v, v1, _, rfl⟩ := ex_cap h3 (b4 S' s1) s3
      by_cases e : v = fw a b c d f
      · rw [e, ft_ins h.card hf4] at s2; exact s2 hSU
      · rw [one v e s1] at s2; exact s2 hu
    · exact fun hu => ⟨_, bu, hu, subset_insert _ _⟩
  by_cases hu : insert u (ft a b c d f) ∈ U
  · have hNV : insert u (ft a b c d f) ∈ V := by
      refine (hin _ hu n1 n2).resolve_right fun ⟨e0, e1⟩ => ?_
      have hf0 : f ≠ 0 := fun e => by subst e; change 3 ≤ L.f0 at hk; omega
      have m1 : fw a b c d f ∈ insert u (ft a b c d f) := e1 (by
        have : ft a b c d 0 = {a, b, c} := rfl
        rw [← this, ← ft_erase h.card (by omega)]
        exact mem_erase.mpr ⟨fun e => hf0 (fw_inj h.card hf4 (by omega) e), fw_mem hf4⟩)
      rcases mem_insert.mp m1 with e | e
      · exact u1 e.symm
      · rw [← ft_erase h.card hf4] at e; exact (mem_erase.mp e).1 rfl
    obtain ⟨x0, x1, x2, hx⟩ : ∃ x0 x1 x2, fco a b c d f ((vw L).f f) = (x0, x1, x2) := ⟨_, _, _, rfl⟩
    rw [hx] at u3 w2 w4 w5 ⊢
    dsimp only at u3 w2 w4 w5
    have eN : ({x0, x1, x2, u} : Finset V5) = insert u (ft a b c d f) := by rw [← u3]; exact (set_last _ _ _ _).symm
    have br' := beh_br cx.tr cx.hU br hNV n1 n2
    have eS : insert (fw a b c d f) ({x0, x1, x2} : Finset V5) = {a, b, c, d} := by rw [u3, ft_ins h.card hf4]
    have sb : beh V {a, b, c, d} (insert u (ft a b c d f)) ⊆ V.erase {a, b, c, d} := comp_sub
    obtain ⟨L', s, k, r1, r2, r3, r4, r5⟩ := ih (beh V {a, b, c, d} (insert u (ft a b c d f))) x0 x1 x2 u (fw a b c d f) _ _ ω' tp' tq' (beh_lt cx.tr br) w1 w2 w3 w4
      (by rw [eN]; exact br') u1.symm (by rw [eS]; exact hSU) (by rw [eS]; exact fun m => (mem_erase.mp (sb m)).1 rfl) (by
        rw [eN, eS]
        intro N' a1 a2 a3 a4
        exact comp_closed br'.mem (mem_erase.mpr ⟨a4, br.exit _ hNV n1 _ a1 a3⟩) a3)
    refine ⟨s, k, _, w5 L' r1 r2 ▸ r3, r4, sb.trans (erase_subset _ _), fun m => (mem_erase.mp (sb m)).1 rfl, ?_, fun v hv hm => ?_, fun _ => ⟨u, u1, hNV, rfl⟩⟩
    · rw [r5, ite_eq_right (fun k => op.mp k hu), add_zero]
    · rw [one v hv (cx.hU (br.sub hm))]
  · refine ⟨0, 200, ∅, Der.opn _ (cbf_lt ok hf4), fun e he => by simp at he, empty_subset _, notMem_empty _, ?_, fun v hv hm => ?_, fun hn => absurd hn (by simp)⟩
    · rw [ite_eq_left (op.mpr hu)]; simp [Tw]
    · rw [one v hv (cx.hU (br.sub hm))] at hm; exact absurd (br.sub hm) hu

end
end Shapes.P707
