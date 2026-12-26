import BelowSixth.LabA
import BelowSixth.RepD
import BelowSixth.Branch

/-!
# P707, section 6: what a label says about the real tetrahedron, in the words of the patterns
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL}

lemma five_card {e r u v w : V5} (h : [e, r, u, v, w].Nodup) : ({e, r, u, v, w} : Finset V5).card = 5 := by
  have := List.toFinset_card_of_nodup h; simpa using this

lemma erase_of {S T : Finset V5} {x : V5} (h : insert x T = S) (hx : x ∉ T) : S.erase x = T := by rw [← h, erase_insert hx]
lemma ins1 (e r u v w : V5) : ({r, e, u, v, w} : Finset V5) = {e, r, u, v, w} := by ext x; simp only [mem_insert, mem_singleton]; tauto
lemma ins2 (e r u v w : V5) : ({u, e, r, v, w} : Finset V5) = {e, r, u, v, w} := by ext x; simp only [mem_insert, mem_singleton]; tauto
lemma ins3 (e r u v w : V5) : ({v, e, r, u, w} : Finset V5) = {e, r, u, v, w} := by ext x; simp only [mem_insert, mem_singleton]; tauto
lemma ins4 (e r u v w : V5) : ({w, e, r, u, v} : Finset V5) = {e, r, u, v, w} := by ext x; simp only [mem_insert, mem_singleton]; tauto

/-- **the five signs of a clean fan triangle** from the signs of its sides.  `e` = own end, `r` = other end -/
lemma clean_sg {e r u v w : V5} (nd : [e, r, u, v, w].Nodup) (hc : Clean X C e {r, u, v, w}) {gu gv gw : Bool}
    (Gu : gu = true ↔ ¬ Pos C {e, r, v, w} u) (Gv : gv = true ↔ ¬ Pos C {e, r, u, w} v) (Gw : gw = true ↔ ¬ Pos C {e, r, u, v} w) :
    (Pos C {r, u, v, w} e ↔ Nat.beq (nn3 (gu, gv, gw)) 0 = true) ∧
    (Pos C {e, u, v, w} r ↔ (Nat.beq (nn3 (gu, gv, gw)) 0 || Nat.beq (nn3 (gu, gv, gw)) 3) = true) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at nd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, _⟩ := nd
  have ee : ({e, r, u, v, w} : Finset V5).erase e = {r, u, v, w} := erase_of rfl (by simp [n1, n2, n3, n4])
  have er : ({e, r, u, v, w} : Finset V5).erase r = {e, u, v, w} := erase_of (ins1 _ _ _ _ _) (by simp [Ne.symm n1, n5, n6, n7])
  have eu : ({e, r, u, v, w} : Finset V5).erase u = {e, r, v, w} := erase_of (ins2 _ _ _ _ _) (by simp [Ne.symm n2, Ne.symm n5, n8, n9])
  have ev : ({e, r, u, v, w} : Finset V5).erase v = {e, r, u, w} := erase_of (ins3 _ _ _ _ _) (by simp [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10])
  have ew : ({e, r, u, v, w} : Finset V5).erase w = {e, r, u, v} := erase_of (ins4 _ _ _ _ _) (by simp [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10])
  have m : ∀ x, x ∈ posSet C {e, r, u, v, w} ↔ x ∈ ({e, r, u, v, w} : Finset V5) ∧ Pos C (({e, r, u, v, w} : Finset V5).erase x) x := fun x => by
    unfold posSet; rw [mem_filter]
  have me := m e; have mr := m r; have mu := m u; have mv := m v; have mw := m w
  rw [ee] at me; rw [er] at mr; rw [eu] at mu; rw [ev] at mv; rw [ew] at mw
  simp only [mem_insert, mem_singleton, true_or, or_true, true_and] at me mr mu mv mw
  rw [← me, ← mr]; rw [← mu] at Gu; rw [← mv] at Gv; rw [← mw] at Gw
  rcases hc with h | ⟨x, hx, h, _⟩
  · unfold Pat5 at h
    rw [show insert e ({r, u, v, w} : Finset V5) = {e, r, u, v, w} from rfl] at h
    rw [h] at Gu Gv Gw ⊢
    simp at Gu Gv Gw
    subst Gu Gv Gw; simp [nn3, b2n]
  · unfold Pat1 at h
    rw [show insert e ({r, u, v, w} : Finset V5) = {e, r, u, v, w} from rfl] at h
    rw [h] at Gu Gv Gw ⊢
    simp only [mem_singleton] at Gu Gv Gw hx ⊢
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have e1 := Gu.mpr (Ne.symm n5); have e2 := Gv.mpr (Ne.symm n6); have e3 := Gw.mpr (Ne.symm n7)
      subst e1 e2 e3; simp [nn3, b2n, n1]
    · have e1 : gu = false := Bool.eq_false_iff.mpr fun h => Gu.mp h rfl
      have e2 := Gv.mpr (Ne.symm n8); have e3 := Gw.mpr (Ne.symm n9)
      subst e1 e2 e3; simp [nn3, b2n, n2, n5]
    · have e2 : gv = false := Bool.eq_false_iff.mpr fun h => Gv.mp h rfl
      have e1 := Gu.mpr n8; have e3 := Gw.mpr (Ne.symm n10)
      subst e1 e2 e3; simp [nn3, b2n, n3, n6]
    · have e3 : gw = false := Bool.eq_false_iff.mpr fun h => Gw.mp h rfl
      have e1 := Gu.mpr n9; have e2 := Gv.mpr n10
      subst e1 e2 e3; simp [nn3, b2n, n4, n7]

/-- a fan triangle `x y z` of the fan at `(e,r)` with its signs: `g` = (opposite `x`, opposite `y`, opposite `z`) negative -/
structure FT (X : Finset V5) (C : V5 → V4) (e r x y z : V5) (g : Bool × Bool × Bool) : Prop where
  nd : [e, r, x, y, z].Nodup
  fan : insert r ({x, y, z} : Finset V5) ∈ fan X e r
  cl : Clean X C e {r, x, y, z}
  gx : g.1 = true ↔ ¬ Pos C {e, r, y, z} x
  gy : g.2.1 = true ↔ ¬ Pos C {e, r, x, z} y
  gz : g.2.2 = true ↔ ¬ Pos C {e, r, x, y} z

lemma negQ {x y z : V5} {n : ℕ} (h : ELab X C p q tp tq x y z n) (hn : sq n = true) : neQ n = true ↔ ¬ Pos C {p, q, x, y} z := by
  rcases h with ⟨rfl, _, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> simp_all [neQ, sq, Nat.ble]
lemma negP {x y z : V5} {n : ℕ} (h : ELab X C p q tp tq x y z n) (hn : sp n = true) : neP n = true ↔ ¬ Pos C {p, q, x, y} z := by
  rcases h with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all [neP, sp, Nat.ble]

lemma okF_brd {n : ℕ} {s1 s2 g1 g2 : Bool} {t : Bool × Bool × Bool} (h : okF n s1 s2 g1 g2 t = true) (hb : brd n = true) : s1 = true ∧ s2 = true := by
  match n, hb with
  | 1, _ => simp only [okF, okB, Bool.and_eq_true] at h; tauto
  | 2, _ => simp only [okF, okB, Bool.and_eq_true] at h; tauto

lemma FLab.brd' {e r w : V5} {τ : Finset V5} {n s : ℕ} {fr1 fr2 : V5 → Prop} (h : FLab X C p q e r τ w n s fr1 fr2) (hb : brd n = true) :
    insert r τ ∈ fan X e r ∧ (Nat.beq n 2 = true ↔ IsFacet X (insert e τ)) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _, h1, h2⟩ | ⟨rfl, _, h1, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [brd] at hb
  · exact ⟨h1, by simp [h2]⟩
  · exact ⟨h1, by simp [h2]⟩

end Shapes.P707
