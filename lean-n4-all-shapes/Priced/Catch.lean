import Priced.Section7

/-!
# P881, use of Lemma 4: a connected part `O` of the tree catches the charges of all broken facts on its corners
(needed for (P-price): there the damage on `O` has to be bounded from below)
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

lemma ring_comm (a b : V5) : ring' X a b = ring' X b a := by
  classical
  unfold ring'; ext c; simp only [mem_filter]
  constructor <;> rintro ⟨h1, h2, h3, T, t1, t2, t3, t4⟩ <;> exact ⟨h1, h3, h2, T, t1, t3, t2, t4⟩

lemma Star.symm (s : Star X C p q) : Star X C q p :=
  ⟨s.hX, s.h8, s.hall, s.gen, s.hq, s.hp, s.hpq.symm, by rw [edgeDeg_comm s.hX s.h8 s.hq s.hp s.hpq.symm]; exact s.deg⟩

/-- Lemma 4 for a real star -/
lemma star_lemma4 (s : Star X C p q) {c : Finset V5} (hc : c ⊆ ring' X p q) (h3 : 3 ≤ c.card) :
    (∃ P, P.card ≤ 2 ∧ InAll (ball X p q) c P) ∧ (4 ≤ c.card → ∃ S, InAll (ball X p q) c {S}) := by
  obtain ⟨b1, b2⟩ := ball_corners s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  exact lemma4 (ball_tree s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg) b2 (by rw [b1]; exact hc) h3

open Classical in
/-- charges of the facts with the end `a` whose ring corners are corners of `O` -/
noncomputable def inside (X : Finset V5) (C : V5 → V4) (a b : V5) (O : Finset (Finset V5)) : ℕ :=
  3 * ((F0 X C a b).filter fun T => T.erase a ⊆ O.biUnion id).card
    + ((F1 X C a b).filter fun x => insert x.1 (x.2.erase a) ⊆ O.biUnion id).card + 3 * (O.filter fun S => EvenP C S a).card

open Classical in
lemma half_ge (s : Star X C p q) {a b : V5} (hab : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) {O : Finset (Finset V5)} (hO : O ⊆ ball X p q)
    (cO : Conn O) (nO : O.Nonempty) : inside X C a b O ≤ ∑ S ∈ O, half X C (ball X p q) a b S := by
  have hr : ring' X a b = ring' X p q := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ring_comm _ _
  unfold inside half
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ?_) ?_) ?_
  · -- F0
    have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := O) (t := F0 X C a b) (fun S T => S ∈ places (ball X p q) (T.erase a))
    unfold bipartiteAbove bipartiteBelow at dc
    rw [dc, card_filter]
    refine sum_le_sum fun T hT => ?_
    split_ifs with h
    · obtain ⟨t1, _, t3, _, t5⟩ := mem_filter.mp hT
      have l4 := (star_lemma4 s (c := T.erase a) (by rw [← hr]; exact t5) (by rw [card_erase_of_mem t3, (mem_tets.mp t1).2.1])).1
      obtain ⟨S, h1, h2⟩ := (places_spec l4).2.2 O hO nO cO h
      exact card_pos.mpr ⟨S, mem_filter.mpr ⟨h2, h1⟩⟩
    · exact Nat.zero_le _
  · -- F1
    have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := O) (t := F1 X C a b) (fun S x => place (ball X p q) (insert x.1 (x.2.erase a)) = S)
    unfold bipartiteAbove bipartiteBelow at dc
    rw [dc, card_filter]
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · obtain ⟨t1, _, t3, _, _, t5⟩ := mem_filter.mp hx
      have hh := hole_facts (mem_sigma.mp t1).2
      have c4 : (insert x.1 (x.2.erase a)).card = 4 := by
        rw [card_insert_of_notMem fun k => hh.1 (mem_erase.mp k).2, card_erase_of_mem t3, hh.2.2.1]
      have l4 := (star_lemma4 s (by rw [← hr]; exact t5) (by omega)).2 c4.ge
      exact card_pos.mpr ⟨_, mem_filter.mpr ⟨(place_spec l4).2 O hO nO cO h, rfl⟩⟩
    · exact Nat.zero_le _
  · rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **The damage on a connected part is at least the sum of the charges of all broken facts on its corners.** -/
theorem dmg_ge (s : Star X C p q) {O : Finset (Finset V5)} (hO : O ⊆ ball X p q) (cO : Conn O) (nO : O.Nonempty) :
    inside X C p q O + inside X C q p O + ((F3 X C p q).filter fun x => insert x.1 x.2 ⊆ O.biUnion id).card ≤ ∑ S ∈ O, dmg X C p q S := by
  unfold dmg
  rw [sum_add_distrib, sum_add_distrib]
  refine Nat.add_le_add (Nat.add_le_add (half_ge s (Or.inl ⟨rfl, rfl⟩) hO cO nO) (half_ge s (Or.inr ⟨rfl, rfl⟩) hO cO nO)) ?_
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := O) (t := F3 X C p q) (fun S x => place (ball X p q) (insert x.1 x.2) = S)
  unfold bipartiteAbove bipartiteBelow at dc
  rw [dc, card_filter]
  refine sum_le_sum fun x hx => ?_
  split_ifs with h
  · obtain ⟨_, t2, t3, t4, _⟩ := mem_filter.mp hx
    have c5 : (insert x.1 x.2).card = 5 := by rw [card_insert_of_notMem t3, t4.2.1]
    have l4 := (star_lemma4 s t2 (by omega)).2 (by omega)
    exact card_pos.mpr ⟨_, mem_filter.mpr ⟨(place_spec l4).2 O hO nO cO h, rfl⟩⟩
  · exact Nat.zero_le _

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.dmg_ge
