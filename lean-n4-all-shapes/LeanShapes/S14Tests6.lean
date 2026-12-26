import LeanShapes.S14Tests
import LeanShapes.RowFc

/-! # Test of the bound with `E6` on the shape D (8 corners, all edges, E4 = 7, E6 = 5, degree -3) -/
open Finset TwoPolygons Function

namespace Shapes.Check
set_option maxRecDepth 1000000

/-- the word `E6`, unfolded -/
example (X : Finset V5) : E6 X = ((shapeEdges X).filter fun e => edgeDeg X e = 6).card := rfl

theorem exD6 : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧
    General X C z ∧ X.card = 8 ∧ missing X = 0 ∧ E4 X = 7 ∧ E6 X = 5 ∧ shapeDegree X hX h5 C z = -3 := by
  have h : okConf PD := by decide +kernel
  have hT : okList PD TD := by decide +kernel
  have hM : okMap MD zD := by decide +kernel
  have hn : 5 ≤ 8 := by norm_num
  have h5 : 5 ≤ (XX PD).card := by rw [card_XX PD h]; exact hn
  have c : ∀ (p : ℕ → Prop) [DecidablePred p], ((shapeEdges (XX PD)).filter fun e => p (edgeDeg (XX PD) e)).card = cnt TD p :=
    fun p _ => cnt_eq PD h hn hT p
  refine ⟨XX PD, config PD h hn, h5, CC PD MD, r4 zD, all_corners PD h hn hT _ _, general PD MD zD h hM, card_XX PD h, ?_, ?_, ?_, ?_⟩
  · have a := missing_eq PD h hn hT
    have b : cnt TD (fun _ => True) = 28 := by decide +kernel
    have d : Nat.choose 8 2 = 28 := rfl
    omega
  · exact (c fun k => k = 4).trans (by decide +kernel)
  · exact (c fun k => k = 6).trans (by decide +kernel)
  · rw [degree_val PD MD zD h hn hT hM]; decide +kernel

/-- the bound at this shape: `192 * 3 ≤ 2048 - 896 - 70 - 25` -/
example : (192 : ℤ) * |(-3 : ℤ)| ≤ 32 * 8 ^ 2 - 112 * 8 - 10 * 7 - 5 * 5 := by
  obtain ⟨X, hX, h5, C, z, h1, h2, a, b, c, d, e⟩ := exD6
  have := bound_E6 hX h5 h1 b h2
  rw [a, c, d, e] at this; exact_mod_cast this

/-- the bound with `2 |deg|` in place of `|deg|` is false -/
theorem no_E6 : ¬ ∀ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (_ : (surf X hX h5).verts = X) (_ : missing X = 0)
    (C : V5 → V4) (z : V4), General X C z →
    192 * (2 * |shapeDegree X hX h5 C z|) ≤ 32 * (X.card : ℤ) ^ 2 - 112 * X.card - 10 * E4 X - 5 * E6 X := by
  intro H
  obtain ⟨X, hX, h5, C, z, h1, h2, a, b, c, d, e⟩ := exD6
  have := H X hX h5 h1 b C z h2
  rw [a, c, d, e] at this; norm_num at this

#check @bound_E6
#check @bound_R6
#check @rowFc
#print axioms bound_E6
#print axioms bound_R6
#print axioms rowFc
#print axioms no_two_middles
#print axioms Ring.different
#print axioms exD6
#print axioms no_E6
end Shapes.Check
