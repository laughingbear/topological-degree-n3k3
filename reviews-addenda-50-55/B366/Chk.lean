import Priced2.FinalQ
open Finset TwoPolygons Shapes Shapes.P707 Shapes.P707.Priced
set_option pp.fullNames true
#check @Shapes.P707.Priced.D2.priced_bound2
#print Shapes.P707.Priced.PricedBound
#print Shapes.P707.AllEdges
#print Shapes.EdgeOf
#print Shapes.Config
#print Shapes.General
#print Shapes.IsFacet
#print Shapes.shapeDegree
/-- the statement written out -/
example (X : Finset (Fin 5 → ℝ)) (hX : Shapes.Config X) (h5 : 5 ≤ X.card) (C : (Fin 5 → ℝ) → (Fin 4 → ℝ)) (z : Fin 4 → ℝ)
    (h7 : 7 ≤ X.card)
    (all : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ t, Shapes.IsFacet X t ∧ ({a, b} : Finset (Fin 5 → ℝ)) ⊆ t ∧ ({a, b} : Finset (Fin 5 → ℝ)).card = 2)
    (g : ∀ a b c d, Shapes.IsFacet X {a, b, c, d} → TwoPolygons.Reg (C a) (C b) (C c) (C d) z) :
    (|Shapes.shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 6 - 3118 / 10 ^ 8) * (X.card : ℝ) ^ 2 := by
  have h := Shapes.P707.Priced.D2.priced_bound2 X hX h5 C z h7 all g
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  norm_num
example : Shapes.P707.Priced.pats114.length = 114 := rfl
theorem pp : Shapes.P707.Priced.PPrice Shapes.P707.Priced.LCert2 := Shapes.P707.Priced.pprice_cert2
theorem hf : Shapes.P707.Priced.HFin Shapes.P707.Priced.Q.cert2 Shapes.P707.Priced.LCert2 := Shapes.P707.Priced.D2.hfin_cert2
#print axioms pp
#print axioms hf
#print axioms Shapes.P707.Priced.D2.priced_bound2
