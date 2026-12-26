import Priced.FinalP
open Shapes Shapes.P707 Shapes.P707.Priced TwoPolygons
#print axioms priced_bound
#print axioms hfin_cert1
#print axioms pprice_cert1
#print axioms section7
#print axioms cert1_from_H
#check @priced_bound
set_option pp.all false in
#print PricedBound
#print AllEdges
#print EdgeOf
#print Config
#print General
#print IsFacet
#print Reg
#print Covers
#print cov
#print Cx
set_option pp.explicit true in
#print PricedBound
example : ∀ (X : Finset (Fin 5 → ℝ)) (hX : Config X) (h5 : 5 ≤ X.card) (C : (Fin 5 → ℝ) → (Fin 4 → ℝ)) (z : Fin 4 → ℝ),
  7 ≤ X.card → AllEdges X → General X C z →
  |(shapeDegree X hX h5 C z : ℝ)| ≤ (1/6 - (32347/2500000)/840) * (X.card : ℝ)^2 := priced_bound
example : (1.54e-5 : ℝ) < (32347/2500000)/840 ∧ (32347/2500000 : ℝ)/840 < 1.541e-5 := by norm_num
example : cert1.eps = 32347/2500000 := by unfold Wts.eps cert1; norm_num
