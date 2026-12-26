import BelowSixth.Final
/-! The same bound with the better constant that the count in Lean gives. -/
open Finset TwoPolygons
namespace Shapes.P707
theorem allEdgesBound_better (X : Finset V5) (C : V5 → V4) (z : V4) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (hall : AllEdges X) (hC : General X C z) :
    (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 6 - 4 / 10 ^ 12) * (X.card : ℝ) ^ 2 := all_edges_bound localBound hX h5 h6 hall z hC
end Shapes.P707
#print axioms Shapes.P707.allEdgesBound_better
