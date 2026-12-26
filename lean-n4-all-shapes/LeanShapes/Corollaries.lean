import LeanShapes.SmallShapes

/-!
# Corollaries 1.2 and 1.10 of Addendum 55
-/
open TwoPolygons

namespace Shapes

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

/-- **Corollary 2**: the bounds (7), (8), (9) without `M`, for all shapes with at least 5 corners. -/
theorem corollary_2 (hall : (surf X hX h5).verts = X) {C : V5 → V4} {z : V4} (hC : General X C z) :
    56 * |shapeDegree X hX h5 C z| ≤ 9 * (X.card : ℤ) ^ 2 - 33 * X.card + 2 * E3 X ∧
    416 * |shapeDegree X hX h5 C z| ≤ 63 * (X.card : ℤ) ^ 2 - 249 * X.card + 19 * oddEdges X ∧
    432 * |shapeDegree X hX h5 C z| ≤ 72 * (X.card : ℤ) ^ 2 - 252 * X.card - 19 * E4 X := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := theorem_1 hX h5 hall hC
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Corollary 3** (near 1/6), without the statement on `min(p, q)`: if `|deg| ≥ (1/6 - δ) V²`, then almost all pairs are
edges, at least about `V²/6` edges have degree 3, at least about `V²/3` have odd degree, and few have degree 4. -/
theorem corollary_3 (hall : (surf X hX h5).verts = X) {C : V5 → V4} {z : V4} (hC : General X C z) {δ : ℝ}
    (hd : (1 / 6 - δ) * (X.card : ℝ) ^ 2 ≤ |(shapeDegree X hX h5 C z : ℝ)|) :
    (missing X : ℝ) ≤ 12 * δ * (X.card : ℝ) ^ 2 ∧
    (1 / 6 - 28 * δ) * (X.card : ℝ) ^ 2 ≤ E3 X ∧
    (1 / 3 - 416 / 19 * δ) * (X.card : ℝ) ^ 2 ≤ oddEdges X ∧
    (E4 X : ℝ) ≤ 432 / 19 * δ * (X.card : ℝ) ^ 2 := by
  obtain ⟨b1, _⟩ := theorem_1 hX h5 hall hC
  obtain ⟨b7, b8, b9⟩ := corollary_2 hX h5 hall hC
  have c1 : (12 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 2 * (X.card : ℝ) ^ 2 - 7 * X.card - missing X := by exact_mod_cast b1
  have c7 : (56 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 9 * (X.card : ℝ) ^ 2 - 33 * X.card + 2 * E3 X := by exact_mod_cast b7
  have c8 : (416 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 63 * (X.card : ℝ) ^ 2 - 249 * X.card + 19 * oddEdges X := by
    exact_mod_cast b8
  have c9 : (432 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 72 * (X.card : ℝ) ^ 2 - 252 * X.card - 19 * E4 X := by exact_mod_cast b9
  have hV : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end
end Shapes
