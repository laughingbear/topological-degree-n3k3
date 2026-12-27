import Mathlib

/-!
# Signs of 4x4 determinants
Vectors live in `V4 = Fin 4 → ℝ`.  `D a b c d` is the determinant with rows `a b c d`,
`X a b c d` is the Boolean "the determinant is positive".
-/
namespace TwoPolygons

abbrev V4 := Fin 4 → ℝ

/-- determinant with rows `a, b, c, d` -/
noncomputable def D (a b c d : V4) : ℝ := Matrix.det !![a 0, a 1, a 2, a 3; b 0, b 1, b 2, b 3; c 0, c 1, c 2, c 3; d 0, d 1, d 2, d 3]

lemma D_eq (a b c d : V4) : D a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
  - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
  + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
  - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  unfold D
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

attribute [irreducible] D

lemma D_swap12 (a b c d : V4) : D b a c d = - D a b c d := by simp only [D_eq]; ring
lemma D_swap23 (a b c d : V4) : D a c b d = - D a b c d := by simp only [D_eq]; ring
lemma D_swap34 (a b c d : V4) : D a b d c = - D a b c d := by simp only [D_eq]; ring

/-- three-term Grassmann-Pluecker relation -/
lemma GP (a b c d e f : V4) :
    D a b c d * D a b e f - D a b c e * D a b d f + D a b c f * D a b d e = 0 := by
  simp only [D_eq]; ring

end TwoPolygons
