import TwoPolygons.Signs

/-!
# P926: for some M no complete M x M grid is free of crossings, shared edges and circles of three

Definitions as on the pages P922 (section 1), P924 (part D) and P926. A point is a ray of `R^4`, given by a vector.
-/
open Finset TwoPolygons

namespace Shapes.Grid

/-- a triangle: three vectors of `R^4`, one for each corner ray -/
abbrev Tri := Fin 3 → V4

/-- two vectors give the same ray -/
def SameRay (u v : V4) : Prop := ∃ c : ℝ, 0 < c ∧ u = c • v

/-- a real triangle: its three rays are independent -/
def RealTri (T : Tri) : Prop := LinearIndependent ℝ T

/-- the ray of `p` is a corner of `T` -/
def Corner (p : V4) (T : Tri) : Prop := ∃ i, SameRay p (T i)

/-- the vector of the cone over `T` with the weights `w` -/
def comb (w : Fin 3 → ℝ) (T : Tri) : V4 := ∑ i, w i • T i

/-- two triangles share an edge: two different corners of `T` are corners of `U` -/
def ShareEdge (T U : Tri) : Prop := ∃ i j, i ≠ j ∧ Corner (T i) U ∧ Corner (T j) U

/-- two triangles cross: their cones have a common vector which, seen from `T`, uses a corner that is not a corner of `U` -/
def Cross (T U : Tri) : Prop := ∃ w z : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ z i) ∧ comb w T = comb z U ∧ ∃ i, 0 < w i ∧ ¬ Corner (T i) U

/-- the difference `x - z` (`x` in the cone of `T`, `z` in the cone of `U`) uses with positive weight a corner that `T` and `U` do not share -/
def Uses (x : Fin 3 → ℝ) (T : Tri) (z : Fin 3 → ℝ) (U : Tri) : Prop :=
  (∃ i, 0 < x i ∧ ¬ Corner (T i) U) ∨ ∃ i, 0 < z i ∧ ¬ Corner (U i) T

/-- three triangles overlap in a circle: `v = x1 - z2 = x2 - z3 = x3 - z1` with `x_i`, `z_i` in the cone of `T_i` -/
def Circle (T1 T2 T3 : Tri) : Prop := ∃ (v : V4) (x1 z1 x2 z2 x3 z3 : Fin 3 → ℝ),
  ((∀ i, 0 ≤ x1 i) ∧ (∀ i, 0 ≤ z1 i) ∧ (∀ i, 0 ≤ x2 i) ∧ (∀ i, 0 ≤ z2 i) ∧ (∀ i, 0 ≤ x3 i) ∧ ∀ i, 0 ≤ z3 i) ∧
  v = comb x1 T1 - comb z2 T2 ∧ v = comb x2 T2 - comb z3 T3 ∧ v = comb x3 T3 - comb z1 T1 ∧
  (Uses x1 T1 z2 T2 ∨ Uses x2 T2 z3 T3 ∨ Uses x3 T3 z1 T1)

/-- the member of the grid in row `j` and column `k` -/
def member (a : ℤ → V4) (b c : ℕ → V4) (p : ℕ × ℕ) : Tri := ![a ((p.1 : ℤ) - p.2), b p.1, c p.2]

/-- the complete `M x M` grid on the points `a, b, c` consists of real triangles, no two members share an edge, no two cross,
no three overlap in a circle -/
def FreeGrid (M : ℕ) (a : ℤ → V4) (b c : ℕ → V4) : Prop :=
  (∀ p ∈ range M ×ˢ range M, RealTri (member a b c p)) ∧
  (∀ p ∈ range M ×ˢ range M, ∀ q ∈ range M ×ˢ range M, p ≠ q →
    ¬ ShareEdge (member a b c p) (member a b c q) ∧ ¬ Cross (member a b c p) (member a b c q)) ∧
  (∀ p ∈ range M ×ˢ range M, ∀ q ∈ range M ×ˢ range M, ∀ r ∈ range M ×ˢ range M, p ≠ q → q ≠ r → p ≠ r →
    ¬ Circle (member a b c p) (member a b c q) (member a b c r))

/-- **The grid theorem (P926).** -/
def GridTheorem : Prop := ∃ M : ℕ, ∀ (a : ℤ → V4) (b c : ℕ → V4), ¬ FreeGrid M a b c

end Shapes.Grid
