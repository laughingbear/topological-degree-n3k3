import Bend.StatementV

/-!
# P1088: the exact statement of Theorem 22
-/
open Finset
namespace Shapes.Bend

/-- **Theorem 22 of P1088**: in setting (B) (`a = (1, a2, p)`, `b = (0, 1, q)`, `x = (1, t, w)`, `t > a2` for all pairs) every family has `o(n²)` members, and the
bound depends on `n` only; no condition on the size of the numbers -/
def Theorem22 : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)),
  AtMost n A B X → C.OneSide → C.Family F → (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2
end Shapes.Bend
