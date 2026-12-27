import Bend.Statement21
import Bend.Statement22

/-!
# P1099: the exact statements of Theorems 25 and 26
-/
open Finset
namespace Shapes.Bend
variable {A B X : Type}

/-- **the setting, both sides bent**: `a = (1, a2, p)`, `b = (b1, 1, q)`, `x = (c1, c2, w)`; `1 - a2 b1 > 0`, `c2 - a2 c1 > 0`, `c1 - b1 c2 > 0` for all pairs -/
def Vec.Both (C : Vec A B X) : Prop := (∀ i, C.a i 0 = 1) ∧ (∀ j, C.b j 1 = 1) ∧ (∀ i j, 0 < 1 - C.a i 1 * C.b j 0) ∧
  (∀ i k, 0 < C.x k 1 - C.a i 1 * C.x k 0) ∧ ∀ j k, 0 < C.x k 0 - C.b j 0 * C.x k 1

/-- **Theorem 25 of P1099**: at most `r n = o(n)` different ratios `c2 : c1` (two hubs with one label `ρ` have the same ratio); no other condition -/
def Theorem25 : Prop := ∀ (r : ℕ → ℕ), Small r → ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X)
  (ρ : X → Fin (r n)) (F : Finset (A × B × X)), AtMost n A B X → C.Both → (∀ k k', ρ k = ρ k' → C.x k 0 * C.x k' 1 = C.x k' 0 * C.x k 1) → C.Family F →
  (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- (UP) of P1099, section 10: in the setting, with an uphill direction, a family has at most `f n` members -/
def UPBoth (f : ℕ → ℝ) : Prop := ∀ (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X), AtMost n A B X → C.Both →
  (∃ E : E5 →ₗ[ℝ] ℝ, (∀ i, 0 < E (C.a i)) ∧ (∀ j, 0 < E (C.b j)) ∧ ∀ k, E (C.x k) < 0) → ∀ F : Finset (A × B × X), C.Family F → (F.card : ℝ) ≤ f n

/-- **Theorem 26 of P1099** (reduction): a bound `o(n²)` with an uphill direction gives `o(n²)` without one, any ratios -/
def Theorem26 : Prop := ∀ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) → UPBoth f →
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)),
  AtMost n A B X → C.Both → C.Family F → (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2
end Shapes.Bend
