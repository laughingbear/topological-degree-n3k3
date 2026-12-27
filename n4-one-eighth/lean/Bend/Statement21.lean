import Bend.StatementV

/-!
# P1082: the exact statements of Theorem 21 and Corollaries 21.1, 21.2
-/
open Finset
namespace Shapes.Bend

/-- **Theorem 21 of P1082**: for a class closed under deletion with (UP) and large `n`, no family with at least `c n²` members has a picture in which all three
angles of every member lie in `[s0, π - s0]`. (`n0` depends on `c`, `s0`, `f` only, not on the class.) -/
def Theorem21 : Prop := ∀ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) → ∀ c s0 : ℝ, 0 < c → c < 1 → 0 < s0 → s0 < 1 →
  ∃ n0 : ℕ, ∀ Q : Class, Q.Closed → Q.UP f → ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (g : E5 ≃ₗ[ℝ] E5) (F : Finset (A × B × X)),
  AtMost n A B X → Q n A B X C → C.Family F → c * (n : ℝ) ^ 2 ≤ F.card → ¬ Wide (C.pic g) F s0

/-- **Corollary 21.1 of P1082**: one side bent, any ratios, all numbers at most `R`, `t_x - a2 ≥ 1/R` -/
def Corollary211 : Prop := ∀ R : ℝ, 0 < R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)),
  (∀ n, AtMost n (A n) (B n) (X n)) → (∀ n, (C n).Bdd R) → (∀ n, (C n).OneSide) → (∀ n i k, 1 / R ≤ (C n).x k 1 - (C n).a i 1) → Few A B X C

/-- **Corollary 21.2 of P1082**: both sides bent, `r n = o(n)` different ratios `c2 : c1` -/
def Corollary212 : Prop := ∀ R : ℝ, 0 < R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)),
  (∀ n, AtMost n (A n) (B n) (X n)) → (∀ n, (C n).Bdd R) → (∀ n i, (C n).a i 0 = 1) → (∀ n j, (C n).b j 1 = 1) →
  (∀ n i j, 1 / R ≤ 1 - (C n).a i 1 * (C n).b j 0) → (∀ n k, 1 / R ^ 2 ≤ (C n).x k 0 ^ 2 + (C n).x k 1 ^ 2) →
  (∀ n i k, 1 / R ≤ (C n).x k 1 - (C n).a i 1 * (C n).x k 0) → (∀ n j k, 1 / R ≤ (C n).x k 0 - (C n).b j 0 * (C n).x k 1) →
  ∀ (r : ℕ → ℕ) (ρ : ∀ n, X n → Fin (r n)), Small r → (∀ n k k', ρ n k = ρ n k' → (C n).x k 0 * (C n).x k' 1 = (C n).x k' 0 * (C n).x k 1) → Few A B X C
end Shapes.Bend
