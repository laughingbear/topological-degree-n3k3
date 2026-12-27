import Mathlib

/-!
# P1062, Theorem 4 and Corollary 2 (a), (b): the exact statements

`ℝ^3 = P3` (three numbers), a corner of `ℝ^4 = V4` is `(w, t)` written `(w1, w2, w3, t)`.
-/
open Finset
namespace Shapes.Bend

abbrev P3 := ℝ × ℝ × ℝ
abbrev V4 := ℝ × ℝ × ℝ × ℝ

/-- the point `(w, t)` of `ℝ^4` -/
def at4 (w : P3) (t : ℝ) : V4 := (w.1, w.2.1, w.2.2, t)

/-- the corners of a convex shape in `ℝ^4`: `A` above the hyperplane `t = 0`, `B` below it, `X` (hubs) in it.
(That they are in convex position is not asked: a corner that is none can only spoil members.) -/
structure Shape (A B X : Type) where
  wa : A → P3
  ta : A → ℝ
  wb : B → P3
  tb : B → ℝ
  wx : X → P3
  above : ∀ i, 0 < ta i
  below : ∀ j, tb j < 0

/-- **member**: an affine function `y + c` that is `0` at the corners `a, b, x` and `> 0` at all other corners -/
def Shape.Member {A B X : Type} (S : Shape A B X) (m : A × B × X) : Prop := ∃ (y : V4 →ₗ[ℝ] ℝ) (c : ℝ),
  y (at4 (S.wa m.1) (S.ta m.1)) + c = 0 ∧ y (at4 (S.wb m.2.1) (S.tb m.2.1)) + c = 0 ∧ y (at4 (S.wx m.2.2) 0) + c = 0 ∧
  (∀ i, i ≠ m.1 → 0 < y (at4 (S.wa i) (S.ta i)) + c) ∧ (∀ j, j ≠ m.2.1 → 0 < y (at4 (S.wb j) (S.tb j)) + c) ∧
  ∀ k, k ≠ m.2.2 → 0 < y (at4 (S.wx k) 0) + c

/-- any two of `a, b, x` fix the third -/
def NoShare {A B X : Type} (F : Finset (A × B × X)) : Prop := ∀ m ∈ F, ∀ m' ∈ F, m ≠ m' →
  ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)

/-- `h(a, b)`: the point where the segment `ab` meets the hyperplane `t = 0` -/
noncomputable def Shape.hit {A B X : Type} (S : Shape A B X) (i : A) (j : B) : P3 :=
  (1 / (S.ta i - S.tb j)) • ((-S.tb j) • S.wa i + S.ta i • S.wb j)

/-- **Theorem 4 of P1062.** `e + c = 0` is the plane `E` in the hyperplane `t = 0`; if for every member the hub and the point `h(a, b)` lie strictly on
different sides of `E`, then there are at most `C N K^(1/2)` members, `N = |A| + |B|`, `K` = number of hubs used -/
def Theorem4 : Prop := ∃ C : ℝ, ∀ (A B X : Type) [Fintype A] [Fintype B] [DecidableEq X] (S : Shape A B X) (F : Finset (A × B × X)) (e : P3 →ₗ[ℝ] ℝ) (c : ℝ),
  (∀ m ∈ F, S.Member m) → NoShare F → (∀ m ∈ F, (e (S.wx m.2.2) + c) * (e (S.hit m.1 m.2.1) + c) < 0) →
  (F.card : ℝ) ≤ C * (Fintype.card A + Fintype.card B) * Real.sqrt (F.image fun m => m.2.2).card

/-! ### walls bent on both sides (the setting of P1050) -/

abbrev R5 := ℝ × ℝ × P3

/-- the three groups of vectors of `ℝ^5`: `a = (1, a2, p)`, `b = (b1, 1, q)`, `x = (c1, c2, w)` -/
structure Bent (A B X : Type) where
  a2 : A → ℝ
  p : A → P3
  b1 : B → ℝ
  q : B → P3
  c1 : X → ℝ
  c2 : X → ℝ
  w : X → P3

namespace Bent
variable {A B X : Type} (K : Bent A B X)
def va (i : A) : R5 := (1, K.a2 i, K.p i)
def vb (j : B) : R5 := (K.b1 j, 1, K.q j)
def vx (k : X) : R5 := (K.c1 k, K.c2 k, K.w k)

/-- **member**: a linear function on `ℝ^5` that is `0` at the three vectors `a, b, x` and `> 0` at all the others -/
def Member (m : A × B × X) : Prop := ∃ y : R5 →ₗ[ℝ] ℝ,
  y (K.va m.1) = 0 ∧ y (K.vb m.2.1) = 0 ∧ y (K.vx m.2.2) = 0 ∧
  (∀ i, i ≠ m.1 → 0 < y (K.va i)) ∧ (∀ j, j ≠ m.2.1 → 0 < y (K.vb j)) ∧ ∀ k, k ≠ m.2.2 → 0 < y (K.vx k)

/-- the conditions on the bends, `a2 b1 < 1` for all pairs, and `c1, c2 > 0` -/
def Bends : Prop := (∀ i j, K.a2 i * K.b1 j < 1) ∧ ∀ k, 0 < K.c1 k ∧ 0 < K.c2 k

/-- the common height of the pair `a, b` for the ratio `ρ`: `λ p + μ q` with `λ a + μ b = (1, ρ, λ p + μ q)` -/
noncomputable def height (ρ : ℝ) (i : A) (j : B) : P3 :=
  ((1 - ρ * K.b1 j) / (1 - K.a2 i * K.b1 j)) • K.p i + ((ρ - K.a2 i) / (1 - K.a2 i * K.b1 j)) • K.q j

/-- **the conditions for one ratio `ρ`**: `a2 < ρ`, `b1 < 1/ρ` for all corners, and one uphill direction `e` for all triples whose hub has the ratio
`c2/c1 = ρ`; the hub is scaled to `(1, ρ, w/c1)` -/
def Uphill (ρ : ℝ) : Prop := (∀ i, K.a2 i < ρ) ∧ (∀ j, K.b1 j < 1 / ρ) ∧
  ∃ e : P3 →ₗ[ℝ] ℝ, ∀ i j k, K.c2 k = ρ * K.c1 k → 0 < e ((1 / K.c1 k) • K.w k - K.height ρ i j)
end Bent

/-- **Corollary 2 (a)**: equal ratios (scaled to `1`), both sides bent, one uphill direction for all triples: at most `C n^(3/2)` members -/
def Corollary2a : Prop := ∃ C : ℝ, ∀ (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (K : Bent A B X) (F : Finset (A × B × X)),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → K.Bends → (∀ k, K.c1 k = 1 ∧ K.c2 k = 1) → K.Uphill 1 →
  (∀ m ∈ F, K.Member m) → NoShare F → (F.card : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

/-- **Corollary 2 (b)**: at most `r` ratios, the uphill direction may depend on the ratio: at most `C r^(1/2) n^(3/2)` members -/
def Corollary2b : Prop := ∃ C : ℝ, ∀ (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (K : Bent A B X) (F : Finset (A × B × X)) (Rat : Finset ℝ),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → K.Bends → (∀ k, K.c2 k / K.c1 k ∈ Rat) → (∀ k, K.Uphill (K.c2 k / K.c1 k)) →
  (∀ m ∈ F, K.Member m) → NoShare F → (F.card : ℝ) ≤ C * (Rat.card : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)

/-- **the Theorem of P1050**: in the setting of Corollary 2 (a) every family has only `o(n²)` members -/
def TheoremP1050 : Prop := ∀ δ : ℝ, 0 < δ → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (K : Bent A B X) (F : Finset (A × B × X)),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → K.Bends → (∀ k, K.c1 k = 1 ∧ K.c2 k = 1) → K.Uphill 1 →
  (∀ m ∈ F, K.Member m) → NoShare F → (F.card : ℝ) ≤ δ * (n : ℝ) ^ 2
end Shapes.Bend
