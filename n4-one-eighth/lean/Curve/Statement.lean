import Mathlib

/-!
# P832, Theorem 4: families on one curve have at most `2|X| + 27 (|P||Q||X|)^(1/2)` members

Setting of P825 section 3 and P829: `f` = the smallest of finitely many affine functions `p` of the plane, `g` = the smallest of finitely many `q`,
hubs `x = (t_x, h_x)`, `t_x > 0`.
-/
open Finset

namespace Shapes.Curve

/-- an affine function of the plane: `(a, b, c)` stands for `a v1 + b v2 + c` -/
abbrev Aff := ℝ × ℝ × ℝ

/-- its value at the point `v` -/
def ev (p : Aff) (v : ℝ × ℝ) : ℝ := p.1 * v.1 + p.2.1 * v.2 + p.2.2

/-- pieces of `f`, pieces of `g`, hubs -/
structure Conf (P Q X : Type) where
  p : P → Aff
  q : Q → Aff
  t : X → ℝ
  h : X → ℝ
  tpos : ∀ x, 0 < t x

variable {P Q X : Type}

/-- **member** `(i, j, x)`: there is a point `v` strictly inside the cell of `p_i` (so `f = p_i` there) and strictly inside the cell of `q_j`, with
`F_x(v) = f + t_x g - h_x = 0` and `F_y(v) < 0` for every other hub `y` -/
def Member (K : Conf P Q X) (m : P × Q × X) : Prop := ∃ v : ℝ × ℝ,
  (∀ i, i ≠ m.1 → ev (K.p m.1) v < ev (K.p i) v) ∧ (∀ j, j ≠ m.2.1 → ev (K.q m.2.1) v < ev (K.q j) v) ∧
  ev (K.p m.1) v + K.t m.2.2 * ev (K.q m.2.1) v - K.h m.2.2 = 0 ∧
  ∀ y, y ≠ m.2.2 → ev (K.p m.1) v + K.t y * ev (K.q m.2.1) v - K.h y < 0

/-- **family**: members of which no two share a pair `(p,q)`, `(p,x)` or `(q,x)` -/
def Family (K : Conf P Q X) (M : Finset (P × Q × X)) : Prop :=
  (∀ m ∈ M, Member K m) ∧ ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
    ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)

/-- **signs (+)**: there are linear coordinates of the plane (basis vectors `e`, `d`) in which every gradient of `f` has both coordinates `> 0` and every
gradient of `g` has first coordinate `> 0` and second coordinate `< 0` -/
def SignsPlus (K : Conf P Q X) : Prop := ∃ e d : ℝ × ℝ, e.1 * d.2 - e.2 * d.1 ≠ 0 ∧
  (∀ i, 0 < (K.p i).1 * e.1 + (K.p i).2.1 * e.2 ∧ 0 < (K.p i).1 * d.1 + (K.p i).2.1 * d.2) ∧
  ∀ j, 0 < (K.q j).1 * e.1 + (K.q j).2.1 * e.2 ∧ (K.q j).1 * d.1 + (K.q j).2.1 * d.2 < 0

/-- **Theorem 4 of P832.** -/
def Theorem4 : Prop := ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Conf P Q X) (M : Finset (P × Q × X)), SignsPlus K → Family K M →
  (M.card : ℝ) ≤ 2 * Fintype.card X + 27 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X)

/-- its second sentence: `lambda_+(n) ≤ 29 n^(3/2)` -/
def Theorem4n : Prop := ∀ (n : ℕ) (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Conf P Q X) (M : Finset (P × Q × X)),
  Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → SignsPlus K → Family K M → (M.card : ℝ) ≤ 29 * (n : ℝ) ^ (3 / 2 : ℝ)

end Shapes.Curve
