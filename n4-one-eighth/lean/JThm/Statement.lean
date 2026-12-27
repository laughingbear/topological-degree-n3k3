import Curve.Final

/-!
# P984, Theorem J: free ratios and bent walls on one side together, one uphill direction

Vectors of `ℝ^5`: `a = (1, a2, p)`, `b = (0, 1, q)`, hubs `x = (1, t, w)` with `p, q, w` in `ℝ^3`.
-/
open Finset
namespace Shapes.JThm
open Shapes.Curve

variable {P Q X : Type}

/-- the three groups of vectors: `(1, a2_i, p_i)`, `(0, 1, q_j)`, `(1, t_x, w_x)`; `p, q, w` are points of `ℝ^3` (three numbers) -/
structure Conf (P Q X : Type) where
  a2 : P → ℝ
  p : P → Aff
  q : Q → Aff
  t : X → ℝ
  w : X → Aff

/-- vectors of `ℝ^5` -/
abbrev R5 := ℝ × ℝ × ℝ × ℝ × ℝ

def Conf.va (K : Conf P Q X) (i : P) : R5 := (1, K.a2 i, K.p i)
def Conf.vb (K : Conf P Q X) (j : Q) : R5 := (0, 1, K.q j)
def Conf.vx (K : Conf P Q X) (x : X) : R5 := (1, K.t x, K.w x)

/-- **member**: a linear function on `ℝ^5` that is `0` at the three vectors `a_i, b_j, x` and `> 0` at all the others -/
def Member (K : Conf P Q X) (m : P × Q × X) : Prop := ∃ y : R5 →ₗ[ℝ] ℝ,
  y (K.va m.1) = 0 ∧ y (K.vb m.2.1) = 0 ∧ y (K.vx m.2.2) = 0 ∧
  (∀ i, i ≠ m.1 → 0 < y (K.va i)) ∧ (∀ j, j ≠ m.2.1 → 0 < y (K.vb j)) ∧ ∀ x, x ≠ m.2.2 → 0 < y (K.vx x)

/-- **family**: members, no two of which share two vectors -/
def Family (K : Conf P Q X) (M : Finset (P × Q × X)) : Prop :=
  (∀ m ∈ M, Member K m) ∧ ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
    ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)

/-- scalar product of two points of `ℝ^3` -/
def dot (u v : Aff) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- **the uphill condition (DIR)**: `t_x - a2_i > 0` for all pairs, and one direction `e` of `ℝ^3` with `e · (p_i + (t_x - a2_i) q_j - w_x) > 0` for all
triples -/
def Uphill (K : Conf P Q X) : Prop := (∀ i x, 0 < K.t x - K.a2 i) ∧ ∃ e : Aff, ∀ i j x, 0 < dot e (K.p i + (K.t x - K.a2 i) • K.q j - K.w x)

/-- **Theorem J of P984**: with the uphill condition a family has at most `C n^(2 - 1/60)` members -/
def TheoremJ : Prop := ∃ C : ℝ, ∀ (n : ℕ) (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Conf P Q X) (M : Finset (P × Q × X)),
  Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → Uphill K → Family K M → (M.card : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / 60 : ℝ)

/-! ### in a chart of the plane -/

/-- a member seen at the point `v` of the plane; `p, q, w` are now affine functions of the plane, `f = min (p_i - a2_i g)`, `g = min q_j` -/
def At (K : Conf P Q X) (m : P × Q × X) (v : ℝ × ℝ) : Prop :=
  (∀ i, i ≠ m.1 → ev (K.p m.1) v - K.a2 m.1 * ev (K.q m.2.1) v < ev (K.p i) v - K.a2 i * ev (K.q m.2.1) v) ∧
  (∀ j, j ≠ m.2.1 → ev (K.q m.2.1) v < ev (K.q j) v) ∧
  ev (K.p m.1) v + (K.t m.2.2 - K.a2 m.1) * ev (K.q m.2.1) v - ev (K.w m.2.2) v = 0 ∧
  ∀ y, y ≠ m.2.2 → ev (K.p m.1) v + (K.t y - K.a2 m.1) * ev (K.q m.2.1) v - ev (K.w y) v < 0

/-- the uphill condition in the chart, with the first axis as direction -/
structure Up (K : Conf P Q X) : Prop where
  s : ∀ i x, 0 < K.t x - K.a2 i
  d : ∀ i j x, 0 < (K.p i).1 + (K.t x - K.a2 i) * (K.q j).1 - (K.w x).1

/-- no two triples share two corners -/
def Disj (M : Finset (P × Q × X)) : Prop := ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
  ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)

/-- **sorted by `b`**: going up along the curve, the members of each `b` come one after the other -/
def Sorted (M : Finset (P × Q × X)) (v : P × Q × X → ℝ × ℝ) : Prop :=
  ∀ m1 ∈ M, ∀ m2 ∈ M, ∀ m3 ∈ M, (v m1).2 < (v m2).2 → (v m2).2 < (v m3).2 → m1.2.1 = m3.2.1 → m2.2.1 = m1.2.1

/-- **the second statement of Theorem J**: families sorted by `b`, in one chart, have at most `C n^(7/4)` members -/
def SortedJ : Prop := ∃ C : ℝ, ∀ (n : ℕ) (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Conf P Q X) (M : Finset (P × Q × X)) (v : P × Q × X → ℝ × ℝ),
  Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → Up K → (∀ m ∈ M, At K m (v m)) → Disj M → Sorted M v → (M.card : ℝ) ≤ C * (n : ℝ) ^ (7 / 4 : ℝ)

end Shapes.JThm
