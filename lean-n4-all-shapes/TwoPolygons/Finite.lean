import TwoPolygons.Signs
/-!
# Finite sign lemmas
All lemmas about six vectors in general position are checked over the Boolean solutions of the
Grassmann-Pluecker sign relations by `decide +kernel` (no extra axioms).
-/
set_option linter.unusedSimpArgs false
namespace TwoPolygons

/-- `true` iff the determinant is negative -/
noncomputable def nb (a b c d : V4) : Bool := decide (D a b c d < 0)

lemma neg_flip {x : ℝ} (h : x ≠ 0) : decide (-x < 0) = !decide (x < 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h.le, h]
  · simp [h, h.le, not_lt.mpr h.le]
lemma nb_swap12 {a b c d : V4} (h : D a b c d ≠ 0) : nb b a c d = !nb a b c d := by
  unfold nb; rw [D_swap12]; exact neg_flip h
lemma nb_swap23 {a b c d : V4} (h : D a b c d ≠ 0) : nb a c b d = !nb a b c d := by
  unfold nb; rw [D_swap23]; exact neg_flip h
lemma nb_swap34 {a b c d : V4} (h : D a b c d ≠ 0) : nb a b d c = !nb a b c d := by
  unfold nb; rw [D_swap34]; exact neg_flip h

/-- Boolean form of the three-term relation -/
def gpB (a b c d e f : Bool) : Bool := !(((a ^^ b) != (c ^^ d)) && ((a ^^ b) == (e ^^ f)))

lemma mul_sign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (x * y < 0) = (decide (x < 0) ^^ decide (y < 0)) := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · have := mul_pos_of_neg_of_neg h k
    simp [h, k, not_lt.mpr this.le]
  · simp [h, k.le, mul_neg_of_neg_of_pos h k]
  · simp [k, h.le, mul_neg_of_pos_of_neg h k]
  · have := mul_pos h k
    simp [not_lt.mpr k.le, not_lt.mpr h.le, not_lt.mpr this.le]

lemma gpB_of {p q r s t u : ℝ} (h1 : p ≠ 0) (h2 : q ≠ 0) (h3 : r ≠ 0) (h4 : s ≠ 0) (h5 : t ≠ 0) (h6 : u ≠ 0)
    (key : p * q - r * s + t * u = 0) :
    gpB (decide (p < 0)) (decide (q < 0)) (decide (r < 0)) (decide (s < 0)) (decide (t < 0)) (decide (u < 0)) = true := by
  unfold gpB
  rw [← mul_sign h1 h2, ← mul_sign h3 h4, ← mul_sign h5 h6]
  have n1 := mul_ne_zero h1 h2
  have n2 := mul_ne_zero h3 h4
  have n3 := mul_ne_zero h5 h6
  generalize p * q = x at *
  generalize r * s = y at *
  generalize t * u = z at *
  rcases lt_or_gt_of_ne n1 with k1 | k1 <;> rcases lt_or_gt_of_ne n2 with k2 | k2 <;>
  rcases lt_or_gt_of_ne n3 with k3 | k3 <;>
  simp [k1, k2, k3, not_lt.mpr k1.le, not_lt.mpr k2.le, not_lt.mpr k3.le] <;> linarith

/-- general position of six vectors -/
structure Gen6 (a b c d e f : V4) : Prop where
  h0 : D a b c d ≠ 0
  h1 : D a b c e ≠ 0
  h2 : D a b c f ≠ 0
  h3 : D a b d e ≠ 0
  h4 : D a b d f ≠ 0
  h5 : D a b e f ≠ 0
  h6 : D a c d e ≠ 0
  h7 : D a c d f ≠ 0
  h8 : D a c e f ≠ 0
  h9 : D a d e f ≠ 0
  h10 : D b c d e ≠ 0
  h11 : D b c d f ≠ 0
  h12 : D b c e f ≠ 0
  h13 : D b d e f ≠ 0
  h14 : D c d e f ≠ 0

/-- the fifteen GP relations of six vectors, in lexicographically ordered minors -/
def gpAll (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : Bool :=
  gpB x0 x5 x1 x4 x2 x3 &&
  gpB x0 x8 x1 x7 x2 x6 &&
  gpB x0 x9 x3 x7 x4 x6 &&
  gpB x1 x9 x3 x8 x5 x6 &&
  gpB x2 x9 x4 x8 x5 x7 &&
  gpB x0 x12 x1 x11 x2 x10 &&
  gpB x0 x13 x3 x11 x4 x10 &&
  gpB x1 x13 x3 x12 x5 x10 &&
  gpB x2 x13 x4 x12 x5 x11 &&
  gpB x0 x14 x6 x11 x7 x10 &&
  gpB x1 x14 x6 x12 x8 x10 &&
  gpB x2 x14 x7 x12 x8 x11 &&
  gpB x3 x14 x6 x13 x9 x10 &&
  gpB x4 x14 x7 x13 x9 x11 &&
  gpB x5 x14 x8 x13 x9 x12

/-- apply a Boolean predicate to the fifteen signs of six vectors -/
noncomputable def app6 {α : Type} (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → α)
    (a b c d e f : V4) : α :=
  P (nb a b c d) (nb a b c e) (nb a b c f) (nb a b d e) (nb a b d f) (nb a b e f) (nb a c d e)
    (nb a c d f) (nb a c e f) (nb a d e f) (nb b c d e) (nb b c d f) (nb b c e f) (nb b d e f) (nb c d e f)

set_option maxHeartbeats 4000000 in
lemma gpAll_of_gen {a b c d e f : V4} (h : Gen6 a b c d e f) : app6 gpAll a b c d e f = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have k0 := gpB_of h0 h5 h1 h4 h2 h3 (show D a b c d * D a b e f - D a b c e * D a b d f + D a b c f * D a b d e = 0 by simp only [D_eq]; ring)
  have k1 := gpB_of h0 h8 h1 h7 h2 h6 (show D a b c d * D a c e f - D a b c e * D a c d f + D a b c f * D a c d e = 0 by simp only [D_eq]; ring)
  have k2 := gpB_of h0 h9 h3 h7 h4 h6 (show D a b c d * D a d e f - D a b d e * D a c d f + D a b d f * D a c d e = 0 by simp only [D_eq]; ring)
  have k3 := gpB_of h1 h9 h3 h8 h5 h6 (show D a b c e * D a d e f - D a b d e * D a c e f + D a b e f * D a c d e = 0 by simp only [D_eq]; ring)
  have k4 := gpB_of h2 h9 h4 h8 h5 h7 (show D a b c f * D a d e f - D a b d f * D a c e f + D a b e f * D a c d f = 0 by simp only [D_eq]; ring)
  have k5 := gpB_of h0 h12 h1 h11 h2 h10 (show D a b c d * D b c e f - D a b c e * D b c d f + D a b c f * D b c d e = 0 by simp only [D_eq]; ring)
  have k6 := gpB_of h0 h13 h3 h11 h4 h10 (show D a b c d * D b d e f - D a b d e * D b c d f + D a b d f * D b c d e = 0 by simp only [D_eq]; ring)
  have k7 := gpB_of h1 h13 h3 h12 h5 h10 (show D a b c e * D b d e f - D a b d e * D b c e f + D a b e f * D b c d e = 0 by simp only [D_eq]; ring)
  have k8 := gpB_of h2 h13 h4 h12 h5 h11 (show D a b c f * D b d e f - D a b d f * D b c e f + D a b e f * D b c d f = 0 by simp only [D_eq]; ring)
  have k9 := gpB_of h0 h14 h6 h11 h7 h10 (show D a b c d * D c d e f - D a c d e * D b c d f + D a c d f * D b c d e = 0 by simp only [D_eq]; ring)
  have k10 := gpB_of h1 h14 h6 h12 h8 h10 (show D a b c e * D c d e f - D a c d e * D b c e f + D a c e f * D b c d e = 0 by simp only [D_eq]; ring)
  have k11 := gpB_of h2 h14 h7 h12 h8 h11 (show D a b c f * D c d e f - D a c d f * D b c e f + D a c e f * D b c d f = 0 by simp only [D_eq]; ring)
  have k12 := gpB_of h3 h14 h6 h13 h9 h10 (show D a b d e * D c d e f - D a c d e * D b d e f + D a d e f * D b c d e = 0 by simp only [D_eq]; ring)
  have k13 := gpB_of h4 h14 h7 h13 h9 h11 (show D a b d f * D c d e f - D a c d f * D b d e f + D a d e f * D b c d f = 0 by simp only [D_eq]; ring)
  have k14 := gpB_of h5 h14 h8 h13 h9 h12 (show D a b e f * D c d e f - D a c e f * D b d e f + D a d e f * D b c e f = 0 by simp only [D_eq]; ring)
  simp only [app6, gpAll, nb, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, Bool.and_self]

/-- signed crossing number of the arc `[p,q]` with the triangle `(a,b,c)`, from the five signs
`abcp, abcq, bcpq, acpq, abpq` -/
def gB (A B X Y Z : Bool) : ℤ :=
  if (A != B) && (X == B) && (Y != B) && (Z == B) then (if B then -1 else 1) else 0
noncomputable def g (a b c p q : V4) : ℤ :=
  gB (nb a b c p) (nb a b c q) (nb b c p q) (nb a c p q) (nb a b p q)

/-- signed indicator of `p ∈ cone(a,b,c,d)`, from the signs `abcd, abcp, abdp, acdp, bcdp` -/
def sB (T A B C E : Bool) : ℤ :=
  if (A == T) && (B != T) && (C == T) && (E != T) then (if T then -1 else 1) else 0
noncomputable def sg (a b c d p : V4) : ℤ :=
  sB (nb a b c d) (nb a b c p) (nb a b d p) (nb a c d p) (nb b c d p)

/-- a predicate that holds for all Boolean solutions of the GP relations holds for all vectors -/
lemma by_signs (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (hP : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
      (!gpAll x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 || P x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) = true)
    {a b c d e f : V4} (h : Gen6 a b c d e f) : app6 P a b c d e f = true := by
  have h1 := gpAll_of_gen h
  have h2 := hP (nb a b c d) (nb a b c e) (nb a b c f) (nb a b d e) (nb a b d f) (nb a b e f) (nb a c d e)
    (nb a c d f) (nb a c e f) (nb a d e f) (nb b c d e) (nb b c d f) (nb b c e f) (nb b d e f) (nb c d e f)
  unfold app6 at *
  rw [h1] at h2
  simpa using h2

/-- the boundary of a tetrahedron: crossings add up to a difference -/
lemma cocycle {a b c d p q : V4} (h : Gen6 a b c d p q) :
    g b c d p q - g a c d p q + g a b d p q - g a b c p q = sg a b c d p - sg a b c d q := by
  have := by_signs (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => decide (
     gB x10 x11 x14 x13 x12 - gB x6 x7 x14 x9 x8 + gB x3 x4 x13 x9 x5 - gB x1 x2 x12 x8 x5
      = sB x0 x1 x3 x6 x10 - sB x0 x2 x4 x7 x11)) (by decide +kernel) h
  simpa [app6, g, sg] using this

end TwoPolygons
