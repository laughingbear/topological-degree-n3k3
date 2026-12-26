import Grid.Statement

/-!
# Determinants of five vectors of R^5: the relations the sign rules use
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.Grid

abbrev V5 := Fin 5 → ℝ

noncomputable def E5 (u v w x y : V5) : ℝ := Matrix.det !![u 0, u 1, u 2, u 3, u 4; v 0, v 1, v 2, v 3, v 4; w 0, w 1, w 2, w 3, w 4;
  x 0, x 1, x 2, x 3, x 4; y 0, y 1, y 2, y 3, y 4]

/-- 3 x 3 minor of the first three vectors -/
def m3 (u v w : V5) (i j k : Fin 5) : ℝ :=
  u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) + u k * (v i * w j - v j * w i)

lemma E5_eq (u v w x y : V5) : E5 u v w x y =
    m3 u v w 2 3 4 * (x 0 * y 1 - x 1 * y 0) - m3 u v w 1 3 4 * (x 0 * y 2 - x 2 * y 0) + m3 u v w 1 2 4 * (x 0 * y 3 - x 3 * y 0)
    - m3 u v w 1 2 3 * (x 0 * y 4 - x 4 * y 0) + m3 u v w 0 3 4 * (x 1 * y 2 - x 2 * y 1) - m3 u v w 0 2 4 * (x 1 * y 3 - x 3 * y 1)
    + m3 u v w 0 2 3 * (x 1 * y 4 - x 4 * y 1) + m3 u v w 0 1 4 * (x 2 * y 3 - x 3 * y 2) - m3 u v w 0 1 3 * (x 2 * y 4 - x 4 * y 2)
    + m3 u v w 0 1 2 * (x 3 * y 4 - x 4 * y 3) := by
  unfold E5
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, m3, Fin.lt_def]
  ring

lemma m3_sw1 (u v w : V5) (i j k : Fin 5) : m3 v u w i j k = - m3 u v w i j k := by unfold m3; ring
lemma m3_sw2 (u v w : V5) (i j k : Fin 5) : m3 u w v i j k = - m3 u v w i j k := by unfold m3; ring

lemma E5_sw1 (u v w x y : V5) : E5 v u w x y = - E5 u v w x y := by simp only [E5_eq, m3_sw1 u v]; ring
lemma E5_sw2 (u v w x y : V5) : E5 u w v x y = - E5 u v w x y := by simp only [E5_eq, m3_sw2 u v]; ring
lemma E5_sw3 (u v w x y : V5) : E5 u v x w y = - E5 u v w x y := by simp only [E5_eq, m3]; ring
lemma E5_sw4 (u v w x y : V5) : E5 u v w y x = - E5 u v w x y := by simp only [E5_eq]; ring

lemma pl (u v w : V5) (i j k l : Fin 5) (o : Fin 5) :
    m3 u v w o i j * m3 u v w o k l - m3 u v w o i k * m3 u v w o j l + m3 u v w o i l * m3 u v w o j k = 0 := by unfold m3; ring

/-- three-term relation in rank five -/
lemma GP5 (u v w a b c d : V5) :
    E5 u v w a b * E5 u v w c d - E5 u v w a c * E5 u v w b d + E5 u v w a d * E5 u v w b c = 0 := by
  have h0 := pl u v w 1 2 3 4 0
  have h1 := pl u v w 0 2 3 4 1
  have h2 := pl u v w 0 1 3 4 2
  have h3 := pl u v w 0 1 2 4 3
  have h4 := pl u v w 0 1 2 3 4
  have s1 : ∀ i j k, m3 u v w j i k = - m3 u v w i j k := fun i j k => by unfold m3; ring
  have s2 : ∀ i j k, m3 u v w i k j = - m3 u v w i j k := fun i j k => by unfold m3; ring
  simp only [s1 0 1, s2 0 1 2, s2 0 1 3, s2 0 1 4, s1 0 2, s1 1 2, s1 0 3, s1 1 3, s1 2 3, s1 0 4, s1 1 4, s1 2 4, s1 3 4,
    s2 0 2 3, s2 0 2 4, s2 0 3 4, s2 1 2 3, s2 1 2 4, s2 1 3 4, s2 2 3 4] at h0 h1 h2 h3 h4
  simp only [E5_eq]
  generalize m3 u v w 0 1 2 = p012 at *
  generalize m3 u v w 0 1 3 = p013 at *
  generalize m3 u v w 0 1 4 = p014 at *
  generalize m3 u v w 0 2 3 = p023 at *
  generalize m3 u v w 0 2 4 = p024 at *
  generalize m3 u v w 0 3 4 = p034 at *
  generalize m3 u v w 1 2 3 = p123 at *
  generalize m3 u v w 1 2 4 = p124 at *
  generalize m3 u v w 1 3 4 = p134 at *
  generalize m3 u v w 2 3 4 = p234 at *
  let Dd (i j k l : Fin 5) : ℝ :=
      (a i * b j - a j * b i) * (c k * d l - c l * d k) - (a i * b k - a k * b i) * (c j * d l - c l * d j)
      + (a i * b l - a l * b i) * (c j * d k - c k * d j) + (a j * b k - a k * b j) * (c i * d l - c l * d i)
      - (a j * b l - a l * b j) * (c i * d k - c k * d i) + (a k * b l - a l * b k) * (c i * d j - c j * d i)
  linear_combination (exp := 1) (Dd 1 2 3 4) * h0 + (Dd 0 2 3 4) * h1 + (Dd 0 1 3 4) * h2 + (Dd 0 1 2 4) * h3 + (Dd 0 1 2 3) * h4

/-- six vectors of R^5 -/
lemma cram (u v w x y z : V5) (i : Fin 5) :
    E5 v w x y z * u i - E5 u w x y z * v i + E5 u v x y z * w i - E5 u v w y z * x i + E5 u v w x z * y i - E5 u v w x y * z i = 0 := by
  fin_cases i <;> (simp only [E5_eq, m3]; simp; ring)

/-- the lifted vector -/
def lift (p : V4) (h : ℝ) : V5 := ![p 0, p 1, p 2, p 3, h]
/-- the vertical direction -/
def eV : V5 := ![0, 0, 0, 0, 1]

lemma E5_eV (a b c d : V4) (ha hb hc hd : ℝ) : E5 (lift a ha) (lift b hb) (lift c hc) (lift d hd) eV = D a b c d := by
  simp only [E5_eq, m3, D_eq, lift, eV]; simp; ring

/-- a linear function that is 0 on `u, v, w` and positive on `x, y, z`: the three determinants are not all of one sign -/
lemma side (F : V5) {u v w x y z : V5} (hu : ∑ i, F i * u i = 0) (hv : ∑ i, F i * v i = 0) (hw : ∑ i, F i * w i = 0)
    (hx : 0 < ∑ i, F i * x i) (hy : 0 < ∑ i, F i * y i) (hz : 0 < ∑ i, F i * z i) {s : ℝ}
    (h1 : 0 < s * E5 u v w x y) (h2 : 0 < s * E5 u v w y z) (h3 : 0 < s * E5 u v w z x) : False := by
  have k : (∑ i, F i * x i) * E5 u v w y z + (∑ i, F i * y i) * E5 u v w z x + (∑ i, F i * z i) * E5 u v w x y = 0 := by
    have c0 := cram u v w x y z 0
    have c1 := cram u v w x y z 1
    have c2 := cram u v w x y z 2
    have c3 := cram u v w x y z 3
    have c4 := cram u v w x y z 4
    rw [E5_sw4 u v w x z]
    simp only [Fin.sum_univ_five] at hu hv hw ⊢
    linear_combination E5 v w x y z * hu - E5 u w x y z * hv + E5 u v x y z * hw - F 0 * c0 - F 1 * c1 - F 2 * c2 - F 3 * c3 - F 4 * c4
  have := mul_pos hx h2
  have := mul_pos hy h3
  have := mul_pos hz h1
  have : s * ((∑ i, F i * x i) * E5 u v w y z + (∑ i, F i * y i) * E5 u v w z x + (∑ i, F i * z i) * E5 u v w x y) = 0 := by rw [k, mul_zero]
  linarith

end Shapes.Grid
