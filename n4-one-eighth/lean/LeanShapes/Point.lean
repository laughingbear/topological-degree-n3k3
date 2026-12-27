import LeanShapes.Chain

/-!
# Second task, part 3: one direction `u` and its opposite `-u` (step 1 of the plan)
-/
open Finset TwoPolygons

namespace Shapes

/-- the first of the four coefficients of `u` has the sign opposite to the other three -/
def Lone (a b c d u : V4) : Prop := ∃ c0 c1 c2 c3 : ℝ, u = c0 • a + c1 • b + c2 • c + c3 • d ∧
  ((c0 < 0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3) ∨ (0 < c0 ∧ c1 < 0 ∧ c2 < 0 ∧ c3 < 0))

lemma lone_iff {a b c d u : V4} {c0 c1 c2 c3 : ℝ} (h0 : D a b c d ≠ 0) (h : u = c0 • a + c1 • b + c2 • c + c3 • d) :
    Lone a b c d u ↔ ((c0 < 0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3) ∨ (0 < c0 ∧ c1 < 0 ∧ c2 < 0 ∧ c3 < 0)) := by
  constructor
  · rintro ⟨c0', c1', c2', c3', h', hh⟩
    have e0 := mul_right_cancel₀ h0 ((coef0 h).symm.trans (coef0 h'))
    have e1 := mul_right_cancel₀ h0 ((coef1 h).symm.trans (coef1 h'))
    have e2 := mul_right_cancel₀ h0 ((coef2 h).symm.trans (coef2 h'))
    have e3 := mul_right_cancel₀ h0 ((coef3 h).symm.trans (coef3 h'))
    rw [e0, e1, e2, e3]; exact hh
  · intro hh; exact ⟨c0, c1, c2, c3, h, hh⟩

section
variable {a b c d u : V4} (h0 : D a b c d ≠ 0) (h1 : D u b c d ≠ 0) (h2 : D a u c d ≠ 0) (h3 : D a b u d ≠ 0)
  (h4 : D a b c u ≠ 0)
include h0 h1 h2 h3 h4

lemma coefs_ne : ∃ c0 c1 c2 c3 : ℝ, u = c0 • a + c1 • b + c2 • c + c3 • d ∧ c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0 := by
  obtain ⟨c0, c1, c2, c3, h⟩ := exists_coef h0 u
  have L : ∀ {x y w : ℝ}, x ≠ 0 → x = y * w → y ≠ 0 := fun hx e hy => hx (by rw [e, hy, zero_mul])
  exact ⟨c0, c1, c2, c3, h, L h1 (coef0 h), L h2 (coef1 h), L h3 (coef2 h), L h4 (coef3 h)⟩

open Classical in
/-- cones modulo the first corner, for `u` and `-u`, against the full cones -/
lemma phi_pair : phi a b c d u + phi a b c d (-u) = cov a b c d u + cov a b c d (-u)
    + (SignType.sign (D a b c d) : ℤ) * if Lone a b c d u then 1 else 0 := by
  obtain ⟨c0, c1, c2, c3, h, n0, n1, n2, n3⟩ := coefs_ne h0 h1 h2 h3 h4
  have h' : -u = (-c0) • a + (-c1) • b + (-c2) • c + (-c3) • d := by rw [h]; module
  have e : ∀ w : V4, cov a b c d w = (SignType.sign (D a b c d) : ℤ) * if Covers a b c d w then 1 else 0 := by
    intro w; unfold cov; split_ifs <;> simp
  rw [e, e]
  unfold phi
  rw [if_congr (cov3_iff h0 h) rfl rfl, if_congr (cov3_iff h0 h') rfl rfl, if_congr (covers_iff' h0 h) rfl rfl,
    if_congr (covers_iff' h0 h') rfl rfl, if_congr (lone_iff h0 h) rfl rfl]
  simp only [neg_pos]
  generalize (SignType.sign (D a b c d) : ℤ) = s
  rcases lt_or_gt_of_ne n0 with x0 | x0 <;> rcases lt_or_gt_of_ne n1 with x1 | x1 <;>
    rcases lt_or_gt_of_ne n2 with x2 | x2 <;> rcases lt_or_gt_of_ne n3 with x3 | x3 <;>
    simp only [x0, x1, x2, x3, not_lt.mpr x0.le, not_lt.mpr x1.le, not_lt.mpr x2.le, not_lt.mpr x3.le,
      true_and, and_true, false_and, and_false, or_false, false_or, ite_true, ite_false] <;> ring

open Classical in
lemma lone_sum : (if Lone a b c d u then 1 else 0) + (if Lone b a c d u then 1 else 0)
    + (if Lone c b a d u then 1 else 0) + (if Lone d b c a u then 1 else 0) ≤ (1 : ℤ) := by
  obtain ⟨c0, c1, c2, c3, h, n0, n1, n2, n3⟩ := coefs_ne h0 h1 h2 h3 h4
  have k1 : D b a c d ≠ 0 := by rw [D_swap12]; exact neg_ne_zero.mpr h0
  have k2 : D c b a d ≠ 0 := by
    rw [show D c b a d = - D a b c d by simp only [D_eq]; ring]; exact neg_ne_zero.mpr h0
  have k3 : D d b c a ≠ 0 := by
    rw [show D d b c a = - D a b c d by simp only [D_eq]; ring]; exact neg_ne_zero.mpr h0
  rw [if_congr (lone_iff h0 h) rfl rfl,
    if_congr (lone_iff k1 (h.trans (by module) : u = c1 • b + c0 • a + c2 • c + c3 • d)) rfl rfl,
    if_congr (lone_iff k2 (h.trans (by module) : u = c2 • c + c1 • b + c0 • a + c3 • d)) rfl rfl,
    if_congr (lone_iff k3 (h.trans (by module) : u = c3 • d + c1 • b + c2 • c + c0 • a)) rfl rfl]
  refine le_trans (le_of_eq ?_) (lone_sign n0 n1 n2 n3)
  rcases lt_or_gt_of_ne n0 with x0 | x0 <;> rcases lt_or_gt_of_ne n1 with x1 | x1 <;>
    rcases lt_or_gt_of_ne n2 with x2 | x2 <;> rcases lt_or_gt_of_ne n3 with x3 | x3 <;>
    simp only [x0, x1, x2, x3, not_lt.mpr x0.le, not_lt.mpr x1.le, not_lt.mpr x2.le, not_lt.mpr x3.le,
      true_and, and_true, false_and, and_false, or_false, false_or, ite_true, ite_false]

end

namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α} (o : Orient K)

/-- sign of a tetrahedron under the map `C`: orientation times sign of the determinant -/
noncomputable def ss (C : α → V4) (f : Fin 4 → α) : ℤ :=
  sg o f * (SignType.sign (D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3))) : ℤ)

/-- sum of the cone counts modulo the first corner over all flags -/
noncomputable def AA (C : α → V4) (u : V4) : ℤ :=
  ∑ f ∈ K.flags, sg o f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u

open Classical in
/-- number of negative flags (24 for every negative tetrahedron) -/
noncomputable def negF (C : α → V4) : ℕ := (K.flags.filter fun f => ss o C f = -1).card

variable {C : α → V4} {u : V4}

lemma ss_cases {f : Fin 4 → α} (hf : K.IsFlag f) (h : D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0) :
    ss o C f = 1 ∨ ss o C f = -1 := by
  unfold ss
  rcases sg_sq o hf with e | e <;> rcases sgn_cases h with ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e, e'] <;> simp

lemma sum_ss (h : ∀ f, K.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0) :
    ∑ f ∈ K.flags, ss o C f = K.flags.card - 2 * negF o C := by
  classical
  have e : ∀ f ∈ K.flags, ss o C f = 1 - 2 * (if ss o C f = -1 then 1 else 0) := by
    intro f hf
    rcases ss_cases o (mem_flags.mp hf) (h f (mem_flags.mp hf)) with e | e <;> rw [e] <;> norm_num
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, negF, card_filter]
  push_cast; ring

/-- **Step 1**: `4 · 24 (d(u) + d(-u)) ≤ 4 (A(u) + A(-u)) + (negative flags)`. -/
lemma point_bound (h : ∀ f, K.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0)
    (hu : ∀ f, K.IsFlag f → D u (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0) :
    96 * (degree o C u + degree o C (-u)) ≤ 4 * (AA o C u + AA o C (-u)) + negF o C := by
  classical
  let lo : (Fin 4 → α) → ℤ := fun f => if Lone (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u then 1 else 0
  have reg : ∀ f, K.IsFlag f → D (C (f 0)) u (C (f 2)) (C (f 3)) ≠ 0 ∧ D (C (f 0)) (C (f 1)) u (C (f 3)) ≠ 0 ∧
      D (C (f 0)) (C (f 1)) (C (f 2)) u ≠ 0 := by
    intro f hf
    have p1 := hu _ (hf.perm (Equiv.swap 0 1))
    have p2 := hu _ (hf.perm (Equiv.swap 0 2))
    have p3 := hu _ (hf.perm (Equiv.swap 0 3))
    change D u (C (f 0)) (C (f 2)) (C (f 3)) ≠ 0 at p1
    change D u (C (f 1)) (C (f 0)) (C (f 3)) ≠ 0 at p2
    change D u (C (f 1)) (C (f 2)) (C (f 0)) ≠ 0 at p3
    refine ⟨?_, ?_, ?_⟩
    · rw [D_swap12]; exact neg_ne_zero.mpr p1
    · rw [show D (C (f 0)) (C (f 1)) u (C (f 3)) = - D u (C (f 1)) (C (f 0)) (C (f 3)) by simp only [D_eq]; ring]
      exact neg_ne_zero.mpr p2
    · rw [show D (C (f 0)) (C (f 1)) (C (f 2)) u = - D u (C (f 1)) (C (f 2)) (C (f 0)) by simp only [D_eq]; ring]
      exact neg_ne_zero.mpr p3
  have e1 : AA o C u + AA o C (-u) = 24 * degree o C u + 24 * degree o C (-u) + ∑ f ∈ K.flags, ss o C f * lo f := by
    rw [degree_flags, degree_flags, AA, AA, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    have hf := mem_flags.mp hf
    obtain ⟨r1, r2, r3⟩ := reg f hf
    have := phi_pair (h f hf) (hu f hf) r1 r2 r3
    rw [← mul_add, this]; unfold Q ss sg; ring
  -- the correction term
  have ssp : ∀ (f : Fin 4 → α) (i : Fin 4), i ≠ 0 → ss o C (f ∘ Equiv.swap 0 i) = ss o C f := by
    intro f i hi
    unfold ss
    fin_cases i
    · exact absurd rfl hi
    · change sg o (f ∘ Equiv.swap 0 1) * (SignType.sign (D (C (f 1)) (C (f 0)) (C (f 2)) (C (f 3))) : ℤ) = _
      rw [sg_01, D_swap12, sgn_neg]; ring
    · change sg o (f ∘ Equiv.swap 0 2) * (SignType.sign (D (C (f 2)) (C (f 1)) (C (f 0)) (C (f 3))) : ℤ) = _
      rw [sg_02, show D (C (f 2)) (C (f 1)) (C (f 0)) (C (f 3)) = - D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) by
        simp only [D_eq]; ring, sgn_neg]; ring
    · change sg o (f ∘ Equiv.swap 0 3) * (SignType.sign (D (C (f 3)) (C (f 1)) (C (f 2)) (C (f 0))) : ℤ) = _
      rw [sg_03, show D (C (f 3)) (C (f 1)) (C (f 2)) (C (f 0)) = - D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) by
        simp only [D_eq]; ring, sgn_neg]; ring
  have mv : ∀ i : Fin 4, i ≠ 0 → ∑ f ∈ K.flags, ss o C f * lo f = ∑ f ∈ K.flags, ss o C f * lo (f ∘ Equiv.swap 0 i) := by
    intro i hi
    rw [← sum_reorder flags_closed (Equiv.swap 0 i)]
    exact sum_congr rfl fun f _ => by rw [ssp f i hi]
  have e2 : - (negF o C : ℤ) ≤ 4 * ∑ f ∈ K.flags, ss o C f * lo f := by
    have : 4 * ∑ f ∈ K.flags, ss o C f * lo f = ∑ f ∈ K.flags, ss o C f *
        (lo f + lo (f ∘ Equiv.swap 0 1) + lo (f ∘ Equiv.swap 0 2) + lo (f ∘ Equiv.swap 0 3)) := by
      simp only [mul_add, sum_add_distrib]
      rw [← mv 1 (by decide), ← mv 2 (by decide), ← mv 3 (by decide)]; ring
    rw [this, negF, card_filter]
    push_cast
    rw [← sum_neg_distrib]
    refine sum_le_sum fun f hf => ?_
    have hf := mem_flags.mp hf
    obtain ⟨r1, r2, r3⟩ := reg f hf
    have l := lone_sum (h f hf) (hu f hf) r1 r2 r3
    have n : ∀ g, 0 ≤ lo g := fun g => by simp only [lo]; split_ifs <;> norm_num
    have n0 := n f
    have n1 := n (f ∘ Equiv.swap 0 1)
    have n2 := n (f ∘ Equiv.swap 0 2)
    have n3 := n (f ∘ Equiv.swap 0 3)
    change lo f + lo (f ∘ Equiv.swap 0 1) + lo (f ∘ Equiv.swap 0 2) + lo (f ∘ Equiv.swap 0 3) ≤ 1 at l
    rcases ss_cases o hf (h f hf) with e | e <;> rw [e] <;> norm_num <;> linarith
  linarith

end Surface
end Shapes
