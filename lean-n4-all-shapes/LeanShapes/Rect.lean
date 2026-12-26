import TwoPolygons.Final

/-!
# One rectangle (P648, section 4)
Two broken lines `p 0, …, p m` and `q 0, …, q m` in 4-space.  Each is closed by one extra corner `w`, `w'` in general
position, and the machine-checked two-polygon bound `linking_bound` is applied to polygons with `m + 2` edges.
Result: `4 |Σ cov(p i, p (i+1), q j, q (j+1); z)| ≤ m² + 20 m + 20`.
-/
open Finset Topology TwoPolygons

namespace Shapes

lemma Reg.swap12 {a b c d z : V4} (h : Reg a b c d z) : Reg b a c d z := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  constructor
  · rw [D_swap12]; exact neg_ne_zero.mpr h0
  · rw [D_swap12]; exact neg_ne_zero.mpr h2
  · rw [D_swap12]; exact neg_ne_zero.mpr h1
  · rw [D_swap12]; exact neg_ne_zero.mpr h3
  · rw [D_swap12]; exact neg_ne_zero.mpr h4

lemma Reg.swap34 {a b c d z : V4} (h : Reg a b c d z) : Reg a b d c z := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  constructor
  · rw [D_swap34]; exact neg_ne_zero.mpr h0
  · rw [D_swap34]; exact neg_ne_zero.mpr h1
  · rw [D_swap34]; exact neg_ne_zero.mpr h2
  · rw [D_swap34]; exact neg_ne_zero.mpr h4
  · rw [D_swap34]; exact neg_ne_zero.mpr h3

lemma abs_cov_le (a b c d z : V4) : |cov a b c d z| ≤ 1 := by
  unfold cov
  split_ifs
  · rcases SignType.sign (D a b c d) with _ | _ | _ <;> simp
  · simp

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

lemma OD_reg {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d) (z : V4)
    (h : ∃ x, Reg (a x) (b x) (c x) (d x) z) : OD {x | Reg (a x) (b x) (c x) (d x) z} := by
  have hz : An (fun _ : E => z) := ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := h
  have := (OD_D ha hb hc hd ⟨x, h0⟩).inter ((OD_D hz hb hc hd ⟨x, h1⟩).inter ((OD_D ha hz hc hd ⟨x, h2⟩).inter
    ((OD_D ha hb hz hd ⟨x, h3⟩).inter (OD_D ha hb hc hz ⟨x, h4⟩))))
  convert this using 1
  ext y
  exact ⟨fun h => ⟨h.h0, h.h1, h.h2, h.h3, h.h4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
end

/-- the closed polygon `p 0, …, p m, w` -/
def closeUp (m : ℕ) (p : ℕ → V4) (w : V4) : ZMod (m + 2) → V4 := fun i => if i.val ≤ m then p i.val else w

lemma val_succ {m : ℕ} {i : ZMod (m + 2)} (h : i.val < m + 1) : (i + 1).val = i.val + 1 := by
  have : ((i.val + 1 : ℕ) : ZMod (m + 2)) = i + 1 := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [← this]; exact ZMod.val_cast_of_lt (by omega)

lemma closeUp_edge {m : ℕ} (hm : 1 ≤ m) (p : ℕ → V4) (i : ZMod (m + 2)) :
    ∃ i' < m, ∃ w0, (closeUp m p w0 i = p i' ∧ closeUp m p w0 (i + 1) = p (i' + 1)) ∨
      (closeUp m p w0 i = p (i' + 1) ∧ closeUp m p w0 (i + 1) = p i') := by
  have hi : i.val < m + 2 := ZMod.val_lt i
  rcases Nat.lt_or_ge i.val (m + 1) with h | h
  · have h1 : (i + 1).val = i.val + 1 := val_succ h
    rcases Nat.lt_or_ge i.val m with h2 | h2
    · refine ⟨i.val, h2, 0, Or.inl ⟨?_, ?_⟩⟩
      · simp [closeUp, h2.le]
      · simp only [closeUp, h1]; rw [ite_eq_left (by omega)]
    · have h3 : i.val = m := by omega
      refine ⟨m - 1, by omega, p (m - 1), Or.inr ⟨?_, ?_⟩⟩
      · simp only [closeUp, h3]; rw [ite_eq_left le_rfl]; congr 1; omega
      · simp only [closeUp, h1, h3]; rw [ite_eq_right (by omega)]
  · have h3 : i.val = m + 1 := by omega
    have h1 : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod (m + 2)) = 0 := by rw [h3]; exact ZMod.natCast_self (m + 2)
      rw [← this]; push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨0, by omega, p 1, Or.inr ⟨?_, ?_⟩⟩
    · simp only [closeUp, h3]; rw [ite_eq_right (by omega)]
    · rw [h1]; simp [closeUp]

lemma an_closeUp1 {m : ℕ} (p : ℕ → V4) (i : ZMod (m + 2)) : An (fun θ : V4 × V4 => closeUp m p θ.1 i) := by
  unfold closeUp
  by_cases h : i.val ≤ m
  · simp only [h, ite_true]; exact ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩
  · simp only [h, ite_false]; exact An.lin (by fun_prop) fun _ _ _ => rfl

lemma an_closeUp2 {m : ℕ} (p : ℕ → V4) (i : ZMod (m + 2)) : An (fun θ : V4 × V4 => closeUp m p θ.2 i) := by
  unfold closeUp
  by_cases h : i.val ≤ m
  · simp only [h, ite_true]; exact ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩
  · simp only [h, ite_false]; exact An.lin (by fun_prop) fun _ _ _ => rfl

/-- **One rectangle.** -/
theorem rect_bound {m : ℕ} (hm : 1 ≤ m) (p q : ℕ → V4) (z : V4)
    (h : ∀ i < m, ∀ j < m, Reg (p i) (p (i + 1)) (q j) (q (j + 1)) z) :
    4 * |∑ i ∈ range m, ∑ j ∈ range m, cov (p i) (p (i + 1)) (q j) (q (j + 1)) z| ≤ (m : ℤ) ^ 2 + 20 * m + 20 := by
  classical
  -- a good position for the two extra corners
  have hOD : OD {θ : V4 × V4 | ∀ i j : ZMod (m + 2), Reg (closeUp m p θ.1 i) (closeUp m p θ.1 (i + 1))
      (closeUp m q θ.2 j) (closeUp m q θ.2 (j + 1)) z} := by
    refine OD.all fun i => OD.all fun j => OD_reg (an_closeUp1 p i) (an_closeUp1 p (i + 1)) (an_closeUp2 q j)
      (an_closeUp2 q (j + 1)) z ?_
    obtain ⟨i', hi', w, hw⟩ := closeUp_edge hm p i
    obtain ⟨j', hj', w', hw'⟩ := closeUp_edge hm q j
    refine ⟨(w, w'), ?_⟩
    have h0 := h i' hi' j' hj'
    rcases hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hw' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> simp only [e1, e2, e3, e4]
    · exact h0
    · exact Reg.swap34 h0
    · exact Reg.swap12 h0
    · exact Reg.swap12 (Reg.swap34 h0)
  obtain ⟨⟨w, w'⟩, hR⟩ := hOD.2.nonempty
  simp only [Set.mem_ofPred_eq] at hR
  have B := linking_bound (L := m + 2) (L' := m + 2) (by omega) (by omega) (closeUp m p w) (closeUp m q w') z hR
  -- split the double sum into the rectangle and the rest
  set F : ZMod (m + 2) × ZMod (m + 2) → ℤ := fun x =>
    cov (closeUp m p w x.1) (closeUp m p w (x.1 + 1)) (closeUp m q w' x.2) (closeUp m q w' (x.2 + 1)) z with hF
  have B' : 4 * |∑ x, F x| ≤ ((m + 2 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ) := by
    rw [Fintype.sum_prod_type]; exact B
  let R : Finset (ZMod (m + 2) × ZMod (m + 2)) := univ.filter fun x => x.1.val < m ∧ x.2.val < m
  have hcast : ∀ i < m, ((i : ZMod (m + 2))).val = i := fun i hi => ZMod.val_cast_of_lt (by omega)
  have hval : ∀ i < m, ∀ (r : ℕ → V4) (v : V4), closeUp m r v (i : ZMod (m + 2)) = r i ∧
      closeUp m r v ((i : ZMod (m + 2)) + 1) = r (i + 1) := by
    intro i hi r v
    have h1 := hcast i hi
    have h2 : ((i : ZMod (m + 2)) + 1).val = i + 1 := by rw [val_succ (by omega), h1]
    constructor
    · simp only [closeUp, h1]; rw [ite_eq_left hi.le]
    · simp only [closeUp, h2]; rw [ite_eq_left (by omega)]
  have inj : Set.InjOn (fun x : ℕ × ℕ => ((x.1 : ZMod (m + 2)), (x.2 : ZMod (m + 2)))) (range m ×ˢ range m : Finset _) := by
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 e
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at h1 h2
    simp only [Prod.mk.injEq] at e
    have e1 := congrArg ZMod.val e.1
    have e2 := congrArg ZMod.val e.2
    rw [hcast a h1.1, hcast c h2.1] at e1
    rw [hcast b h1.2, hcast d h2.2] at e2
    rw [e1, e2]
  have hRim : R = (range m ×ˢ range m).image fun x : ℕ × ℕ => ((x.1 : ZMod (m + 2)), (x.2 : ZMod (m + 2))) := by
    ext ⟨a, b⟩
    simp only [R, mem_filter, mem_univ, true_and, mem_image, mem_product, mem_range, Prod.exists, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a.val, b.val, h, ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b⟩
    · rintro ⟨c, d, ⟨h1, h2⟩, rfl, rfl⟩; rw [hcast c h1, hcast d h2]; exact ⟨h1, h2⟩
  have hS : ∑ x ∈ R, F x = ∑ i ∈ range m, ∑ j ∈ range m, cov (p i) (p (i + 1)) (q j) (q (j + 1)) z := by
    rw [hRim, sum_image inj, sum_product]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have a1 := hval i (mem_range.mp hi) p w
    have a2 := hval j (mem_range.mp hj) q w'
    simp only [hF, a1.1, a1.2, a2.1, a2.2]
  have hRc : R.card = m * m := by rw [hRim, card_image_of_injOn inj, card_product, card_range]
  have hrest : |∑ x ∈ univ.filter (fun x => ¬ (x.1.val < m ∧ x.2.val < m)), F x| ≤ 4 * (m : ℤ) + 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => abs_cov_le _ _ _ _ _).trans ?_)
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (m + 2) × ZMod (m + 2))))
      (fun x => x.1.val < m ∧ x.2.val < m)
    change R.card + _ = _ at h1
    rw [hRc, card_univ, Fintype.card_prod, ZMod.card] at h1
    rw [sum_const, nsmul_eq_mul, mul_one]
    have h2 : (univ.filter (fun x : ZMod (m + 2) × ZMod (m + 2) => ¬ (x.1.val < m ∧ x.2.val < m))).card = 4 * m + 4 := by
      have : (m + 2) * (m + 2) = m * m + (4 * m + 4) := by ring
      omega
    rw [h2]; push_cast; exact le_rfl
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (ZMod (m + 2) × ZMod (m + 2)))
    (fun x => x.1.val < m ∧ x.2.val < m) F
  change ∑ x ∈ R, F x + _ = _ at hsplit
  rw [hS] at hsplit
  set S := ∑ i ∈ range m, ∑ j ∈ range m, cov (p i) (p (i + 1)) (q j) (q (j + 1)) z
  set W := ∑ x ∈ univ.filter (fun x : ZMod (m + 2) × ZMod (m + 2) => ¬ (x.1.val < m ∧ x.2.val < m)), F x
  have : |S| ≤ |∑ x, F x| + |W| := by
    have : S = ∑ x, F x - W := by rw [← hsplit]; ring
    rw [this]; exact abs_sub _ _
  push_cast at B'
  nlinarith

end Shapes
