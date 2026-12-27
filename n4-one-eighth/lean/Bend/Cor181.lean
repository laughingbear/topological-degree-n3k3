import Bend.Final66

/-!
# P1066: Corollary 18.1 (both sides bent, few ratios)
-/
open Finset
namespace Shapes.Bend

lemma norm_box {R : ℝ} {v : E5} (hv : ∀ l, |v l| ≤ R) : ‖v‖ ≤ Real.sqrt (5 * R ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ ∑ _l : Fin 5, R ^ 2 := sum_le_sum fun l _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv l) 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- the normal of the hyperplane `c2 z1 - c1 z2 = 0` of a hub `(c1, c2, w)` -/
noncomputable def nrm (x : E5) : E5 := !₂[x 1, -x 0, 0, 0, 0]

lemma inner_nrm (x v : E5) : (inner ℝ (nrm x) v : ℝ) = x 1 * v 0 - x 0 * v 1 := by
  simp [nrm, PiLp.inner_apply, Fin.sum_univ_five]; ring

/-- **Corollary 18.1 of P1066** -/
theorem corollary181 : Corollary181 := by
  classical
  intro R R0 A B X _ _ _ C hn bd ha hb hab hx hxa hxb r ρ hr hρ one
  have cl : ∀ l, Continuous fun v : E5 => v l := fun l => by fun_prop
  have K := (compact_box R).prod (compact_box R)
  have Ri := one_div_pos.mpr R0
  obtain ⟨s1, p1, q1, h1⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 1 = 1 ∧ 1 / R ≤ 1 - w.1 1 * w.2 0})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 1).comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.sub (((cl 1).comp continuous_fst).mul ((cl 0).comp continuous_snd)))))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at e0 e1
      have := hw.2.2.2
      rw [e0, show w.1 1 * (k * 1) = 1 by linarith] at this; linarith)
  set N : ℝ := Real.sqrt (5 * R ^ 2) + 1 with hN
  have N0 : 0 < N := by positivity
  refine to_few A B X C hn one fun c c0 c1 => ⟨dl c, dl_pos c0, fun r0 hr0 r1 => ?_⟩
  obtain ⟨kap, k0, n0, h⟩ := eighteen c0 (min s1 (1 / R / (N * N))) r0 (by positivity) ((min_le_left _ _).trans_lt q1) hr0 r1
  obtain ⟨n1, hn1⟩ := hr kap k0
  refine ⟨max (max n0 n1) 1, fun n hn' F hF big => ?_⟩
  have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn')
  have npr : (0 : ℝ) < n := by exact_mod_cast np
  have Fne : F.Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) big; exact_mod_cast this
  obtain ⟨m0, _⟩ := Fne
  obtain ⟨b1, b2, b3⟩ := bd n
  have za : ∀ i, (C n).a i ≠ 0 := fun i => ne_zero_of (ha n i) one_ne_zero
  have zb : ∀ i, (C n).b i ≠ 0 := fun i => ne_zero_of (hb n i) one_ne_zero
  let rep : Fin (r n) → X n := fun i => if h : ∃ k, ρ n k = i then h.choose else m0.2.2
  have hrep : ∀ k, ρ n (rep (ρ n k)) = ρ n k := fun k => by
    have h : ∃ k', ρ n k' = ρ n k := ⟨k, rfl⟩
    simp only [rep, dif_pos h]; exact h.choose_spec
  have ia : ∀ k i, 1 / R ≤ (inner ℝ (nrm ((C n).x k)) ((C n).a i) : ℝ) := fun k i => by rw [inner_nrm, ha]; have := hxa n i k; linarith
  have ib : ∀ k i, (inner ℝ (nrm ((C n).x k)) ((C n).b i) : ℝ) ≤ -(1 / R) := fun k i => by rw [inner_nrm, hb]; have := hxb n i k; linarith
  have zn : ∀ k, nrm ((C n).x k) ≠ 0 := fun k e => by have := ia k m0.1; rw [e, inner_zero_left] at this; linarith
  have nn : ∀ k, ‖nrm ((C n).x k)‖ ≤ N := fun k => (norm_box (R := R) fun l => by
    fin_cases l <;> simp only [nrm] <;> simp <;> first | exact b3 k _ | exact R0.le).trans (by linarith)
  have iu : ∀ u v : E5, (inner ℝ (unit u) (unit v) : ℝ) = ‖u‖⁻¹ * (‖v‖⁻¹ * inner ℝ u v) := fun u v => by rw [unit, unit, real_inner_smul_left, real_inner_smul_right]
  have pp : ∀ {u : E5}, u ≠ 0 → 0 < ‖u‖⁻¹ := fun h => inv_pos.mpr (norm_pos_iff.mpr h)
  refine h n (((le_max_left _ _).trans (le_max_left _ _)).trans hn') _ _ _ (C n) _ (r n) (fun i => unit (nrm ((C n).x (rep i)))) (ρ n) F (hn n)
    (hn1 n (((le_max_right _ _).trans (le_max_left _ _)).trans hn')) ⟨fun i => unit_norm (zn _), fun k => ?_, fun i j => ?_, fun i j => ?_⟩ hF big fun m _ => ⟨?_, ?_⟩
  · refine (iu _ _).trans ?_
    have : (inner ℝ (nrm ((C n).x (rep (ρ n k)))) ((LinearEquiv.refl ℝ E5) ((C n).x k)) : ℝ) = 0 := by
      have := hρ n _ _ (hrep k)
      show (inner ℝ (nrm ((C n).x (rep (ρ n k)))) ((C n).x k) : ℝ) = 0
      rw [inner_nrm]; linarith
    rw [this]; ring
  · exact lt_of_lt_of_eq (mul_pos (pp (zn _)) (mul_pos (pp (za j)) (lt_of_lt_of_le Ri (ia _ j)))) (iu _ _).symm
  · exact lt_of_eq_of_lt (iu _ _) (mul_neg_of_pos_of_neg (pp (zn _)) (mul_neg_of_pos_of_neg (pp (zb j)) (lt_of_le_of_lt (ib _ j) (by linarith))))
  · refine (min_le_right _ _).trans (le_trans ?_ (iu _ _).ge)
    have u1 : N⁻¹ ≤ ‖nrm ((C n).x (rep (ρ n m.2.2)))‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr (zn _)) (nn _)
    have u2 : N⁻¹ ≤ ‖(C n).a m.1‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr (za _)) ((norm_box (b1 _)).trans (by linarith))
    have u3 := mul_le_mul u2 (ia (rep (ρ n m.2.2)) m.1) Ri.le (pp (za _)).le
    have u4 := mul_le_mul u1 u3 (by positivity) (pp (zn _)).le
    refine le_trans (le_of_eq ?_) u4
    field_simp
  · have h2 := apart_unit (za _) (zb _) (h1 ((C n).a m.1, (C n).b m.2.1) ⟨⟨b1 _, b2 _⟩, ha n _, hb n _, hab n _ _⟩)
    exact ⟨(min_le_left _ _).trans h2.1, h2.2.trans (by have := min_le_left s1 (1 / R / (N * N)); linarith)⟩
end Shapes.Bend
#print axioms Shapes.Bend.corollary181
