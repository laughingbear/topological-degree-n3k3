import Bend.Seventeen

/-!
# P1066, Lemma 23: the fan at one hub, without a hyperplane
-/
open Finset
namespace Shapes.Bend

/-- a vector of three numbers that is made smaller by a small matrix is zero -/
lemma shrink {l : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ} {θ : ℝ} (hθ : θ < 1) (hM : ∀ i, ∑ k, |M i k| ≤ θ) (h : ∀ i, |l i| ≤ ∑ k, M i k * l k) : ∀ i, l i = 0 := by
  obtain ⟨i0, _, h0⟩ := exists_max_image (univ : Finset (Fin 3)) (fun i => |l i|) ⟨0, mem_univ _⟩
  have : |l i0| ≤ θ * |l i0| := (h i0).trans (by
    calc _ ≤ ∑ k, |M i0 k| * |l i0| := sum_le_sum fun k _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h0 k (mem_univ _)) (abs_nonneg _))
      _ = (∑ k, |M i0 k|) * |l i0| := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM i0) (abs_nonneg _))
  have z : |l i0| ≤ 0 := by nlinarith [abs_nonneg (l i0)]
  exact fun i => abs_nonpos_iff.mp ((h0 i (mem_univ _)).trans z)

/-- **step (a) of Lemma 23**, in numbers: `Y j i` = the value of the form of member `j` at the corner `a` of member `i`, `n j` = its value at the normal -/
lemma no_three {Y M : Fin 3 → Fin 3 → ℝ} {ν n : Fin 3 → ℝ} {θ : ℝ} (hθ : θ < 1) (hM : ∀ i, ∑ k, |M i k| ≤ θ) (own : ∀ i, Y i i = 0) (pos : ∀ i j, i ≠ j → 0 < Y j i)
    (le : ∀ i j, Y j i ≤ ∑ k, M i k * Y j k + ν i * n j) (eq : ∀ i, ∑ k, M i k * Y i k + ν i * n i = 0) : False := by
  have Y0 : ∀ i j, 0 ≤ Y j i := fun i j => by
    by_cases h : i = j
    · rw [h, own]
    · exact (pos i j h).le
  have oth : ∀ j : Fin 3, ∃ i, i ≠ j := fun j => ⟨j + 1, by fin_cases j <;> decide⟩
  -- no value `0`
  have n0 : ∀ j, n j ≠ 0 := fun j e => by
    obtain ⟨i, hi⟩ := oth j
    have := shrink hθ hM (l := Y j) (fun i => by rw [abs_of_nonneg (Y0 i j)]; have := le i j; rw [e, mul_zero, add_zero] at this; exact this) i
    exact (pos i j hi).ne' this
  -- no two signs
  have two : ∀ p q, 0 < n p → n q < 0 → False := fun p q hp hq => by
    obtain ⟨i, hi⟩ := oth p
    have hq' : 0 < -n q := by linarith
    have a1 : ∀ i, 0 ≤ Y p i / n p := fun i => div_nonneg (Y0 i p) hp.le
    have a2 : ∀ i, 0 ≤ Y q i / -n q := fun i => div_nonneg (Y0 i q) hq'.le
    have := shrink hθ hM (l := fun i => Y p i / n p + Y q i / -n q) (fun i => by
      rw [abs_of_nonneg (add_nonneg (a1 i) (a2 i))]
      have h1 := div_le_div_of_nonneg_right (le i p) hp.le
      have h2 := div_le_div_of_nonneg_right (le i q) hq'.le
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [add_div, add_div, mul_div_assoc, mul_div_assoc, div_self hp.ne', show n q / -n q = -1 by rw [div_neg, div_self hq.ne], sum_div, sum_div]
      simp only [mul_add, sum_add_distrib, mul_div_assoc]; ring) i
    have h1 := div_pos (pos i p hi) hp
    have := a2 i; linarith
  -- one sign
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ j, n j = s * |n j| := by
    rcases lt_or_gt_of_ne (n0 0) with h | h
    · refine ⟨-1, fun j => ?_⟩
      rcases lt_or_gt_of_ne (n0 j) with h' | h'
      · rw [abs_of_neg h']; ring
      · exact (two j 0 h' h).elim
    · refine ⟨1, fun j => ?_⟩
      rcases lt_or_gt_of_ne (n0 j) with h' | h'
      · exact (two 0 j h h').elim
      · rw [abs_of_pos h']; ring
  have np : ∀ j, 0 < |n j| := fun j => abs_pos.mpr (n0 j)
  let Z : Fin 3 → Fin 3 → ℝ := fun j i => Y j i / |n j|
  have Z0 : ∀ i j, 0 ≤ Z j i := fun i j => div_nonneg (Y0 i j) (np j).le
  have zs : ∀ i j, (∑ k, M i k * Y j k + ν i * n j) / |n j| = ∑ k, M i k * Z j k + ν i * s := fun i j => by
    rw [add_div, sum_div]; nth_rw 2 [hs j]
    rw [show ν i * (s * |n j|) / |n j| = ν i * s by have := (np j).ne'; field_simp]
    simp only [Z, mul_div_assoc]
  have z1 : ∀ i j, Z j i ≤ ∑ k, M i k * Z j k + ν i * s := fun i j => (div_le_div_of_nonneg_right (le i j) (np j).le).trans (le_of_eq (zs i j))
  have z2 : ∀ i, ∑ k, M i k * Z i k + ν i * s = 0 := fun i => by rw [← zs, eq, zero_div]
  obtain ⟨w, _, hw⟩ := exists_max_image (univ : Finset (Fin 3 × Fin 3)) (fun w => Z w.1 w.2) ⟨(0, 0), mem_univ _⟩
  have mx : ∀ i j, Z j i ≤ Z w.1 w.2 := fun i j => hw (j, i) (mem_univ _)
  have key : Z w.1 w.2 ≤ θ * Z w.1 w.2 := by
    have h1 := z1 w.2 w.1; have h2 := z2 w.2
    have h3 : Z w.1 w.2 ≤ ∑ k, M w.2 k * (Z w.1 k - Z w.2 k) := by simp only [mul_sub, sum_sub_distrib]; linarith
    refine h3.trans ?_
    calc _ ≤ ∑ k, |M w.2 k| * Z w.1 w.2 := sum_le_sum fun k _ => (le_abs_self _).trans (by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
            · have := Z0 k w.1; have := mx k w.2; linarith
            · have := Z0 k w.2; have := mx k w.1; linarith)
      _ = (∑ k, |M w.2 k|) * Z w.1 w.2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM _) (Z0 _ _)
  have z : Z w.1 w.2 ≤ 0 := by nlinarith [Z0 w.2 w.1]
  have := div_pos (pos 1 0 (by decide)) (np 0)
  exact absurd ((mx 1 0).trans z) (not_le.mpr this)

/-- **step (b)**: coordinates with respect to three vectors that are chosen greedily -/
lemma coef {p1 p2 p3 : E5} {η d t : ℝ} (hη : 0 < η) (h1 : η ≤ ‖p1‖) (h2 : ∀ t : ℝ, d ≤ ‖p2 + t • p1‖) (hd : η ≤ d) (ht : ‖p3 + t • p1‖ ≤ d)
    (h3 : ∀ s t : ℝ, η ≤ ‖p3 + (s • p1 + t • p2)‖) (l2 : ‖p2‖ ≤ ‖p1‖) (l3 : ‖p3‖ ≤ ‖p1‖) (m1 m2 m3 : ℝ) :
    |m1| + |m2| + |m3| ≤ 7 * ‖m1 • p1 + m2 • p2 + m3 • p3‖ / η := by
  set v := m1 • p1 + m2 • p2 + m3 • p3 with hv
  have v0 := norm_nonneg v
  have e3 : |m3| * η ≤ ‖v‖ := by
    rcases eq_or_ne m3 0 with h | h
    · rw [h, abs_zero, zero_mul]; exact v0
    · have : v = m3 • (p3 + ((m1 / m3) • p1 + (m2 / m3) • p2)) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, hv]; abel
      rw [this, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h3 _ _) (abs_nonneg _)
  have d0 : 0 < d := lt_of_lt_of_le hη hd
  have e2 : |m2| * d ≤ ‖v‖ + |m3| * d := by
    have : |m2| * d ≤ ‖v - m3 • (p3 + t • p1)‖ := by
      rcases eq_or_ne m2 0 with h | h
      · rw [h, abs_zero, zero_mul]; exact norm_nonneg _
      · have : v - m3 • (p3 + t • p1) = m2 • (p2 + ((m1 - m3 * t) / m2) • p1) := by
          have e : m2 * ((m1 - m3 * t) / m2) = m1 - m3 * t := by field_simp
          rw [smul_add m2, smul_smul m2, e, hv]; module
        rw [this, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h2 _) (abs_nonneg _)
    refine this.trans ((norm_sub_le _ _).trans (add_le_add_right ?_ _))
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have P0 : 0 < ‖p1‖ := lt_of_lt_of_le hη h1
  have e1 : |m1| * ‖p1‖ ≤ ‖v‖ + |m2| * ‖p1‖ + |m3| * ‖p1‖ := by
    have : m1 • p1 = v - m2 • p2 - m3 • p3 := by rw [hv]; abel
    have h : |m1| * ‖p1‖ = ‖m1 • p1‖ := by rw [norm_smul, Real.norm_eq_abs]
    rw [h, this]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add_right ?_ _)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left l2 (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left l3 (abs_nonneg _)
  set q := ‖v‖ / η with hq
  have q0 : 0 ≤ q := div_nonneg v0 hη.le
  have vq : ‖v‖ = q * η := by rw [hq]; field_simp
  have g3 : |m3| ≤ q := by rw [hq, le_div_iff₀ hη]; exact e3
  have g2 : |m2| ≤ 2 * q := by
    refine le_of_mul_le_mul_right (e2.trans ?_) d0
    have := mul_le_mul_of_nonneg_left hd q0; have := mul_le_mul_of_nonneg_right g3 d0.le
    rw [vq]; linarith
  have g1 : |m1| ≤ 4 * q := by
    refine le_of_mul_le_mul_right (e1.trans ?_) P0
    have := mul_le_mul_of_nonneg_left h1 q0; have := mul_le_mul_of_nonneg_right g3 P0.le; have := mul_le_mul_of_nonneg_right g2 P0.le
    rw [vq]; linarith
  rw [mul_div_assoc]; linarith

lemma far_attained (v : E5) (P : Submodule ℝ E5) : ∃ q ∈ P, ‖v - q‖ = far v P := ⟨_, Submodule.starProjection_apply_mem _ _, (far_eq v P).symm⟩

variable {A B X : Type}

/-- **Lemma 23 of P1066** -/
theorem Vec.Family.fan23 {C : Vec A B X} {F : Finset (A × B × X)} (hF : C.Family F) {η α0 : ℝ} (hη : 0 < η) (hα : 0 < α0) (y : X) (hx : ‖C.x y‖ = 1)
    (H : ∀ m ∈ F, m.2.2 = y ∧ ∃ α β : ℝ, α0 ≤ α ∧ 0 ≤ β ∧ ‖C.x y - (α • C.a m.1 + β • C.b m.2.1)‖ ≤ α0 * η / 15) :
    ∃ P : Submodule ℝ E5, Module.finrank ℝ P = 3 ∧ C.x y ∈ P ∧ ∀ m ∈ F, far (C.a m.1) P ≤ η := by
  classical
  set x := C.x y with hxd
  have xx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  let p : A × B × X → E5 := fun m => C.a m.1 - (inner ℝ x (C.a m.1) : ℝ) • x
  have px : ∀ m, inner ℝ x (p m) = (0 : ℝ) := fun m => by simp only [p, inner_sub_right, inner_smul_right, xx]; ring
  -- a subspace of dimension at most 3
  have fin : ∀ u v : E5, (∀ m ∈ F, far (p m) (Submodule.span ℝ {u, v}) ≤ η) → ∃ P : Submodule ℝ E5, Module.finrank ℝ P = 3 ∧ x ∈ P ∧ ∀ m ∈ F, far (C.a m.1) P ≤ η := fun u v h => by
    obtain ⟨Q, hQ, dQ⟩ := exists_three (Submodule.span ℝ (({x, u, v} : Finset E5) : Set E5)) ((finrank_span_finset_le_card _).trans card_le_three)
    have xQ : x ∈ Q := hQ (Submodule.subset_span (by simp))
    refine ⟨Q, dQ, xQ, fun m hm => ?_⟩
    have e : C.a m.1 = p m + (inner ℝ x (C.a m.1) : ℝ) • x := by simp only [p]; abel
    have h1 := far_add (p m) ((inner ℝ x (C.a m.1) : ℝ) • x) Q
    rw [far_mem (Q.smul_mem _ xQ), add_zero, ← e] at h1
    refine h1.trans ((far_mono (le_trans (Submodule.span_mono ?_) hQ)).trans (h m hm))
    intro w hw; simp at hw ⊢; tauto
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact fin 0 0 (by simp)
  obtain ⟨m1, hm1, x1⟩ := exists_max_image F (fun m => ‖p m‖) ne
  obtain ⟨m2, hm2, x2⟩ := exists_max_image F (fun m => far (p m) (Submodule.span ℝ {p m1})) ne
  by_contra hc
  obtain ⟨m3, hm3, x3⟩ : ∃ m ∈ F, η < far (p m) (Submodule.span ℝ {p m1, p m2}) := by
    by_contra h; push Not at h; exact hc (fin _ _ h)
  have L12 : Submodule.span ℝ {p m1} ≤ Submodule.span ℝ {p m1, p m2} := Submodule.span_mono (by simp)
  have f31 : η ≤ far (p m3) (Submodule.span ℝ {p m1}) := x3.le.trans (far_mono L12)
  have d1 : m1 ≠ m3 := fun e => by rw [← e, far_mem (Submodule.subset_span (by simp))] at x3; linarith
  have d2 : m2 ≠ m3 := fun e => by rw [← e, far_mem (Submodule.subset_span (by simp))] at x3; linarith
  have d3 : m1 ≠ m2 := fun e => by
    have := f31.trans (x2 m3 hm3); rw [← e, far_mem (Submodule.subset_span (by simp))] at this; linarith
  obtain ⟨q, hq, eq⟩ := far_attained (p m3) (Submodule.span ℝ {p m1})
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq
  have co := coef (p1 := p m1) (p2 := p m2) (p3 := p m3) (d := far (p m2) (Submodule.span ℝ {p m1})) (t := -t) hη ((x3.le.trans (far_le_norm _ _)).trans (x1 m3 hm3))
    (fun t => by
      have := far_le (v := p m2) (Submodule.smul_mem _ (-t) (Submodule.mem_span_singleton_self (p m1)))
      rwa [neg_smul, sub_neg_eq_add] at this) (f31.trans (x2 m3 hm3)) (by rw [neg_smul, ← sub_eq_add_neg, eq]; exact x2 m3 hm3)
    (fun s t => by
      have := far_le (v := p m3) (P := Submodule.span ℝ {p m1, p m2}) (q := (-s) • p m1 + (-t) • p m2)
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      rw [show p m3 - ((-s) • p m1 + (-t) • p m2) = p m3 + (s • p m1 + t • p m2) by module] at this
      exact x3.le.trans this) (x1 m2 hm2) (x1 m3 hm3)
  let μ : Fin 3 → A × B × X := ![m1, m2, m3]
  have μF : ∀ i, μ i ∈ F := fun i => by fin_cases i <;> assumption
  have μi : ∀ i j, i ≠ j → μ i ≠ μ j := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | assumption | exact Ne.symm (by assumption)
  have co' : ∀ m : Fin 3 → ℝ, ∑ k, |m k| ≤ 7 * ‖∑ k, m k • p (μ k)‖ / η := fun m => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; exact co _ _ _
  -- the normal
  let w : Fin 4 → E5 := ![x, p m1, p m2, p m3]
  have ws : ∀ g : Fin 4 → ℝ, ∑ i, g i • w i = g 0 • x + ∑ k : Fin 3, g k.succ • p (μ k) := fun g => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_three, Fin.sum_univ_three]; rfl
  have orth : ∀ m : Fin 3 → ℝ, inner ℝ x (∑ k, m k • p (μ k)) = (0 : ℝ) := fun m => by
    rw [inner_sum]; exact sum_eq_zero fun k _ => by rw [inner_smul_right, px, mul_zero]
  have li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [ws] at hg
    have g0 : g 0 = 0 := by
      have := congrArg (fun v => (inner ℝ x v : ℝ)) hg
      simp only [inner_add_right, inner_smul_right, xx, orth, inner_zero_right] at this; linarith
    rw [g0, zero_smul, zero_add] at hg
    have h := co' fun k => g k.succ
    rw [hg, norm_zero, mul_zero, zero_div] at h
    intro i
    refine Fin.cases g0 (fun k => ?_) i
    exact abs_nonpos_iff.mp ((single_le_sum (f := fun k : Fin 3 => |g k.succ|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans h)
  let S : Submodule ℝ E5 := Submodule.span ℝ (Set.range w)
  have dS : Module.finrank ℝ S = 4 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have dS' : Module.finrank ℝ Sᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal S
    rw [dS] at this; simp at this; omega
  obtain ⟨N, _, hN⟩ := finrank_eq_one_iff'.mp dS'
  -- coordinates of a vector
  have dec : ∀ e : E5, ∃ (c ν : ℝ) (m : Fin 3 → ℝ), e = c • x + ∑ k, m k • p (μ k) + ν • (N : E5) ∧ ∑ k, |m k| ≤ 7 * ‖e‖ / η := fun e => by
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.starProjection_apply_mem S e)
    obtain ⟨ν, hν⟩ := hN ⟨e - S.starProjection e, Submodule.sub_starProjection_mem_orthogonal e⟩
    have hν' : ν • (N : E5) = e - S.starProjection e := congrArg Subtype.val hν
    rw [ws] at hg
    refine ⟨g 0, ν, fun k => g k.succ, by rw [hg, hν']; abel, (co' _).trans ?_⟩
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hη.le
    refine le_trans ?_ (Submodule.norm_starProjection_apply_le S e)
    rw [← hg]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [norm_add_sq_real, inner_smul_left, orth]; simp
  choose! y' h1 h2 h3 h4 h5 h6 using hF.1
  -- the small vectors
  have sm : ∀ i, ∃ e : E5, ‖e‖ ≤ η / 15 ∧ (∀ j, y' (μ j) (C.a (μ i).1) ≤ y' (μ j) e) ∧ y' (μ i) e = 0 := fun i => by
    obtain ⟨_, α, β, ha, hb, he⟩ := H _ (μF i)
    have a0 : 0 < α := lt_of_lt_of_le hα ha
    have val : ∀ j, y' (μ j) x = 0 := fun j => by have := h3 _ (μF j); rwa [(H _ (μF j)).1] at this
    have bn : ∀ j, 0 ≤ y' (μ j) (C.b (μ i).2.1) := fun j => by
      by_cases e : (μ i).2.1 = (μ j).2.1
      · rw [e, h2 _ (μF j)]
      · exact (h5 _ (μF j) _ e).le
    have ev : ∀ j, y' (μ j) ((-α⁻¹) • (x - (α • C.a (μ i).1 + β • C.b (μ i).2.1))) = y' (μ j) (C.a (μ i).1) + α⁻¹ * β * y' (μ j) (C.b (μ i).2.1) := fun j => by
      simp only [map_smul, map_sub, map_add, smul_eq_mul, val]; field_simp; try ring
    refine ⟨(-α⁻¹) • (x - (α • C.a (μ i).1 + β • C.b (μ i).2.1)), ?_, fun j => ?_, ?_⟩
    · rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos a0, inv_mul_le_iff₀ a0]
      refine he.trans ?_
      have := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ η / 15); linarith
    · rw [ev]; have := mul_nonneg (mul_nonneg (inv_pos.mpr a0).le hb) (bn j); linarith
    · rw [ev, h1 _ (μF i), h2 _ (μF i)]; ring
  choose e e1 e2 e3 using sm
  choose c ν m g1 g2 using fun i => dec (e i)
  have val : ∀ j, y' (μ j) x = 0 := fun j => by have := h3 _ (μF j); rwa [(H _ (μF j)).1] at this
  have vp : ∀ j k, y' (μ j) (p (μ k)) = y' (μ j) (C.a (μ k).1) := fun j k => by simp only [p, map_sub, map_smul, val, smul_zero, sub_zero]
  have ve : ∀ i j, y' (μ j) (e i) = ∑ k, m i k * y' (μ j) (C.a (μ k).1) + ν i * y' (μ j) N := fun i j => by
    conv_lhs => rw [g1 i]
    simp only [map_add, map_smul, map_sum, val, vp, smul_eq_mul, mul_zero, zero_add]
  refine no_three (Y := fun j i => y' (μ j) (C.a (μ i).1)) (M := m) (ν := ν) (n := fun j => y' (μ j) N) (θ := 7 / 15) (by norm_num) (fun i => ?_) (fun i => h1 _ (μF i)) (fun i j hij => ?_)
    (fun i j => by have := e2 i j; rwa [ve] at this) (fun i => by have := e3 i; rwa [ve] at this)
  · refine (g2 i).trans ?_
    rw [div_le_iff₀ hη]; have := e1 i; linarith
  · refine h4 _ (μF j) _ fun e => ?_
    exact (hF.2 _ (μF i) _ (μF j) (μi i j hij)).2.1 ⟨e, (H _ (μF i)).1.trans (H _ (μF j)).1.symm⟩
end Shapes.Bend
#print axioms Shapes.Bend.Vec.Family.fan23
