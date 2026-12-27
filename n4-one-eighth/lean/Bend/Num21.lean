import Mathlib

/-!
# P1082: numbers (near equality in the inequality of the means; no share between 0.999 and 1), and the least distance to a base form in the finite world
-/
open Finset
namespace Shapes.Loeb

/-- the size `(a b x)^(2/3)` of a box -/
noncomputable def om (t : ℝ) : ℝ := t ^ (2 / 3 : ℝ)
lemma om_nn {t : ℝ} (h : 0 ≤ t) : 0 ≤ om t := Real.rpow_nonneg h _
lemma om_mono {s t : ℝ} (h : 0 ≤ s) (h' : s ≤ t) : om s ≤ om t := Real.rpow_le_rpow h h' (by norm_num)
lemma om_mul {s t : ℝ} (h : 0 ≤ s) (h' : 0 ≤ t) : om (s * t) = om s * om t := Real.mul_rpow h h'
lemma om_pos {t : ℝ} (h : 0 < t) : 0 < om t := Real.rpow_pos_of_pos h _

lemma om_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) : 3 * om (a * b * x) ≤ 2 * Real.sqrt (a * b * (a * x)) + b * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / 3) (w₂ := 1 / 3) (p₁ := Real.sqrt (a * b * (a * x))) (p₂ := b * x) (by norm_num) (by norm_num) (Real.sqrt_nonneg _) (by positivity) (by norm_num)
  have e : om (a * b * x) = Real.sqrt (a * b * (a * x)) ^ (2 / 3 : ℝ) * (b * x) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 * (2 / 3) : ℝ) = 1 / 3 by norm_num, ← Real.mul_rpow (by positivity) (by positivity)]
    rw [show a * b * (a * x) * (b * x) = (a * b * x) ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_mul (by positivity)]
    unfold om; norm_num
  rw [e]; linarith

lemma om_le' {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) : 3 * om (a * b * x) ≤ a * b + a * x + b * x := by
  have h := om_le ha hb hx
  have p : 0 ≤ a * b := mul_nonneg ha hb
  have q : 0 ≤ a * x := mul_nonneg ha hx
  have : 2 * Real.sqrt (a * b * (a * x)) ≤ a * b + a * x := by
    rw [Real.sqrt_mul p]; nlinarith [sq_nonneg (Real.sqrt (a * b) - Real.sqrt (a * x)), Real.sq_sqrt p, Real.sq_sqrt q]
  linarith

/-- near equality: `a b` and `a x` are nearly the same -/
lemma near1 {ι : Type} {J : Finset ι} {a b x : ι → ℝ} (ha : ∀ r ∈ J, 0 ≤ a r) (hb : ∀ r ∈ J, 0 ≤ b r) (hx : ∀ r ∈ J, 0 ≤ x r) (h1 : ∑ r ∈ J, a r * b r ≤ 1)
    (h2 : ∑ r ∈ J, a r * x r ≤ 1) (h3 : ∑ r ∈ J, b r * x r ≤ 1) {κ δ : ℝ} (δ0 : 0 < δ) (hκ : κ ≤ δ ^ 2 / 16) (h : 1 - κ ≤ ∑ r ∈ J, om (a r * b r * x r)) :
    ∑ r ∈ J, |a r * b r - a r * x r| ≤ δ := by
  have s1 : 3 * ∑ r ∈ J, om (a r * b r * x r) ≤ 2 * (∑ r ∈ J, Real.sqrt (a r * b r * (a r * x r))) + ∑ r ∈ J, b r * x r := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun r hr => om_le (ha r hr) (hb r hr) (hx r hr)
  have key : ∀ r ∈ J, |a r * b r - a r * x r| ≤ (2 / δ + δ / 8) * (a r * b r + a r * x r) - (4 / δ - δ / 4) * Real.sqrt (a r * b r * (a r * x r)) := fun r hr => by
    have p := mul_nonneg (ha r hr) (hb r hr); have q := mul_nonneg (ha r hr) (hx r hr)
    rw [Real.sqrt_mul p]
    have e1 := Real.sq_sqrt p; have e2 := Real.sq_sqrt q
    have n1 := Real.sqrt_nonneg (a r * b r); have n2 := Real.sqrt_nonneg (a r * x r)
    set u := Real.sqrt (a r * b r); set v := Real.sqrt (a r * x r)
    rw [← e1, ← e2]
    have : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    rw [this, abs_mul, abs_of_nonneg (add_nonneg n1 n2)]
    have e : (2 / δ + δ / 8) * (u ^ 2 + v ^ 2) - (4 / δ - δ / 4) * (u * v) = 2 / δ * (u - v) ^ 2 + δ / 8 * (u + v) ^ 2 := by ring
    rw [e, ← sq_abs (u - v)]
    have : 2 / δ * |u - v| ^ 2 + δ / 8 * (u + v) ^ 2 - |u - v| * (u + v) = 2 / δ * (|u - v| - δ / 4 * (u + v)) ^ 2 := by field_simp; ring
    have : 0 ≤ 2 / δ * (|u - v| - δ / 4 * (u + v)) ^ 2 := by positivity
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  set S := ∑ r ∈ J, Real.sqrt (a r * b r * (a r * x r))
  have S1 : 1 - 3 / 2 * κ ≤ S := by linarith
  have S0 : S ≤ 1 := by
    have : 2 * S ≤ ∑ r ∈ J, a r * b r + ∑ r ∈ J, a r * x r := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_le_sum fun r hr => ?_
      have p := mul_nonneg (ha r hr) (hb r hr); have q := mul_nonneg (ha r hr) (hx r hr)
      rw [Real.sqrt_mul p]; nlinarith [sq_nonneg (Real.sqrt (a r * b r) - Real.sqrt (a r * x r)), Real.sq_sqrt p, Real.sq_sqrt q]
    linarith
  have g1 : (2 / δ + δ / 8) * (∑ r ∈ J, a r * b r + ∑ r ∈ J, a r * x r) ≤ (2 / δ + δ / 8) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have g2 : 4 / δ * (1 - S) ≤ 3 / 8 * δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ δ0]; nlinarith
  have g3 : δ / 4 * S ≤ δ / 4 := mul_le_of_le_one_right (by positivity) S0
  have e : (2 / δ + δ / 8) * 2 - (4 / δ - δ / 4) * S = 4 / δ * (1 - S) + δ / 4 + δ / 4 * S := by ring
  linarith

/-- **no share between 0.999 and `1 - 5κ`** -/
lemma gap {s t z κ : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) (big : 0.9985 ≤ om (s * t * z))
    (h : 1 - κ ≤ om (s * t * z) + (om (s * (1 - t) * (1 - z)) + om ((1 - s) * t * (1 - z)) + om ((1 - s) * (1 - t) * z) + om ((1 - s) * (1 - t) * (1 - z)))) :
    om (s * (1 - t) * (1 - z)) + om ((1 - s) * t * (1 - z)) + om ((1 - s) * (1 - t) * z) + om ((1 - s) * (1 - t) * (1 - z)) ≤ 5 * κ := by
  obtain ⟨u, u1, u2, u3, hu⟩ : ∃ u, 1 - s ≤ u ∧ 1 - t ≤ u ∧ 1 - z ≤ u ∧ (u = 1 - s ∨ u = 1 - t ∨ u = 1 - z) := by
    rcases le_total (1 - s) (1 - t) with a | a <;> rcases le_total (1 - t) (1 - z) with b | b <;> rcases le_total (1 - s) (1 - z) with c | c
    all_goals first
      | exact ⟨1 - s, by linarith, by linarith, by linarith, Or.inl rfl⟩
      | exact ⟨1 - t, by linarith, by linarith, by linarith, Or.inr (Or.inl rfl)⟩
      | exact ⟨1 - z, by linarith, by linarith, by linarith, Or.inr (Or.inr rfl)⟩
  have u0 : 0 ≤ u := by linarith
  have ule : u ≤ 1 := by rcases hu with h | h | h <;> linarith
  have st := mul_nonneg s0 t0
  have small : s * t * z ≤ 1 - u := by
    have a1 : s * t ≤ s := mul_le_of_le_one_right s0 t1
    have a2 : s * t ≤ t := mul_le_of_le_one_left t0 s1
    have a3 : s * t * z ≤ s * t := mul_le_of_le_one_right st z1
    have a4 : s * t * z ≤ z := mul_le_of_le_one_left z0 (mul_le_one₀ s1 t0 t1)
    rcases hu with h | h | h <;> rw [h] <;> linarith
  have b1 : om (s * t * z) ≤ 1 - 2 / 3 * u := by
    refine (om_mono (mul_nonneg st z0) small).trans ?_
    have := _root_.rpow_one_add_le_one_add_mul_self (s := -u) (p := 2 / 3) (by linarith) (by norm_num) (by norm_num)
    unfold om; rw [show 1 - u = 1 + -u by ring]; linarith
  have u4 : u ≤ 0.00225 := by linarith
  have c0 : om (u * u) ≤ 0.132 * u := by
    have e : om (u * u) = u * u ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le u0 with h | h
      · rw [← h]; simp [om]
      · unfold om; rw [Real.mul_rpow u0 u0, ← Real.rpow_add h]
        nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add h]; norm_num
    have : u ^ (1 / 3 : ℝ) ≤ 0.132 := by
      have h1 : u ≤ (0.132 : ℝ) ^ (3 : ℕ) := u4.trans (by norm_num)
      refine (Real.rpow_le_rpow u0 h1 (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e]; nlinarith
  have s' : 0 ≤ 1 - s := by linarith
  have t' : 0 ≤ 1 - t := by linarith
  have z' : 0 ≤ 1 - z := by linarith
  have d1 : om (s * (1 - t) * (1 - z)) ≤ om (u * u) := om_mono (by positivity) (by
    rw [mul_assoc]; exact (mul_le_of_le_one_left (by positivity) s1).trans (mul_le_mul u2 u3 z' u0))
  have d2 : om ((1 - s) * t * (1 - z)) ≤ om (u * u) := om_mono (by positivity) (by
    rw [show (1 - s) * t * (1 - z) = t * ((1 - s) * (1 - z)) by ring]; exact (mul_le_of_le_one_left (by positivity) t1).trans (mul_le_mul u1 u3 z' u0))
  have d3 : om ((1 - s) * (1 - t) * z) ≤ om (u * u) := om_mono (by positivity) ((mul_le_of_le_one_right (by positivity) z1).trans (mul_le_mul u1 u2 t' u0))
  have d4 : om ((1 - s) * (1 - t) * (1 - z)) ≤ om (u * u) := om_mono (by positivity) ((mul_le_of_le_one_right (by positivity) (by linarith)).trans (mul_le_mul u1 u2 t' u0))
  linarith

/-- **the least distance to a base form**: either some form fits exactly on `k` elements, or there are a form `l` and `D > 0` with `k` elements within `D`, but no form has
`k` elements within `D/2` -/
theorem pick {M : Type} [Fintype M] (E : Finset M) (p : M → Fin 3 → ℝ) (L : (Fin 5 → ℝ) →ₗ[ℝ] (M → Fin 3 → ℝ)) {k : ℕ} (hk : k ≤ #E) :
    (∃ l, ∃ G ⊆ E, k ≤ #G ∧ ∀ m ∈ G, ∀ c, p m c = L l m c) ∨
    ∃ l D, 0 < D ∧ (∃ G ⊆ E, k ≤ #G ∧ ∀ m ∈ G, ∀ c, |p m c - L l m c| ≤ D) ∧ ∀ l', ∀ G ⊆ E, (∀ m ∈ G, ∀ c, |p m c - L l' m c| ≤ D / 2) → #G < k := by
  classical
  let good : ℝ → Prop := fun D => ∃ l, ∃ G ⊆ E, k ≤ #G ∧ ∀ m ∈ G, ∀ c, |p m c - L l m c| ≤ D
  let S : Set ℝ := {D | 0 ≤ D ∧ good D}
  have bd : BddBelow S := ⟨0, fun D h => h.1⟩
  have ne : S.Nonempty := by
    refine ⟨∑ m, ∑ c, |p m c|, sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, 0, E, Subset.rfl, hk, fun m _ c => ?_⟩
    rw [map_zero, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact (single_le_sum (f := fun c => |p m c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans (single_le_sum (f := fun m => ∑ c, |p m c|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ m))
  rcases (Real.sInf_nonneg fun D (h : D ∈ S) => h.1).eq_or_lt with h0 | h0
  · left
    -- one set `G` for arbitrarily small distances
    by_contra hc; push Not at hc
    have far : ∀ G : Finset M, G ⊆ E → k ≤ #G → ∃ e > 0, ∀ l, ∃ m ∈ G, ∃ c, e < |p m c - L l m c| := fun G hG hk => by
      let R : (M → Fin 3 → ℝ) →ₗ[ℝ] (G → Fin 3 → ℝ) := LinearMap.funLeft ℝ (Fin 3 → ℝ) (Subtype.val : G → M)
      have cl : IsClosed (LinearMap.range (R ∘ₗ L) : Set (G → Fin 3 → ℝ)) := Submodule.closed_of_finiteDimensional _
      have nm : R p ∉ (LinearMap.range (R ∘ₗ L) : Set (G → Fin 3 → ℝ)) := by
        rintro ⟨l, hl⟩
        obtain ⟨m, hm, c, h⟩ := hc l G hG hk
        exact h (congrFun (congrFun hl ⟨m, hm⟩) c).symm
      obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp cl.isOpen_compl _ nm
      refine ⟨e / 2, half_pos e0, fun l => ?_⟩
      by_contra hh; push Not at hh
      refine he (?_ : (R ∘ₗ L) l ∈ Metric.ball (R p) e) ⟨l, rfl⟩
      rw [Metric.mem_ball, dist_comm]
      refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos e0).le).mpr fun m => (dist_pi_le_iff (half_pos e0).le).mpr fun c => ?_) (half_lt_self e0)
      rw [Real.dist_eq]; exact hh m.1 m.2 c
    choose! e e0 he using far
    let I := E.powerset.filter fun G => k ≤ #G
    have In : I.Nonempty := ⟨E, mem_filter.mpr ⟨mem_powerset_self _, hk⟩⟩
    obtain ⟨G0, h1, h2⟩ := exists_min_image I e In
    have e1 : 0 < e G0 := e0 _ (mem_powerset.mp (mem_filter.mp h1).1) (mem_filter.mp h1).2
    obtain ⟨D, ⟨_, l, G, hG, hk', hD⟩, lt⟩ := exists_lt_of_csInf_lt ne (h0 ▸ e1)
    obtain ⟨m, hm, c, h⟩ := he G hG hk' l
    have := h2 G (mem_filter.mpr ⟨mem_powerset.mpr hG, hk'⟩)
    exact absurd (hD m hm c) (not_le.mpr (by linarith))
  · right
    obtain ⟨D, ⟨D0, l, hl⟩, lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < 2 * sInf S by linarith)
    have Dp : 0 < D := lt_of_lt_of_le h0 (csInf_le bd ⟨D0, l, hl⟩)
    refine ⟨l, D, Dp, hl, fun l' G hG h => ?_⟩
    by_contra hc; push Not at hc
    have := csInf_le bd (show D / 2 ∈ S from ⟨by linarith, l', G, hG, hc, h⟩)
    linarith
end Shapes.Loeb
