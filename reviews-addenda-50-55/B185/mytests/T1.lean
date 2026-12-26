import LeanShapes.Lower
/-! Own tests of reader B185, part 1: (2C) unfolded, the limit, half-space maps, inner points. -/
open Finset Filter Topology Asymptotics TwoPolygons
namespace Shapes

/-- TEST A. (2C) unfolded, without sup, limit or little-o: only LARGE sizes count, so no small case can make it false,
and the bound is on every single family. -/
theorem twoC_plain : TwoC ↔ ∃ O₁ ∈ 𝓝 e1, ∃ O₂ ∈ 𝓝 e2, ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0,
    ∀ (A B : Finset V5) (T : Finset (Finset V5)), Config (A ∪ B) → (A ∪ B).card ≤ n → (A : Set V5) ⊆ O₁ →
      (B : Set V5) ⊆ O₂ → (∀ t ∈ T, IsFace (A ∪ B) t ∧ TwoOne A B t) →
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (t ∩ t').card ≤ 1) → (T.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  unfold TwoC
  refine exists_congr fun O₁ => and_congr_right fun _ => exists_congr fun O₂ => and_congr_right fun _ => ?_
  rw [isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨n0, h0⟩ := eventually_atTop.mp (h hε)
    refine ⟨n0, fun n hn A B T h1 h2 h3 h4 h5 h6 => ?_⟩
    have k := h0 n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at k
    refine le_trans ?_ k
    exact_mod_cast le_csSup (bddAbove_famSizes2 O₁ O₂ n)
      ⟨A, B, T, h1, h2, h3, h4, ⟨fun t ht => (h5 t ht).1, h6⟩, fun t ht => (h5 t ht).2, rfl⟩
  · intro h ε hε
    obtain ⟨n0, h0⟩ := h ε hε
    refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    obtain ⟨A, B, T, h1, h2, h3, h4, h5, h6, h7⟩ := lam2_mem O₁ O₂ n
    rw [← h7]
    exact h0 n hn A B T h1 h2 h3 h4 (fun t ht => ⟨h5.face t ht, h6 t ht⟩) h5.lin

/-- TEST B. Under (2C) the ratio really converges to 1/8 (the question says "limit", `cstar` is an upper limit). -/
theorem limit_of_twoC (h : TwoC) : Tendsto (fun n : ℕ => (maxDeg n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 8)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := degree_bound_of_twoC h (half_pos hε)
  obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (max n0 n1) 5, fun n hn => ?_⟩
  have h5 : 5 ≤ n := (le_max_right _ _).trans hn
  have a0 : n0 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have a1 : (n1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast h5
  have up : (maxDeg n : ℝ) ≤ (1 / 8 + ε / 2) * (n : ℝ) ^ 2 := by
    refine maxDeg_le_of (by positivity) fun k hk => ?_
    obtain ⟨X, hX, h5, C, z, h1, _, h3, rfl⟩ := hk
    have := hn0 X hX h5 C z (by omega) h3
    rw [h1] at this
    rw [Nat.cast_natAbs]; exact_mod_cast this
  have lo : (((n - 1) / 2).choose 2 : ℝ) ≤ maxDeg n := by exact_mod_cast maxDeg_ge h5
  set m := (n - 1) / 2 with hm
  have h2 : (n : ℝ) - 2 ≤ 2 * m := by
    have : n ≤ 2 * m + 2 := by omega
    have : (n : ℝ) ≤ 2 * m + 2 := by exact_mod_cast this
    linarith
  rw [Nat.cast_choose_two ℝ m] at lo
  have h4 : ((n : ℝ) - 2) * (n - 4) / 8 ≤ m * (m - 1) / 2 := by nlinarith
  have h6 : 1 < n * ε := by
    have := hn1.trans_le a1
    rwa [div_lt_iff₀ hε] at this
  have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; nlinarith

/-- TEST C. If all image vectors lie in one open half-space and `z` in the opposite one, the degree is 0, for every shape. -/
theorem degree_zero_halfspace {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4)
    (l : V4 →ₗ[ℝ] ℝ) (hz : l z ≤ 0) (hC : ∀ x ∈ X, 0 < l (C x)) : shapeDegree X hX h5 C z = 0 := by
  unfold shapeDegree Surface.degree
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨v, hv, e⟩ := Surface.exists_enum ht
  change Surface.cs v = t at e
  rw [← e, Surface.Qset_eq hv, Surface.Q]
  have hm : ∀ i, 0 < l (C (v i)) := fun i => hC _ ((mem_facets.mp ht).1 (by rw [← e, Surface.cs]; fin_cases i <;> simp))
  have : ¬ Covers (C (v 0)) (C (v 1)) (C (v 2)) (C (v 3)) z := by
    rintro ⟨a, b, c, d, h1, h2, h3, h4, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul] at hz
    have := mul_pos h1 (hm 0); have := mul_pos h2 (hm 1); have := mul_pos h3 (hm 2); have := mul_pos h4 (hm 3)
    linarith
  rw [cov, ite_eq_right this, mul_zero]

/-- TEST D. A point of `X` inside the shape (a positive combination of five others) lies in no facet; such an `X` is
excluded from `degSizes` by the condition `verts = X`, so `n` counts true corners. -/
theorem inner_point_excluded {X S : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) {p : V5} (hp : p ∈ X) (hS : S ⊆ X)
    (hc : S.card = 5) (hpS : p ∉ S) (c : V5 → ℝ) (hc0 : ∀ x ∈ S, 0 < c x) (e : p = ∑ x ∈ S, c x • x) :
    (surf X hX h5).verts ≠ X := by
  intro h
  rw [← h, Surface.mem_verts] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  obtain ⟨h1, h4, y, y0, y1⟩ := mem_facets.mp ht
  have h0 : ∑ x ∈ S, c x * y x = 0 := by
    have := y0 p hpt
    rw [e, map_sum] at this; simpa using this
  have nn : ∀ x ∈ S, 0 ≤ c x * y x := fun x hx => by
    by_cases hxt : x ∈ t
    · rw [y0 x hxt, mul_zero]
    · exact (mul_pos (hc0 x hx) (y1 x (hS hx) hxt)).le
  have all := (sum_eq_zero_iff_of_nonneg nn).mp h0
  have sub : S ⊆ t := fun x hx => by
    by_contra hxt
    exact (mul_pos (hc0 x hx) (y1 x (hS hx) hxt)).ne' (all x hx)
  have := card_le_card sub
  omega
end Shapes
#print axioms Shapes.twoC_plain
#print axioms Shapes.limit_of_twoC
#print axioms Shapes.degree_zero_halfspace
#print axioms Shapes.inner_point_excluded
