import Bend.Pencil

/-!
# P1063, Lemma V: the fan at one hub (with `ρ = η/20` in place of `η/7`)
-/
open Finset
namespace Shapes.Bend

/-- a linear function that is small at the corners of a triangle that is not thin has small slopes -/
lemma flat {α β K D c h m : ℝ} (h0 : 0 < h) (hD : h ≤ D) (c0 : 0 ≤ c) (cD : c ≤ D) (a1 : |K| ≤ m) (a2 : |K + α * D| ≤ m) (a3 : |K + α * c + β * h| ≤ m) :
    (|α| + |β|) * h ≤ 4 * m := by
  obtain ⟨p1, p2⟩ := abs_le.mp a1
  obtain ⟨p3, p4⟩ := abs_le.mp a2
  obtain ⟨p5, p6⟩ := abs_le.mp a3
  have D0 : 0 < D := by linarith
  have e1 : |α| * h ≤ 2 * m := by
    have : |α| * D ≤ 2 * m := by
      rw [show |α| * D = |α * D| by rw [abs_mul, abs_of_pos D0]]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left hD (abs_nonneg _)).trans this
  have e2 : |β| * h ≤ 2 * m := by
    rw [show |β| * h = |β * h| by rw [abs_mul, abs_of_pos h0]]
    -- the value over the foot of the altitude lies between the two others
    have q1 : -m ≤ K + α * c := by
      refine le_of_mul_le_mul_right ?_ D0
      nlinarith [mul_le_mul_of_nonneg_right p1 (sub_nonneg.mpr cD), mul_le_mul_of_nonneg_right p3 c0]
    have q2 : K + α * c ≤ m := by
      refine le_of_mul_le_mul_right ?_ D0
      nlinarith [mul_le_mul_of_nonneg_right p2 (sub_nonneg.mpr cD), mul_le_mul_of_nonneg_right p4 c0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- values of three functions at three points of a plane; `ex, ey, ez` = the small offsets -/
structure Tri (ρ D c h : ℝ) (α β ν k ex ey ez : Fin 3 → ℝ) : Prop where
  rho : 0 < ρ
  hh : 20 * ρ ≤ h
  hD : h ≤ D
  c0 : 0 ≤ c
  cD : c ≤ D
  bx : ∀ j, |ex j| ≤ ρ
  by' : ∀ j, |ey j| ≤ ρ
  bz : ∀ j, |ez j| ≤ ρ
  le : ∀ i j, k i + α i * (![0, D, c] j) + β i * (![0, 0, h] j) ≤ α i * ex j + β i * ey j + ν i * ez j
  own : ∀ i, k i + α i * (![0, D, c] i) + β i * (![0, 0, h] i) = 0
  own' : ∀ i, α i * ex i + β i * ey i + ν i * ez i = 0
  pos : ∀ i j, i ≠ j → 0 < k i + α i * (![0, D, c] j) + β i * (![0, 0, h] j)

namespace Tri
variable {ρ D c h : ℝ} {α β ν k ex ey ez : Fin 3 → ℝ}

lemma small (ρ0 : 0 < ρ) {x y : ℝ} (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) (α β : ℝ) : |α * x + β * y| ≤ ρ * (|α| + |β|) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left hx (abs_nonneg α)
  have := mul_le_mul_of_nonneg_left hy (abs_nonneg β)
  linarith

/-- slopes for three values -/
lemma flat3 (T : Tri ρ D c h α β ν k ex ey ez) {A B K m : ℝ} (hv : ∀ j : Fin 3, |K + A * (![0, D, c] j) + B * (![0, 0, h] j)| ≤ m) : (|A| + |B|) * h ≤ 4 * m := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
  simp at h0 h1 h2
  exact flat (by have := T.rho; have := T.hh; linarith) T.hD T.c0 T.cD h0 h1 h2

lemma ge (T : Tri ρ D c h α β ν k ex ey ez) (i j : Fin 3) : 0 ≤ k i + α i * (![0, D, c] j) + β i * (![0, 0, h] j) := by
  by_cases e : i = j
  · rw [← e, T.own]
  · exact (T.pos i j e).le

lemma nu (T : Tri ρ D c h α β ν k ex ey ez) (i : Fin 3) : ν i ≠ 0 := by
  intro e
  have b : ∀ j, |k i + α i * (![0, D, c] j) + β i * (![0, 0, h] j)| ≤ ρ * (|α i| + |β i|) := fun j => by
    rw [abs_of_nonneg (T.ge i j)]
    have := T.le i j; rw [e, zero_mul, add_zero] at this
    exact this.trans ((le_abs_self _).trans (small T.rho (T.bx j) (T.by' j) _ _))
  have f := T.flat3 b
  have g : |α i| + |β i| = 0 := by
    have := add_nonneg (abs_nonneg (α i)) (abs_nonneg (β i))
    have := T.rho; have := mul_le_mul_of_nonneg_left T.hh ‹0 ≤ |α i| + |β i|›
    nlinarith
  obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by fin_cases i; exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  have := b j; rw [g, mul_zero] at this
  have := T.pos i j hj; have := le_abs_self (k i + α i * (![0, D, c] j) + β i * (![0, 0, h] j)); linarith

/-- the functions may be multiplied by positive numbers -/
lemma scale (T : Tri ρ D c h α β ν k ex ey ez) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) :
    Tri ρ D c h (fun i => r i * α i) (fun i => r i * β i) (fun i => r i * ν i) (fun i => r i * k i) ex ey ez where
  rho := T.rho
  hh := T.hh
  hD := T.hD
  c0 := T.c0
  cD := T.cD
  bx := T.bx
  by' := T.by'
  bz := T.bz
  le i j := by have := mul_le_mul_of_nonneg_left (T.le i j) (hr i).le; linarith
  own i := by have := T.own i; linear_combination r i * this
  own' i := by have := T.own' i; linear_combination r i * this
  pos i j h := by have := mul_pos (hr i) (T.pos i j h); linarith

lemma opp (T : Tri ρ D c h α β ν k ex ey ez) {i j : Fin 3} (hi : ν i = 1) (hj : ν j = -1) : False := by
  have ne : j ≠ i := fun e => by rw [e, hi] at hj; norm_num at hj
  have b : ∀ p, |(k i + k j) + (α i + α j) * (![0, D, c] p) + (β i + β j) * (![0, 0, h] p)| ≤ ρ * (|α i + α j| + |β i + β j|) := fun p => by
    have h1 := T.ge i p; have h2 := T.ge j p; have h3 := T.le i p; have h4 := T.le j p
    rw [hi] at h3; rw [hj] at h4
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) ((le_abs_self _).trans (small T.rho (T.bx p) (T.by' p) (α i + α j) (β i + β j)))
  have f := T.flat3 b
  have g : |α i + α j| + |β i + β j| = 0 := by
    have := add_nonneg (abs_nonneg (α i + α j)) (abs_nonneg (β i + β j))
    have := T.rho; have := mul_le_mul_of_nonneg_left T.hh ‹0 ≤ |α i + α j| + |β i + β j|›
    nlinarith
  have := b i; rw [g, mul_zero] at this
  have h1 := T.own i; have h2 := T.pos j i ne
  have := le_abs_self ((k i + k j) + (α i + α j) * (![0, D, c] i) + (β i + β j) * (![0, 0, h] i)); linarith

lemma same (T : Tri ρ D c h α β ν k ex ey ez) (h' : ∀ i j, ν i = ν j) : False := by
  let g : Fin 3 → Fin 3 → ℝ := fun i j => |α j - α i| + |β j - β i|
  have g0 : ∀ i j, 0 ≤ g i j := fun i j => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have gs : ∀ i j, g i j = g j i := fun i j => by simp only [g]; rw [abs_sub_comm (α j), abs_sub_comm (β j)]
  have b : ∀ i j, k j + α j * (![0, D, c] i) + β j * (![0, 0, h] i) ≤ ρ * g i j := fun i j => by
    have h1 := T.le j i; have h2 := T.own' i; have e := h' i j
    refine le_trans ?_ ((le_abs_self _).trans (small T.rho (T.bx i) (T.by' i) (α j - α i) (β j - β i)))
    rw [e] at h2; linarith
  let S := g 0 1 + g 0 2 + g 1 2
  have gS : ∀ p i j, i ≠ j → ρ * g p i + ρ * g p j ≤ ρ * S := fun p i j hij => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ T.rho.le
    have z : ∀ i, g i i = 0 := fun i => by simp [g]
    have := g0 0 1; have := g0 0 2; have := g0 1 2
    have := gs 1 0; have := gs 2 0; have := gs 2 1
    have := z 0; have := z 1; have := z 2
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp only [S] <;> first | exact absurd rfl hij | (simp at *; linarith)
  have f : ∀ i j, i ≠ j → g i j * h ≤ 4 * (ρ * S) := fun i j hij => T.flat3 (K := k j - k i) (A := α j - α i) (B := β j - β i) fun p => by
    have h1 := b p i; have h2 := b p j; have h3 := T.ge i p; have h4 := T.ge j p; have h5 := gS p i j hij
    have := mul_nonneg T.rho.le (g0 p i); have := mul_nonneg T.rho.le (g0 p j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have f1 := f 0 1 (by decide); have f2 := f 0 2 (by decide); have f3 := f 1 2 (by decide)
  have S0 : 0 ≤ S := add_nonneg (add_nonneg (g0 _ _) (g0 _ _)) (g0 _ _)
  have : S * h ≤ 12 * (ρ * S) := by simp only [S] at *; linarith
  have := mul_le_mul_of_nonneg_left T.hh S0
  have := T.rho
  have SS : S = 0 := by nlinarith
  have := T.pos 1 0 (by decide)
  have h1 := b 0 1
  have : g 0 1 = 0 := by have := g0 0 1; have := g0 0 2; have := g0 1 2; simp only [S] at SS; linarith
  rw [this, mul_zero] at h1; linarith

/-- **no triangle of three members at one hub is fat** -/
theorem no (T : Tri ρ D c h α β ν k ex ey ez) : False := by
  have T' := T.scale (fun i => |ν i|⁻¹) fun i => inv_pos.mpr (abs_pos.mpr (T.nu i))
  have v : ∀ i, |ν i|⁻¹ * ν i = 1 ∨ |ν i|⁻¹ * ν i = -1 := fun i => by
    rcases lt_or_gt_of_ne (T.nu i) with h | h
    · right; rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
    · left; rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
  by_cases s : ∀ i j, |ν i|⁻¹ * ν i = |ν j|⁻¹ * ν j
  · exact T'.same s
  push Not at s
  obtain ⟨i, j, hij⟩ := s
  rcases v i with h1 | h1 <;> rcases v j with h2 | h2
  · exact hij (h1.trans h2.symm)
  · exact T'.opp h1 h2
  · exact T'.opp h2 h1
  · exact hij (h1.trans h2.symm)
end Tri

open scoped InnerProductSpace
variable {A B X : Type}

set_option maxHeartbeats 1000000 in
/-- **Lemma V of P1063.** Members of one family at one hub `z` whose points `a + b` are within `η/20` of the ray of the hub: all their corners `a` lie within
`η` of one 2-plane. -/
theorem SF.fan' [DecidableEq A] {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)} (h : SF a b x l F) {η : ℝ} (hη : 0 < η) (z : X)
    (hz : ∀ m ∈ F, m.2.2 = z) (H : ∀ m ∈ F, ∃ c : ℝ, 0 ≤ c ∧ ‖a m.1 + b m.2.1 - c • x m.2.2‖ ≤ η / 20) :
    ∃ P : AffineSubspace ℝ E4, Module.finrank ℝ P.direction = 2 ∧ x z ∈ P.direction ∧ ∀ m ∈ F, Metric.infDist (a m.1) P ≤ η := by
  classical
  have x0 : x z ≠ 0 := fun e => by have := h.lx z; rw [e, map_zero] at this; exact lt_irrefl _ this
  set v0 : E4 := ‖x z‖⁻¹ • x z with hv0
  have n0 : ‖v0‖ = 1 := by rw [hv0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)]
  have i0 : ⟪v0, v0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, n0]; norm_num
  let π : E4 → E4 := fun w => w - ⟪v0, w⟫_ℝ • v0
  have π0 : ∀ w, ⟪v0, π w⟫_ℝ = 0 := fun w => by simp only [π, inner_sub_right, inner_smul_right, i0]; ring
  -- the plane through `p` along `v0` and a unit vector `v1`
  have plane : ∀ (p v1 : E4), ‖v1‖ = 1 → ⟪v0, v1⟫_ℝ = 0 → ∃ P : AffineSubspace ℝ E4, Module.finrank ℝ P.direction = 2 ∧ x z ∈ P.direction ∧
      ∀ (w : E4) (s t : ℝ), p + s • v0 + t • v1 ∈ P ∧ Metric.infDist w P ≤ ‖w - (p + s • v0 + t • v1)‖ := by
    intro p v1 n1 o1
    have on : Orthonormal ℝ ![v0, v1] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [n0, n1, o1, real_inner_comm v0 v1]
    refine ⟨AffineSubspace.mk' p (Submodule.span ℝ (Set.range ![v0, v1])), ?_, ?_, fun w s t => ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_eq_card on.linearIndependent, Fintype.card_fin]
    · rw [AffineSubspace.direction_mk', show x z = ‖x z‖ • v0 by rw [hv0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x0), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have : p + s • v0 + t • v1 ∈ AffineSubspace.mk' p (Submodule.span ℝ (Set.range ![v0, v1])) := by
        rw [AffineSubspace.mem_mk']
        have e : p + s • v0 + t • v1 -ᵥ p = s • v0 + t • v1 := by rw [vsub_eq_sub]; abel
        rw [e]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      exact ⟨this, by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem this⟩
  -- extension of orthonormal vectors
  have ext3 : ∀ v1 v2 : E4, ‖v1‖ = 1 → ‖v2‖ = 1 → ⟪v0, v1⟫_ℝ = 0 → ⟪v0, v2⟫_ℝ = 0 → ⟪v1, v2⟫_ℝ = 0 →
      ∃ o : OrthonormalBasis (Fin 4) ℝ E4, o 0 = v0 ∧ o 1 = v1 ∧ o 2 = v2 := by
    intro v1 v2 n1 n2 o1 o2 o3
    have on : Orthonormal ℝ (({0, 1, 2} : Set (Fin 4)).restrict ![v0, v1, v2, 0]) := by
      rw [orthonormal_iff_ite]
      have o1' := o1; have o2' := o2; have o3' := o3
      rw [real_inner_comm] at o1' o2' o3'
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp [Set.restrict, n0, n1, n2, o1, o2, o3, o1', o2', o3']
    obtain ⟨o, ho⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨o, by simpa using ho 0 (by simp), by simpa using ho 1 (by simp), by simpa using ho 2 (by simp)⟩
  have ext1 : ∃ v1 : E4, ‖v1‖ = 1 ∧ ⟪v0, v1⟫_ℝ = 0 := by
    have on : Orthonormal ℝ (({0} : Set (Fin 4)).restrict ![v0, 0, 0, 0]) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Set.mem_singleton_iff] at hi hj
      subst hi; subst hj; simp [Set.restrict, n0]
    obtain ⟨o, ho⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have e : o 0 = v0 := by simpa using ho 0 (by simp)
    exact ⟨o 1, o.orthonormal.1 1, by rw [← e]; exact o.orthonormal.2 (by decide)⟩
  rcases F.eq_empty_or_nonempty with rfl | ne
  · obtain ⟨v1, n1, o1⟩ := ext1
    obtain ⟨P, h1, hd, _⟩ := plane 0 v1 n1 o1
    exact ⟨P, h1, hd, by simp⟩
  obtain ⟨w, hw, hw'⟩ := exists_max_image (F ×ˢ F) (fun w => ‖π (a w.2.1 - a w.1.1)‖) (ne.product ne)
  obtain ⟨m1, m2⟩ := w
  obtain ⟨hm1, hm2⟩ := mem_product.mp hw
  simp only at hm1 hm2 hw'
  have big : ∀ m ∈ F, ∀ m' ∈ F, ‖π (a m'.1 - a m.1)‖ ≤ ‖π (a m2.1 - a m1.1)‖ := fun m hm m' hm' => hw' (m, m') (mem_product.mpr ⟨hm, hm'⟩)
  set d2 := π (a m2.1 - a m1.1) with hd2
  by_cases D0 : ‖d2‖ = 0
  · obtain ⟨v1, n1, o1⟩ := ext1
    obtain ⟨P, h1, hd, h2⟩ := plane (a m1.1) v1 n1 o1
    refine ⟨P, h1, hd, fun m hm => ((h2 (a m.1) ⟪v0, a m.1 - a m1.1⟫_ℝ 0).2.trans ?_).trans hη.le⟩
    have : a m.1 - (a m1.1 + ⟪v0, a m.1 - a m1.1⟫_ℝ • v0 + (0 : ℝ) • v1) = π (a m.1 - a m1.1) := by simp only [π]; module
    rw [this]; have := big m1 hm1 m hm; linarith
  have D0 : 0 < ‖d2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm D0)
  set D := ‖d2‖ with hD
  set v1 := D⁻¹ • d2 with hv1
  have n1 : ‖v1‖ = 1 := by rw [hv1, norm_smul, norm_inv, Real.norm_of_nonneg D0.le, inv_mul_cancel₀ D0.ne']
  have o1 : ⟪v0, v1⟫_ℝ = 0 := by rw [hv1, inner_smul_right, π0, mul_zero]
  have i1 : ⟪v1, v1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have dv : d2 = D • v1 := by rw [hv1, smul_smul, mul_inv_cancel₀ D0.ne', one_smul]
  obtain ⟨P, h1, hd, h2⟩ := plane (a m1.1) v1 n1 o1
  refine ⟨P, h1, hd, fun m3 hm3 => ?_⟩
  by_contra far; push Not at far
  set d3 := π (a m3.1 - a m1.1) with hd3
  set c := ⟪v1, d3⟫_ℝ with hc
  set w := d3 - c • v1 with hw
  have ow : ⟪v1, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, inner_smul_right, i1, ← hc]; ring
  have ow0 : ⟪v0, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, inner_smul_right, o1, π0]; ring
  have hh : η < ‖w‖ := by
    refine lt_of_lt_of_le far ((h2 (a m3.1) ⟪v0, a m3.1 - a m1.1⟫_ℝ c).2.trans (le_of_eq ?_))
    congr 1; rw [hw, hd3]; simp only [π]; module
  have w0 : 0 < ‖w‖ := hη.trans hh
  set hgt := ‖w‖ with hhgt
  set v2 := hgt⁻¹ • w with hv2
  have n2 : ‖v2‖ = 1 := by rw [hv2, norm_smul, norm_inv, Real.norm_of_nonneg w0.le, inv_mul_cancel₀ w0.ne']
  have i2 : ⟪v2, v2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, n2]; norm_num
  have o2 : ⟪v0, v2⟫_ℝ = 0 := by rw [hv2, inner_smul_right, ow0, mul_zero]
  have o3 : ⟪v1, v2⟫_ℝ = 0 := by rw [hv2, inner_smul_right, ow, mul_zero]
  have wv : w = hgt • v2 := by rw [hv2, smul_smul, mul_inv_cancel₀ w0.ne', one_smul]
  have d3v : d3 = c • v1 + hgt • v2 := by rw [← wv, hw]; abel
  have nn : ∀ p q : ℝ, ‖p • v1 + q • v2‖ ^ 2 = p ^ 2 + q ^ 2 := fun p q => by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, i1, i2, o3, real_inner_comm v1 v2]
    have : ⟪v2, v1⟫_ℝ = 0 := by rw [real_inner_comm]; exact o3
    simp only [this, RCLike.conj_to_real]; ring
  have q1 : c ^ 2 + hgt ^ 2 ≤ D ^ 2 := by
    rw [← nn, ← d3v]; exact pow_le_pow_left₀ (norm_nonneg _) (big m1 hm1 m3 hm3) 2
  have q2 : (c - D) ^ 2 + hgt ^ 2 ≤ D ^ 2 := by
    rw [← nn, show (c - D) • v1 + hgt • v2 = π (a m3.1 - a m2.1) by
      have : π (a m3.1 - a m2.1) = d3 - d2 := by simp only [hd3, hd2, π, inner_sub_right]; module
      rw [this, d3v, dv]; module]
    exact pow_le_pow_left₀ (norm_nonneg _) (big m2 hm2 m3 hm3) 2
  have c0 : 0 ≤ c := by nlinarith [sq_nonneg hgt, sq_nonneg c]
  have cD : c ≤ D := by nlinarith [sq_nonneg hgt]
  have hD' : hgt ≤ D := by nlinarith [sq_nonneg c]
  obtain ⟨o, e0, e1, e2⟩ := ext3 v1 v2 n1 n2 o1 o2 o3
  -- the three members
  let m : Fin 3 → A × B × X := ![m1, m2, m3]
  have hm : ∀ i, m i ∈ F := fun i => by fin_cases i <;> assumption
  choose u κ hu using fun i => h.mem (m i) (hm i)
  choose t t0 ht using fun i => H (m i) (hm i)
  let e : Fin 3 → E4 := fun i => a (m i).1 + b (m i).2.1 - t i • x (m i).2.2
  have xv : x z = ‖x z‖ • v0 := by rw [hv0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x0), one_smul]
  have uz : ∀ i, u i (x z) = 0 := fun i => by have := (hu i).x0; rwa [hz _ (hm i)] at this
  have u0 : ∀ i, u i v0 = 0 := fun i => by rw [hv0, map_smul, uz, smul_zero]
  have rep : ∀ i w, u i w = u i v1 * ⟪v1, w⟫_ℝ + u i v2 * ⟪v2, w⟫_ℝ + u i (o 3) * ⟪o 3, w⟫_ℝ := fun i w => by
    conv_lhs => rw [← o.sum_repr w]
    rw [map_sum, Fin.sum_univ_four]
    simp only [map_smul, smul_eq_mul, o.repr_apply_apply, e0, e1, e2, u0, mul_zero, zero_add]
    ring
  have ne12 : ∀ i j, i ≠ j → (m j).1 ≠ (m i).1 := by
    have p2 : a m2.1 ≠ a m1.1 := fun e => by
      have : d2 = 0 := by rw [hd2, e, sub_self]; simp [π]
      rw [hD, this, norm_zero] at D0; exact lt_irrefl _ D0
    have p3 : a m3.1 ≠ a m1.1 := fun e => by
      have : d3 = 0 := by rw [hd3, e, sub_self]; simp [π]
      have h0 := nn c hgt; rw [← d3v, this, norm_zero] at h0; nlinarith [sq_nonneg c]
    have p4 : a m3.1 ≠ a m2.1 := fun e => by
      have : d3 = d2 := by rw [hd3, hd2, e]
      have h0 := nn (c - D) hgt; rw [show (c - D) • v1 + hgt • v2 = d3 - d2 by rw [d3v, dv]; module, this, sub_self, norm_zero] at h0; nlinarith [sq_nonneg (c - D)]
    intro i j hij e
    have e := congrArg a e
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact p2 e | exact p2 e.symm | exact p3 e | exact p3 e.symm | exact p4 e | exact p4 e.symm
  have val : ∀ i j, u i (a (m j).1) + κ i = (u i (a m1.1) + κ i) + u i v1 * (![0, D, c] j) + u i v2 * (![0, 0, hgt] j) := by
    have q : ∀ i w, u i (π w) = u i w := fun i w => by simp only [π, map_sub, map_smul, u0, smul_zero, sub_zero]
    intro i j
    fin_cases j
    · simp [m]
    · have h0 : u i d2 = u i (a m2.1) - u i (a m1.1) := by rw [hd2, q, map_sub]
      rw [dv, map_smul, smul_eq_mul] at h0
      simp [m]; linarith
    · have h0 : u i d3 = u i (a m3.1) - u i (a m1.1) := by rw [hd3, q, map_sub]
      rw [d3v, map_add, (u i).map_smul c v1, (u i).map_smul hgt v2, smul_eq_mul, smul_eq_mul] at h0
      simp [m]; linarith
  have ue : ∀ i j, u i (e j) = u i (a (m j).1) + u i (b (m j).2.1) := fun i j => by
    simp only [e]; rw [hz _ (hm j), map_sub, map_add, map_smul, uz, smul_zero, sub_zero]
  have bd : ∀ (v : E4) j, ‖v‖ = 1 → |⟪v, e j⟫_ℝ| ≤ η / 20 := fun v j hv => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, one_mul]; exact ht j
  have f1 : ∀ i j, (u i (a m1.1) + κ i) + u i v1 * (![0, D, c] j) + u i v2 * (![0, 0, hgt] j) ≤ u i v1 * ⟪v1, e j⟫_ℝ + u i v2 * ⟪v2, e j⟫_ℝ + u i (o 3) * ⟪o 3, e j⟫_ℝ := fun i j => by
    rw [← val, ← rep, ue]
    have : 0 ≤ u i (b (m j).2.1) - κ i := by
      by_cases hb : (m j).2.1 = (m i).2.1
      · rw [hb, (hu i).b0]
      · exact ((hu i).bp _ hb).le
    linarith
  have f2 : ∀ i, (u i (a m1.1) + κ i) + u i v1 * (![0, D, c] i) + u i v2 * (![0, 0, hgt] i) = 0 := fun i => by rw [← val, (hu i).a0]
  have f3 : ∀ i, u i v1 * ⟪v1, e i⟫_ℝ + u i v2 * ⟪v2, e i⟫_ℝ + u i (o 3) * ⟪o 3, e i⟫_ℝ = 0 := fun i => by
    rw [← rep, ue]; have := (hu i).a0; have := (hu i).b0; linarith
  have f4 : ∀ i j, i ≠ j → 0 < (u i (a m1.1) + κ i) + u i v1 * (![0, D, c] j) + u i v2 * (![0, 0, hgt] j) := fun i j hij => by
    rw [← val]; exact (hu i).ap _ (ne12 i j hij)
  have g1 := fun j => bd v1 j n1
  have g2 := fun j => bd v2 j n2
  have g3 := fun j => bd (o 3) j (o.orthonormal.1 3)
  have r0 : 0 < η / 20 := by linarith
  have r1 : 20 * (η / 20) ≤ hgt := by linarith
  have X : ∀ (α β ν k ex ey ez : Fin 3 → ℝ), (∀ i, α i = u i v1) → (∀ i, β i = u i v2) → (∀ i, ν i = u i (o 3)) → (∀ i, k i = u i (a m1.1) + κ i) →
      (∀ j, ex j = ⟪v1, e j⟫_ℝ) → (∀ j, ey j = ⟪v2, e j⟫_ℝ) → (∀ j, ez j = ⟪o 3, e j⟫_ℝ) → False := by
    intro α β ν k ex ey ez h1 h2 h3 h4 h5 h6 h7
    simp only [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7] at f1 f2 f3 f4 g1 g2 g3
    clear_value D c hgt
    exact Tri.no ⟨r0, r1, hD', c0, cD, g1, g2, g3, f1, f2, f3, f4⟩
  exact X _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem SF.fan [DecidableEq A] {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)} (h : SF a b x l F) {η : ℝ} (hη : 0 < η) (z : X)
    (hz : ∀ m ∈ F, m.2.2 = z) (H : ∀ m ∈ F, ∃ c : ℝ, 0 ≤ c ∧ ‖a m.1 + b m.2.1 - c • x m.2.2‖ ≤ η / 20) :
    ∃ P : AffineSubspace ℝ E4, Module.finrank ℝ P.direction = 2 ∧ ∀ m ∈ F, Metric.infDist (a m.1) P ≤ η := by
  obtain ⟨P, h1, _, h2⟩ := h.fan' hη z hz H
  exact ⟨P, h1, h2⟩
end Shapes.Bend
#print axioms Shapes.Bend.SF.fan
