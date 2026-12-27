import Bend.No2

/-!
# P1099: general position in the limit; choice of the numbers `τ` and `ε`
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Two
variable {Y : Two}

/-- determinants of `z1, z2, v` at two `a` and one `b`; at two `b` and one `a` -/
noncomputable def DA (Y : Two) (v : Fin 5 → K) (y y' : Pt Y.A) (z : Pt Y.B) : K := d3 1 1 (Y.b1 z) (Y.a2 y) (Y.a2 y') 1 (Y.fa v y) (Y.fa v y') (Y.fb v z)
noncomputable def DB (Y : Two) (v : Fin 5 → K) (z z' : Pt Y.B) (y : Pt Y.A) : K := d3 (Y.b1 z) (Y.b1 z') 1 1 1 (Y.a2 y) (Y.fb v z) (Y.fb v z') (Y.fa v y)

lemma nd_of {v : Fin 5 → K} (h : ∀ y y' z, ¬ eqv y y' → Y.DA v y y' z ≠ 0) : Y.ND v := fun y y' z hy k l ⟨h1, h2, h3⟩ => by
  refine h y y' z hy ?_
  unfold eA at h1 h2; unfold eB at h3
  unfold DA d3
  linear_combination (1 - Y.a2 y' * Y.b1 z) * h1 + (Y.a2 y * Y.b1 z - 1) * h2 + (Y.a2 y' - Y.a2 y) * h3

/-- the form through three points, with a shifted comparison form -/
lemma nd_LT {e h : Fin 5 → K} {b b' : Pt Y.B} {a0 : Pt Y.A} (k0 l0 : K) (H : ∀ y y' z, ¬ eqv y y' → Y.DA e y y' z * Y.DB h b b' a0 ≠ Y.DA h y y' z * Y.DB e b b' a0) :
    Y.ND (Y.LT (Y.sh e k0 l0) h b b' a0) := fun y y' z hy k l ⟨h1, h2, h3⟩ => by
  refine H y y' z hy ?_
  unfold eA at h1 h2; unfold eB at h3
  rw [Y.fa_LT] at h1 h2; rw [Y.fb_LT] at h3
  have q3 : c3 (Y.vB (Y.sh e k0 l0) h b) (Y.vB (Y.sh e k0 l0) h b') (Y.vA (Y.sh e k0 l0) h a0) = - Y.DB h b b' a0 := by simp only [c3, vA, vB, DB, Matrix.cons_val]
  have q4 : c4 (Y.vB (Y.sh e k0 l0) h b) (Y.vB (Y.sh e k0 l0) h b') (Y.vA (Y.sh e k0 l0) h a0) = Y.DB e b b' a0 := by
    simp only [c4, vA, vB, DB, Matrix.cons_val, Y.fa_sh, Y.fb_sh, eA, eB, d3]; ring
  simp only [dt, q3, q4] at h1 h2 h3
  generalize c1 (Y.vB (Y.sh e k0 l0) h b) (Y.vB (Y.sh e k0 l0) h b') (Y.vA (Y.sh e k0 l0) h a0) = C1 at h1 h2 h3
  generalize c2 (Y.vB (Y.sh e k0 l0) h b) (Y.vB (Y.sh e k0 l0) h b') (Y.vA (Y.sh e k0 l0) h a0) = C2 at h1 h2 h3
  generalize Y.DB h b b' a0 = P at *
  generalize Y.DB e b b' a0 = P' at *
  simp only [vA, vB, Matrix.cons_val, Y.fa_sh, Y.fb_sh, eA, eB] at h1 h2 h3
  unfold DA d3
  linear_combination -((1 - Y.a2 y' * Y.b1 z) * h1 + (Y.a2 y * Y.b1 z - 1) * h2 + (Y.a2 y' - Y.a2 y) * h3)

lemma sw_sh (v : Fin 5 → K) (k l : K) : Y.swap.sh v l k = Y.sh v k l := by
  show v + (-k) • Y.z2 + (-l) • Y.z1 = v + (-l) • Y.z1 + (-k) • Y.z2
  exact add_right_comm _ _ _

/-- **general position** excludes a non-null set of members -/
theorem no_members {e h : Fin 5 → K} (g1 : ∀ y y' z, ¬ eqv y y' → Y.DA e y y' z ≠ 0)
    (g2 : ∀ y y' z b b' a0, ¬ eqv y y' → ¬ eqv b b' → Y.DA e y y' z * Y.DB h b b' a0 ≠ Y.DA h y y' z * Y.DB e b b' a0) : Y.mM Y.G = 0 := by
  classical
  by_contra h0
  obtain ⟨Λ, ct, hx⟩ := centres (nd_of g1)
  haveI := ct.to_subtype
  let G1 : Λ × Λ → Set (Pt Y.M) := fun p => Y.G ∩ (Y.pA ⁻¹' Y.NA (Y.sh e p.1 p.2) ∩ Y.pB ⁻¹' Y.NB (Y.sh e p.1 p.2))
  have m1 : ∀ p, MeasurableSet (G1 p) := fun p => Y.mG.inter ((meas_mp Y.a (mNA _)).inter (meas_mp Y.b (mNB _)))
  obtain ⟨p, hp⟩ : ∃ p, Y.mM (G1 p) ≠ 0 := by
    by_contra hc; push Not at hc
    have h1 : ∀ᵐ m ∂Y.mM, ∀ p, m ∉ G1 p := ae_all_iff.mpr fun p => measure_eq_zero_iff_ae_notMem.mp (hc p)
    refine h0 (Y.of_kx Y.mG ?_)
    filter_upwards [hx, Y.ae_kx h1] with x h2 h3
    refine small_null fun δ δ0 => ?_
    obtain ⟨k, hk, l, hl, h4⟩ := h2 δ δ0
    refine le_trans (measure_mono_ae ?_) h4
    filter_upwards [h3] with m h5 h6
    exact ⟨h6, fun h7 => h5 (⟨k, hk⟩, ⟨l, hl⟩) ⟨h6, h7.1, h7.2⟩⟩
  obtain ⟨S, hS⟩ := approx (uniM Y.Z Y.cM) (m1 p)
  have a1 : ∀ᵐ m ∂Y.mM, m ∈ int S → m ∈ Y.G ∧ Y.pA m ∈ Y.NA (Y.sh e p.1 p.2) ∧ Y.pB m ∈ Y.NB (Y.sh e p.1 p.2) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with m h1 h2
    have : m ∈ G1 p := by by_contra h3; exact h1 (Or.inr ⟨h2, h3⟩)
    exact ⟨this.1, this.2.1, this.2.2⟩
  have key := no_two (h := h) a1 (fun b b' a0 hb => nd_LT _ _ fun y y' z hy => g2 y y' z b b' a0 hy hb) (fun a a' b0 ha => by
    rw [← sw_sh]
    exact nd_LT (Y := Y.swap) (e := e) (h := h) (p.2 : K) (p.1 : K) fun y y' z hy => by
      have h1 := g2 a a' b0 y y' z ha hy
      intro h2
      have e1 : ∀ v, Y.swap.DA v y y' z = Y.DB v y y' z * -1 := fun v => by
        show d3 1 1 (Y.a2 z) (Y.b1 y) (Y.b1 y') 1 (Y.fb v y) (Y.fb v y') (Y.fa v z) = _; unfold DB d3; ring
      have e2 : ∀ v, Y.swap.DB v a a' b0 = Y.DA v a a' b0 * -1 := fun v => by
        show d3 (Y.a2 a) (Y.a2 a') 1 1 1 (Y.b1 b0) (Y.fa v a) (Y.fa v a') (Y.fb v b0) = _; unfold DA d3; ring
      rw [e1, e2, e1, e2] at h2
      exact h1 (by linear_combination -h2))
  refine hp (null_ae (measure_eq_zero_iff_ae_notMem.mp hS |>.and (measure_eq_zero_iff_ae_notMem.mp key)) fun m hm ⟨h1, h2⟩ => h1 (Or.inl ⟨hm, h2⟩))
end Two
end Shapes.Loeb
