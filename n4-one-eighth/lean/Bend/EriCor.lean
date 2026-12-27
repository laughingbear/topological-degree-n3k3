import Bend.EriMain
/-! # The explicit bound, and edges that do not lie in exactly four facets -/
open Finset Module
namespace Shapes.Eri

/-- **Explicit form**: a convex 4-polytope with `n` corners has at most `144 M⁴ L(n) + 12 n²/M` facets with more than four
corners, for every `M ≥ 1`. -/
theorem erickson_explicit {V : Finset P4} (hV : IsPolytope4 V) {M : ℕ} (hM : 1 ≤ M) :
    ((nonSimplex V).ncard : ℝ) ≤ 144 * (M : ℝ) ^ 4 * L V.card + 12 * (V.card : ℝ) ^ 2 / M := by
  classical
  have hc : (V.image up).card = V.card := card_image_of_injective _ up_inj
  have h1 := nonsimplex_le (pol_up hV) hM
  rw [hc] at h1
  refine le_trans ?_ h1
  have := Set.ncard_le_ncard_of_injOn (s := nonSimplex V) (t := (((Fs (V.image up)).filter fun Q => 4 < Q.card : Finset (Finset V5)) : Set (Finset V5)))
    (fun Q => Q.image up) (fun Q hQ => ?_) (fun a _ b _ e => image_injective up_inj e) (finite_toSet _)
  · rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  · refine mem_coe.mpr (mem_filter.mpr ⟨mem_Fs.mpr (fac_up hQ.1), ?_⟩)
    rw [card_image_of_injective _ up_inj]; exact hQ.2

/-- **Corollary** (corners in general position): only `o(n²)` edges do not lie in exactly four facets. -/
theorem edges_not_four {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card), n0 ≤ X.card →
    ((surf X hX h5).non4.card : ℝ) ≤ ε * (X.card : ℝ) ^ 2 := by
  obtain ⟨D, hD⟩ := exists_nat_gt (990 / ε)
  have d0 : (0 : ℝ) < D := lt_trans (by positivity) hD
  obtain ⟨n0, hn⟩ := Filter.eventually_atTop.mp (lowstar.def (show (0 : ℝ) < ε / (162 * D) by positivity))
  refine ⟨n0, fun X hX h5 hc => ?_⟩
  have h2 := hn _ hc
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have b := Surface.beta_le (planar hX h5) (by have := euler hX h5; omega) D
  have t := lowTris_le (hX := hX) (h5 := h5) le_rfl D
  have f := facets_le hX h5
  have t' : (((surf X hX h5).lowTris D).card : ℝ) ≤ 3 * D * L X.card := by
    have : (3 * D - 5) * L X.card ≤ 3 * D * L X.card := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast t.trans this
  have b' : (D : ℝ) * (surf X hX h5).non4.card ≤ 27 * (D * ((surf X hX h5).lowTris D).card) + 990 * (surf X hX h5).facets.card := by
    exact_mod_cast b
  have h3 : 3 * D * (L X.card : ℝ) ≤ ε / 54 * (X.card : ℝ) ^ 2 := by
    calc _ ≤ 3 * D * (ε / (162 * D) * (X.card : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h4 : 990 < ε * D := by rw [div_lt_iff₀ hε] at hD; linarith
  have h5' : (D : ℝ) * (surf X hX h5).non4.card ≤ D * (ε * (X.card : ℝ) ^ 2) := by
    have k1 : (D : ℝ) * ((surf X hX h5).lowTris D).card ≤ D * (ε / 54 * (X.card : ℝ) ^ 2) := by gcongr; exact t'.trans h3
    have k2 : 495 * (X.card : ℝ) ^ 2 ≤ ε * D / 2 * (X.card : ℝ) ^ 2 := by gcongr; linarith
    nlinarith
  exact le_of_mul_le_mul_left h5' d0
end Shapes.Eri
#print axioms Shapes.Eri.erickson
#print axioms Shapes.Eri.erickson_sets
#print axioms Shapes.Eri.erickson_explicit
#print axioms Shapes.Eri.edges_not_four
