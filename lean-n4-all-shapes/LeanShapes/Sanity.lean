import LeanShapes.Defs

/-!
# Checks that the definitions mean the right thing
* The points `(1, i, i², i³, i⁴)`, `i < n`, form a configuration for every `n` (the corners of the cyclic shape).
-/
open Finset Filter Topology

namespace Shapes

/-- The point `(1, i, i², i³, i⁴)`. -/
def mc (i : ℕ) : V5 := fun k => (i : ℝ) ^ (k : ℕ)

/-- The first `n` points of the moment curve. -/
noncomputable def cyc (n : ℕ) : Finset V5 := (range n).image mc

lemma mc_inj : Function.Injective mc := fun i j h => by
  have := congrFun h 1
  simpa [mc] using this

lemma mc_indep5 (S : Finset ℕ) (h : S.card = 5) : LinearIndepOn ℝ mc (S : Set ℕ) := by
  have e := S.orderIsoOfFin h
  have hd : (Matrix.vandermonde fun k : Fin 5 => ((e k : ℕ) : ℝ)).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have : (e a : ℕ) = e b := by simpa using hab
    exact e.injective (Subtype.ext this)
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hd
  have h2 : LinearIndependent ℝ fun k : Fin 5 => mc (e k) := h1
  exact (linearIndependent_equiv e.toEquiv).mp h2

/-- A linear function on 5-space read as a polynomial of degree 4. -/
def polyForm (c : Fin 5 → ℝ) : V5 →ₗ[ℝ] ℝ := ∑ k, c k • LinearMap.proj k

lemma polyForm_mc (c : Fin 5 → ℝ) (i : ℕ) :
    polyForm c (mc i) = c 0 + c 1 * i + c 2 * i ^ 2 + c 3 * i ^ 3 + c 4 * i ^ 4 := by
  simp [polyForm, mc, Fin.sum_univ_succ]; ring

theorem cyc_config (n : ℕ) : Config (cyc n) := by
  constructor
  · intro S hS h5
    obtain ⟨S', _, rfl⟩ := Finset.subset_image_iff.mp hS
    rw [card_image_of_injective _ mc_inj] at h5
    obtain ⟨S5, h1, h2⟩ := Infinite.exists_superset_card_eq S' 5 h5
    have := ((mc_indep5 S5 h2).mono (by exact_mod_cast h1 : (S' : Set ℕ) ⊆ S5)).id_image
    simpa using this
  · refine ⟨polyForm ![1, 0, 0, 0, 0], fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [polyForm_mc]; simp

theorem cyc_card (n : ℕ) : (cyc n).card = n := by
  rw [cyc, card_image_of_injective _ mc_inj, card_range]

end Shapes
