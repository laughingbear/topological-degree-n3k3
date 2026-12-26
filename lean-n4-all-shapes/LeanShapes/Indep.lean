import LeanShapes.Sixth

/-!
# The degree of a vertex map does not depend on the counting point
-/
open Finset Filter Topology TwoPolygons

namespace Shapes
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

lemma Tot.gx {C : V5 → V4} {x u : V4} (T : Tot X C x u) : Surface.Gx (surf X hX h5) C x u := by
  have h : ∀ a b c d, ({a, b, c, d} : Finset V5) ∈ (surf X hX h5).facets → (a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X) ∧
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
    intro a b c d hf
    have hs := (mem_facets.mp hf).1
    exact ⟨⟨hs (by simp), hs (by simp), hs (by simp), hs (by simp)⟩, Surface.facet_ne hf⟩
  constructor <;> intro a b c d hf <;> obtain ⟨⟨m1, m2, m3, m4⟩, n1, n2, n3, n4, n5, n6⟩ := h a b c d hf
  · exact T.t4 a m1 b m2 c m3 d m4 n1 n2 n3 n4 n5 n6
  · exact T.tx a m1 b m2 c m3 n1 n2 n4
  · exact T.tz a m1 b m2 c m3 n1 n2 n4
  · exact T.txz a m1 b m2 n1

/-- **The signed count is the same at every counting point in general position**: `shapeDegree` is a number that belongs
to the vertex map alone. -/
theorem shapeDegree_indep {C : V5 → V4} {z z' : V4} (hC : General X C z) (hC' : General X C z') :
    shapeDegree X hX h5 C z = shapeDegree X hX h5 C z' := by
  classical
  rcases (surf X hX h5).facets.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · unfold shapeDegree Surface.degree; rw [h0]; rfl
  obtain ⟨w, _, hw⟩ := Surface.exists_enum ht
  have hf : IsFacet X {w 0, w 1, w 2, w 3} := by rw [hw]; exact mem_facets.mp ht
  let θ0 : PX X := ((fun a : X => C a), 0)
  have e0 : ∀ a ∈ X, mapOf θ0 a = C a := fun a ha => by rw [mapOf_mem _ ha]
  have hmem : ∀ f ∈ (surf X hX h5).flags, ∀ i, f i ∈ X := by
    intro f hf i
    have h := (mem_facets.mp (Surface.mem_flags.mp hf)).1
    apply h; fin_cases i <;> simp
  have ev : ∀ u, General X C u → ∀ᶠ θ in 𝓝 θ0, ∀ f ∈ (surf X hX h5).flags,
      cov (mapOf θ (f 0)) (mapOf θ (f 1)) (mapOf θ (f 2)) (mapOf θ (f 3)) u
        = cov (mapOf θ0 (f 0)) (mapOf θ0 (f 1)) (mapOf θ0 (f 2)) (mapOf θ0 (f 3)) u := by
    intro u hC
    rw [Filter.eventually_all_finset]
    intro f hf
    refine cov_stable' (an_mapOf _) (an_mapOf _) (an_mapOf _) (an_mapOf _) ?_
    rw [e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
    exact hC _ _ _ _ (mem_facets.mp (Surface.mem_flags.mp hf))
  have hOD := (OD_tot (X := X) (hC _ _ _ _ hf).h1).inter (OD_tot (X := X) (hC' _ _ _ _ hf).h1)
  obtain ⟨θ, ⟨T1, T2⟩, h1, h2⟩ :=
    ((mem_closure_iff_frequently.mp (hOD.2 θ0)).and_eventually ((ev z hC).and (ev z' hC'))).exists
  have same : ∀ u, (∀ f ∈ (surf X hX h5).flags,
      cov (mapOf θ (f 0)) (mapOf θ (f 1)) (mapOf θ (f 2)) (mapOf θ (f 3)) u
        = cov (mapOf θ0 (f 0)) (mapOf θ0 (f 1)) (mapOf θ0 (f 2)) (mapOf θ0 (f 3)) u) →
      shapeDegree X hX h5 (mapOf θ) u = shapeDegree X hX h5 C u := by
    intro u h
    have a := Surface.degree_flags (orient X hX h5) (mapOf θ) u
    have b := Surface.degree_flags (orient X hX h5) C u
    have c : ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) (mapOf θ) u f
        = ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) C u f := by
      refine sum_congr rfl fun f hf => ?_
      unfold Surface.Q
      rw [h f hf, e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
    rw [c, ← b] at a
    unfold shapeDegree
    linarith
  rw [← same z h1, ← same z' h2]
  exact Surface.degree_indep (orient X hX h5) (Tot.gx hX h5 T1) (Tot.gx hX h5 T2)

end Shapes
