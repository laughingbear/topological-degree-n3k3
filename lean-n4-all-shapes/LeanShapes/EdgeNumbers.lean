import LeanShapes.Sixth

/-!
# The numbers in the degree bounds: edges, edge degrees, missing edges
`X` is the set of the vectors `(p, 1)` of the corners `p` of a convex 4-dimensional shape.  `IsFacet X t` says that `t` is
one of its tetrahedra, `EdgeOf X e` that the pair `e` lies in a tetrahedron.
The definitions below are the ones a human reader has to check.
-/
open Finset TwoPolygons

namespace Shapes

open Classical in
/-- the edges of the shape -/
noncomputable def shapeEdges (X : Finset V5) : Finset (Finset V5) := (X.powersetCard 2).filter fun e => EdgeOf X e

open Classical in
/-- `M`: the number of pairs of corners that are not edges -/
noncomputable def missing (X : Finset V5) : ℕ := ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card

open Classical in
/-- the DEGREE of an edge: the number of tetrahedra that contain it -/
noncomputable def edgeDeg (X e : Finset V5) : ℕ := ((X.powersetCard 4).filter fun t => IsFacet X t ∧ e ⊆ t).card

/-- `E3`: the number of edges of degree 3 -/
noncomputable def E3 (X : Finset V5) : ℕ := ((shapeEdges X).filter fun e => edgeDeg X e = 3).card
/-- `E4`: the number of edges of degree 4 -/
noncomputable def E4 (X : Finset V5) : ℕ := ((shapeEdges X).filter fun e => edgeDeg X e = 4).card
/-- `Odd`: the number of edges of odd degree -/
noncomputable def oddEdges (X : Finset V5) : ℕ := ((shapeEdges X).filter fun e => Odd (edgeDeg X e)).card

section
variable {X : Finset V5}

lemma mem_shapeEdges {e : Finset V5} : e ∈ shapeEdges X ↔ EdgeOf X e := by
  classical
  unfold shapeEdges
  rw [mem_filter, mem_powersetCard, and_iff_right_iff_imp]
  rintro ⟨t, ht, het, h2⟩
  exact ⟨het.trans ht.1, h2⟩

variable (hX : Config X) (h5 : 5 ≤ X.card)

lemma shapeEdges_eq : shapeEdges X = (surf X hX h5).edges := by
  ext e; rw [mem_shapeEdges, mem_edges_surf]

lemma edgeDeg_eq (e : Finset V5) : edgeDeg X e = (surf X hX h5).deg e := by
  classical
  unfold edgeDeg Surface.deg
  congr 1
  ext t
  rw [mem_filter, mem_filter, mem_facets, mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- Check: every pair of corners is an edge or missing. -/
lemma edges_add_missing (X : Finset V5) : (shapeEdges X).card + missing X = X.card.choose 2 := by
  classical
  rw [← card_powersetCard, ← card_filter_add_card_filter_not (s := X.powersetCard 2) (fun e => EdgeOf X e)]
  unfold shapeEdges missing; congr!

include hX h5 in
/-- Check: every edge has degree at least 3. -/
lemma three_le_edgeDeg {e : Finset V5} (he : e ∈ shapeEdges X) : 3 ≤ edgeDeg X e := by
  rw [edgeDeg_eq hX h5]; exact Surface.three_le_deg (by rwa [← shapeEdges_eq hX h5])

/-- Check: every tetrahedron has six edges, so the degrees sum to `6 F`. -/
lemma sum_edgeDeg : ∑ e ∈ shapeEdges X, edgeDeg X e = 6 * (surf X hX h5).facets.card := by
  rw [← Surface.sum_deg (K := surf X hX h5), shapeEdges_eq hX h5]
  exact sum_congr rfl fun e _ => edgeDeg_eq hX h5 e

/-- Check: `E3 ≤ Odd` and `E4 + Odd ≤ E`. -/
lemma E3_le_odd (X : Finset V5) : E3 X ≤ oddEdges X :=
  card_le_card fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h1, by rw [h2]; decide⟩

lemma E4_add_odd_le (X : Finset V5) : E4 X + oddEdges X ≤ (shapeEdges X).card := by
  classical
  have h := card_filter_add_card_filter_not (s := shapeEdges X) (fun e => Odd (edgeDeg X e))
  have : E4 X ≤ ((shapeEdges X).filter fun e => ¬ Odd (edgeDeg X e)).card :=
    card_le_card fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h1, by rw [h2]; decide⟩
  unfold oddEdges; omega

end
end Shapes
