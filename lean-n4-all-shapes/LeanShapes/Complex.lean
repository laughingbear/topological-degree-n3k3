import Mathlib

/-!
# Closed triangulated 3-dimensional surfaces, by combinatorial conditions
A surface is a finite list of tetrahedra (`facets`), each a set of four corners, such that every triangle of a
tetrahedron lies in exactly two tetrahedra.  Nothing else is built into the structure.
-/
open Finset

namespace Shapes

/-- A finite list of tetrahedra in which every triangle lies in exactly two tetrahedra. -/
structure Surface (α : Type*) [DecidableEq α] where
  facets : Finset (Finset α)
  card4 : ∀ t ∈ facets, t.card = 4
  two : ∀ t ∈ facets, ∀ s ⊆ t, s.card = 3 → (facets.filter fun u => s ⊆ u).card = 2

namespace Surface
variable {α : Type*} [DecidableEq α] (K : Surface α)

/-- the triangles -/
def tris : Finset (Finset α) := K.facets.biUnion fun t => t.powersetCard 3
/-- the edges -/
def edges : Finset (Finset α) := K.facets.biUnion fun t => t.powersetCard 2
/-- the corners -/
def verts : Finset α := K.facets.biUnion id
/-- `deg e`: the number of tetrahedra around the edge `e` -/
def deg (e : Finset α) : ℕ := (K.facets.filter fun t => e ⊆ t).card

variable {K}

lemma mem_tris {s : Finset α} : s ∈ K.tris ↔ ∃ t ∈ K.facets, s ⊆ t ∧ s.card = 3 := by
  simp [tris, mem_powersetCard]
lemma mem_edges {s : Finset α} : s ∈ K.edges ↔ ∃ t ∈ K.facets, s ⊆ t ∧ s.card = 2 := by
  simp [edges, mem_powersetCard]
lemma mem_verts {v : α} : v ∈ K.verts ↔ ∃ t ∈ K.facets, v ∈ t := by simp [verts]

lemma two' {s : Finset α} (hs : s ∈ K.tris) : (K.facets.filter fun u => s ⊆ u).card = 2 := by
  obtain ⟨t, ht, h1, h2⟩ := mem_tris.mp hs
  exact K.two t ht s h1 h2

lemma tris_card {s : Finset α} (hs : s ∈ K.tris) : s.card = 3 := (mem_tris.mp hs).choose_spec.2.2
lemma edges_card {s : Finset α} (hs : s ∈ K.edges) : s.card = 2 := (mem_edges.mp hs).choose_spec.2.2

/-- A tetrahedron with a marked edge: name the four corners. -/
lemma exists_corners {t e : Finset α} (ht : t.card = 4) (he : e ⊆ t) (h2 : e.card = 2) :
    ∃ x b y y', x ≠ b ∧ x ≠ y ∧ x ≠ y' ∧ b ≠ y ∧ b ≠ y' ∧ y ≠ y' ∧ e = {x, b} ∧ t = {x, b, y, y'} := by
  obtain ⟨x, b, hxb, rfl⟩ := card_eq_two.mp h2
  have : (t \ {x, b}).card = 2 := by rw [card_sdiff_of_subset he, ht, h2]
  obtain ⟨y, y', hyy, h⟩ := card_eq_two.mp this
  have hy : y ∈ t \ {x, b} := by rw [h]; simp
  have hy' : y' ∈ t \ {x, b} := by rw [h]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hy hy'
  refine ⟨x, b, y, y', hxb, Ne.symm hy.2.1, Ne.symm hy'.2.1, Ne.symm hy.2.2, Ne.symm hy'.2.2, hyy, rfl, ?_⟩
  rw [← union_sdiff_of_subset he, h]
  ext; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Every tetrahedron has six edges: the sum of `deg e` over the edges is `6F`. -/
lemma sum_deg : ∑ e ∈ K.edges, K.deg e = 6 * K.facets.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.edges) (t := K.facets)
    (fun e t => e ⊆ t)
  have b : ∀ t ∈ K.facets, (bipartiteBelow (fun e t => e ⊆ t) K.edges t).card = 6 := by
    intro t ht
    have : bipartiteBelow (fun e t => e ⊆ t) K.edges t = t.powersetCard 2 := by
      ext e
      simp only [bipartiteBelow, mem_filter, mem_powersetCard, mem_edges]
      exact ⟨fun h => ⟨h.2, h.1.choose_spec.2.2⟩, fun h => ⟨⟨t, ht, h.1, h.2⟩, h.1⟩⟩
    rw [this, card_powersetCard, K.card4 t ht]; rfl
  rw [sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- An edge of the surface lies in at least three tetrahedra. -/
lemma three_le_deg {e : Finset α} (he : e ∈ K.edges) : 3 ≤ K.deg e := by
  obtain ⟨t, ht, het, hc2⟩ := mem_edges.mp he
  obtain ⟨x, b, y, y', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := exists_corners (K.card4 t ht) het hc2
  have other : ∀ s ⊆ ({x, b, y, y'} : Finset α), s.card = 3 → ∃ u ∈ K.facets, s ⊆ u ∧ u ≠ {x, b, y, y'} := by
    intro s hs hc
    have h := K.two _ ht s hs hc
    obtain ⟨u, hu, hne⟩ := exists_mem_ne (by rw [h]; norm_num : 1 < (K.facets.filter fun u => s ⊆ u).card)
      {x, b, y, y'}
    exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2, hne⟩
  obtain ⟨u, hu, hsu, hu'⟩ := other {x, b, y} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h1, h2, h4, rfl⟩)
  obtain ⟨w, hw, hsw, hw'⟩ := other {x, b, y'} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h1, h3, h5, rfl⟩)
  have huw : u ≠ w := by
    intro e
    apply hu'
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hsu (by simp)
      · exact hsu (by simp)
      · exact hsu (by simp)
      · rw [e]; exact hsw (by simp)
    · rw [K.card4 u hu, K.card4 _ ht]
  have : ({{x, b, y, y'}, u, w} : Finset (Finset α)) ⊆ K.facets.filter fun t => {x, b} ⊆ t := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [mem_filter]
    rcases hv with rfl | rfl | rfl
    · exact ⟨ht, het⟩
    · exact ⟨hu, fun v hv => hsu (by simp at hv ⊢; tauto)⟩
    · exact ⟨hw, fun v hv => hsw (by simp at hv ⊢; tauto)⟩
  have := card_le_card this
  rwa [card_eq_three.mpr ⟨_, _, _, hu'.symm, hw'.symm, huw, rfl⟩] at this

end Surface
end Shapes
