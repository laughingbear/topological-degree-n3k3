import LeanShapes.Complex

/-!
# Ordered tetrahedra, and the corner on the other side of a triangle
A FLAG is an ordered tetrahedron, written as a function `Fin 4 → α`.
-/
open Finset

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-- reorder a set written out by its members -/
macro "reord" : tactic => `(tactic| (ext w; simp only [mem_insert, mem_singleton]; tauto))

lemma facet_ne {a b c d : α} (h : ({a, b, c, d} : Finset α) ∈ K.facets) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h4 := K.card4 _ h
  have key : ∀ x y z : α, ({a, b, c, d} : Finset α) ≠ {x, y, z} := fun x y z e => by
    rw [e] at h4; have := card_le_three (a := x) (b := y) (c := z); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact key a c d (by reord)
  · exact key a b d (by reord)
  · exact key a b c (by reord)
  · exact key a b d (by reord)
  · exact key a b c (by reord)
  · exact key a b c (by reord)

lemma facet_of_sub {u : Finset α} (hu : u ∈ K.facets) {x y z : α} (hc : ({x, y, z} : Finset α).card = 3)
    (hs : ({x, y, z} : Finset α) ⊆ u) : ∃ c, c ∉ ({x, y, z} : Finset α) ∧ u = {c, x, y, z} := by
  have : (u \ {x, y, z}).card = 1 := by rw [card_sdiff_of_subset hs, K.card4 u hu, hc]
  obtain ⟨c, h⟩ := card_eq_one.mp this
  have hcu : c ∈ u \ {x, y, z} := by rw [h]; simp
  refine ⟨c, (mem_sdiff.mp hcu).2, ?_⟩
  rw [← sdiff_union_of_subset hs, h]; rfl

/-- Across every triangle of a tetrahedron there is exactly one other corner. -/
lemma exists_opp {a x y z : α} (h : ({a, x, y, z} : Finset α) ∈ K.facets) :
    ∃ c, c ≠ a ∧ ({c, x, y, z} : Finset α) ∈ K.facets ∧ ∀ c', c' ≠ a → ({c', x, y, z} : Finset α) ∈ K.facets → c' = c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := facet_ne h
  have hs : ({x, y, z} : Finset α).card = 3 := card_eq_three.mpr ⟨_, _, _, h4, h5, h6, rfl⟩
  have h2' := K.two _ h {x, y, z} (subset_insert _ _) hs
  obtain ⟨p, q, hpq, hfil⟩ := card_eq_two.mp h2'
  have hm : ∀ u, (u ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ u) ↔ u = p ∨ u = q := fun u => by
    rw [← mem_filter, hfil]; simp
  -- the other tetrahedron
  obtain ⟨u, hu, hne, hall⟩ : ∃ u, (u ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ u) ∧ u ≠ {a, x, y, z} ∧
      ∀ w, (w ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ w) → w ≠ {a, x, y, z} → w = u := by
    rcases (hm _).mp ⟨h, subset_insert _ _⟩ with e | e
    · exact ⟨q, (hm q).mpr (Or.inr rfl), fun k => hpq (e.symm.trans k.symm), fun w hw hwn =>
        ((hm w).mp hw).resolve_left fun k => hwn (k.trans e.symm)⟩
    · exact ⟨p, (hm p).mpr (Or.inl rfl), fun k => hpq (k.trans e), fun w hw hwn =>
        ((hm w).mp hw).resolve_right fun k => hwn (k.trans e.symm)⟩
  obtain ⟨c, hc, rfl⟩ := facet_of_sub hu.1 hs hu.2
  refine ⟨c, fun e => hne (by rw [e]), hu.1, fun c' hc' hf => ?_⟩
  have := hall _ ⟨hf, subset_insert _ _⟩ (fun e => by
    have h7 : c' ∈ ({a, x, y, z} : Finset α) := e ▸ mem_insert_self _ _
    obtain ⟨k1, k2, k3, _⟩ := facet_ne hf
    simp only [mem_insert, mem_singleton] at h7
    tauto)
  have h7 : c' ∈ ({c, x, y, z} : Finset α) := this ▸ mem_insert_self _ _
  obtain ⟨k1, k2, k3, _⟩ := facet_ne hf
  simp only [mem_insert, mem_singleton] at h7
  tauto

open Classical in
/-- the corner opposite to `a` across the triangle `x y z` -/
noncomputable def opp (K : Surface α) (a x y z : α) : α :=
  if h : ({a, x, y, z} : Finset α) ∈ K.facets then (exists_opp h).choose else a

section
variable {a x y z : α} (h : ({a, x, y, z} : Finset α) ∈ K.facets)
include h
lemma opp_ne : K.opp a x y z ≠ a := by rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.1
lemma opp_facet : ({K.opp a x y z, x, y, z} : Finset α) ∈ K.facets := by
  rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.2.1
lemma opp_unique {c : α} (hc : c ≠ a) (hf : ({c, x, y, z} : Finset α) ∈ K.facets) : c = K.opp a x y z := by
  rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.2.2 c hc hf
lemma opp_opp : K.opp (K.opp a x y z) x y z = a := (opp_unique (opp_facet h) (opp_ne h).symm h).symm
end

/-- `f` is a flag: its four entries are the corners of a tetrahedron -/
def IsFlag (K : Surface α) (f : Fin 4 → α) : Prop := ({f 0, f 1, f 2, f 3} : Finset α) ∈ K.facets

lemma flag_ext {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

end Surface
end Shapes
