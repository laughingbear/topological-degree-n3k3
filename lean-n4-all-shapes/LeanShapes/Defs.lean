import Mathlib

/-!
# Convex shapes in 4-space as vectors in 5-space

A convex 4-dimensional shape with corners `p₁, …, pₙ` in ordinary 4-space is described here by the
vectors `(p₁, 1), …, (pₙ, 1)` in 5-space.  A triangle of the surface of the shape is then a triple of
these vectors on which some linear function vanishes while it is positive on all the others.
-/
open Finset Filter Topology

namespace Shapes

/-- Vectors in 5-space. -/
abbrev V5 := Fin 5 → ℝ

/-- A CONFIGURATION: a finite set of vectors in 5-space such that
* any at most five of them are linearly independent (general position),
* some linear function is positive on all of them (they lie in an open half-space). -/
structure Config (X : Finset V5) : Prop where
  indep : ∀ S ⊆ X, S.card ≤ 5 → LinearIndepOn ℝ id (S : Set V5)
  half : ∃ f : V5 →ₗ[ℝ] ℝ, ∀ x ∈ X, 0 < f x

/-- A FACE (triangle) of `X`: three vectors of `X` on which some linear function vanishes, while it is
positive on all other vectors of `X`. -/
def IsFace (X t : Finset V5) : Prop :=
  t ⊆ X ∧ t.card = 3 ∧ ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ t, y x = 0) ∧ ∀ x ∈ X, x ∉ t → 0 < y x

/-! ## Deleting points keeps configurations and faces -/

lemma Config.mono {X Y : Finset V5} (h : Config X) (hY : Y ⊆ X) : Config Y :=
  ⟨fun S hS => h.indep S (hS.trans hY), let ⟨f, hf⟩ := h.half; ⟨f, fun x hx => hf x (hY hx)⟩⟩

lemma IsFace.mono {X Y t : Finset V5} (h : IsFace X t) (hY : Y ⊆ X) (ht : t ⊆ Y) : IsFace Y t :=
  let ⟨_, h2, y, h3, h4⟩ := h
  ⟨ht, h2, y, h3, fun x hx => h4 x (hY hx)⟩

end Shapes
