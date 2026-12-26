import BelowSixth.Final
open Finset TwoPolygons
#print axioms Shapes.P707.allEdgesBound
#print axioms Shapes.P707.localBound
#check @Shapes.P707.allEdgesBound
#check @Shapes.P707.localBound
set_option pp.fullNames true in
#print Shapes.P707.AllEdgesBound
set_option pp.numericTypes true in
set_option pp.coercions.types true in
#print Shapes.P707.AllEdgesBound
#print Shapes.P707.AllEdges
#print Shapes.EdgeOf
#print Shapes.IsFacet
#print Shapes.Config
#print Shapes.General
#print TwoPolygons.Reg
#print Shapes.shapeDegree
#print Shapes.Surface.degree
#print Shapes.Surface.Qset
#print Shapes.Surface.Q
#print TwoPolygons.cov
#print TwoPolygons.Covers
#print axioms Shapes.shapeDegree_indep

namespace B360
open Shapes Shapes.P707
/-- all corners of the cyclic shape are joined: (s-i)^2 (s-j)^2 -/
theorem cyc_allEdges {n : ℕ} (hn : 5 ≤ n) : AllEdges (cyc n) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have h5 : 5 ≤ (cyc n).card := by rw [cyc_card]; exact hn
  let a : ℝ := i
  let b : ℝ := j
  have hp : ∀ s : ℕ, polyForm ![a^2*b^2, -2*a*b*(a+b), (a+b)^2+2*a*b, -2*(a+b), 1] (mc s)
      = ((s:ℝ)-a)^2*((s:ℝ)-b)^2 := by intro s; rw [polyForm_mc]; simp; ring
  refine edge_of_form (cyc_config n) h5 ?_ (card_pair hxy)
    (y := polyForm ![a^2*b^2, -2*a*b*(a+b), (a+b)^2+2*a*b, -2*(a+b), 1]) ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [hp] <;> simp [a, b]
  · intro x hx hx'
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] at hx'
    rw [hp]
    have h1 : (s:ℝ) - a ≠ 0 := sub_ne_zero.mpr (by simp only [a]; exact_mod_cast hx'.1)
    have h2 : (s:ℝ) - b ≠ 0 := sub_ne_zero.mpr (by simp only [b]; exact_mod_cast hx'.2)
    positivity

/-- the theorem is not empty: for every n ≥ 6 all hypotheses hold for a shape with n corners and a map of degree
at least binom(⌊(n-1)/2⌋,2) ≥ 1 -/
theorem nonempty {n : ℕ} (hn : 6 ≤ n) : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4),
    X.card = n ∧ AllEdges X ∧ General X C z ∧ 1 ≤ shapeDegree X hX h5 C z ∧
    (((n - 1) / 2).choose 2 : ℤ) ≤ shapeDegree X hX h5 C z := by
  have h5 : 5 ≤ (cyc n).card := by rw [cyc_card]; omega
  refine ⟨cyc n, cyc_config n, h5, altMap, g4 n, cyc_card n, cyc_allEdges (by omega), cyc_general, ?_, cyc_degree h5⟩
  refine le_trans ?_ (cyc_degree h5)
  have : 0 < ((n - 1) / 2).choose 2 := Nat.choose_pos (by omega)
  exact_mod_cast this
#print axioms nonempty
end B360
