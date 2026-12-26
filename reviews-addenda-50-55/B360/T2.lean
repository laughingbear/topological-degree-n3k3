import BelowSixth.Final
/- The statement again, for corners in ORDINARY 4-space, in words of mathlib only as far as the hypotheses go. -/
open Finset TwoPolygons Shapes Shapes.P707
set_option maxRecDepth 100000
namespace B360
abbrev R4 := Fin 4 → ℝ
def lift (p : R4) : V5 := ![p 0, p 1, p 2, p 3, 1]
lemma lift_inj : Function.Injective lift := fun p q h => by
  funext i; fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
noncomputable def lf (g : R4 →ₗ[ℝ] ℝ) (c : ℝ) : V5 →ₗ[ℝ] ℝ where
  toFun x := g ![x 0, x 1, x 2, x 3] + c * x 4
  map_add' x y := by
    have : (![(x+y) 0, (x+y) 1, (x+y) 2, (x+y) 3] : R4) = ![x 0, x 1, x 2, x 3] + ![y 0, y 1, y 2, y 3] := by
      funext i; fin_cases i <;> rfl
    rw [this, map_add]; simp only [Pi.add_apply]; ring
  map_smul' r x := by
    have : (![(r•x) 0, (r•x) 1, (r•x) 2, (r•x) 3] : R4) = r • ![x 0, x 1, x 2, x 3] := by
      funext i; fin_cases i <;> rfl
    rw [this, map_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
lemma lf_lift (g : R4 →ₗ[ℝ] ℝ) (c : ℝ) (p : R4) : lf g c (lift p) = g p + c := by
  change g ![p 0, p 1, p 2, p 3] + c * 1 = _
  have : (![p 0, p 1, p 2, p 3] : R4) = p := by funext i; fin_cases i <;> rfl
  rw [this, mul_one]

open Classical in
lemma config_of {P : Finset R4} (hP : ∀ S ⊆ P, S.card ≤ 5 → AffineIndependent ℝ (fun p : S => (p : R4))) :
    Config (P.image lift) := by
  constructor
  · intro S hS h5
    obtain ⟨S', h1, rfl⟩ := Finset.subset_image_iff.mp hS
    rw [card_image_of_injective _ lift_inj] at h5
    have ai := hP S' h1 h5
    have li : LinearIndependent ℝ (fun p : S' => lift (p : R4)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have ai' := (affineIndependent_iff (k := ℝ)).mp ai univ g ?_ ?_
      · exact fun i => ai' i (mem_univ _)
      · have := congrFun hg 4
        simpa [Finset.sum_apply, lift] using this
      · funext k
        fin_cases k
        · have := congrFun hg 0; simpa [Finset.sum_apply, lift] using this
        · have := congrFun hg 1; simpa [Finset.sum_apply, lift] using this
        · have := congrFun hg 2; simpa [Finset.sum_apply, lift] using this
        · have := congrFun hg 3; simpa [Finset.sum_apply, lift] using this
    have := li.linearIndepOn_id
    refine this.mono fun x hx => ?_
    rw [coe_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨⟨p, hp⟩, rfl⟩
  · refine ⟨lf 0 1, fun x hx => ?_⟩
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    rw [lf_lift]; simp

open Classical in
/-- P : at least six points of 4-space, no five on a hyperplane; every two are joined by an edge of the convex hull
(a hyperplane touches exactly at these two). -/
theorem in_four_space (P : Finset R4) (h6 : 6 ≤ P.card)
    (hP : ∀ S ⊆ P, S.card ≤ 5 → AffineIndependent ℝ (fun p : S => (p : R4)))
    (hE : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∃ (g : R4 →ₗ[ℝ] ℝ) (c : ℝ), g a + c = 0 ∧ g b + c = 0 ∧ ∀ p ∈ P, p ≠ a → p ≠ b → 0 < g p + c)
    (C : V5 → V4) (z : V4) (hC : General (P.image lift) C z) :
    ∃ (hX : Config (P.image lift)) (h5 : 5 ≤ (P.image lift).card),
      (|shapeDegree (P.image lift) hX h5 C z| : ℝ) ≤ (1 / 6 - 22 / 10 ^ 15) * (P.card : ℝ) ^ 2 := by
  have cX := config_of hP
  have cc : (P.image lift).card = P.card := card_image_of_injective _ lift_inj
  have h5 : 5 ≤ (P.image lift).card := by omega
  refine ⟨cX, h5, ?_⟩
  rw [← cc]
  refine allEdgesBound _ cX h5 C z (by omega) ?_ hC
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨g, c, h1, h2, h3⟩ := hE a ha b hb (fun h => hxy (by rw [h]))
  refine edge_of_form cX h5 ?_ (card_pair hxy) (y := lf g c) ?_ ?_
  · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  · intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> rw [lf_lift] <;> assumption
  · intro w hw hw'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    simp only [mem_insert, mem_singleton, lift_inj.eq_iff, not_or] at hw'
    rw [lf_lift]; exact h3 p hp hw'.1 hw'.2

open Classical in
/-- the degree written out: 24 times the degree is the sum over all ordered facets of
sign det5(a,b,c,d,w) * sign det4(Ca,Cb,Cc,Cd) * [z in the open cone]. -/
example (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4) (a b c d : V5)
    (h : ({a, b, c, d} : Finset V5) ∈ (surf X hX h5).facets) :
    Surface.Qset (orient X hX h5) C z {a, b, c, d}
     = (SignType.sign (Matrix.det (Matrix.of ![a, b, c, d, ∑ x ∈ X, x])) : ℤ) *
       (if Covers (C a) (C b) (C c) (C d) z then (SignType.sign (Matrix.det (Matrix.of ![C a, C b, C c, C d])) : ℤ) else 0) := by
  have inj : Function.Injective ![a, b, c, d] := by
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Surface.facet_ne h
    intro i j e
    fin_cases i <;> fin_cases j <;> simp at e <;>
      first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)
  have := Surface.Qset_eq (o := orient X hX h5) (C := C) (z := z) inj
  refine Eq.trans this ?_
  have e : D (C a) (C b) (C c) (C d) = Matrix.det (Matrix.of ![C a, C b, C c, C d]) := by
    unfold D; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← e]
  have q : (orient X hX h5).sgn a b c d = (SignType.sign (Matrix.det (Matrix.of ![a, b, c, d, ∑ x ∈ X, x])) : ℤ) := by
    rw [← detRow_eq]; exact orient_sgn X hX h5 a b c d
  rw [← q]
  change (orient X hX h5).sgn a b c d * cov (C a) (C b) (C c) (C d) z = _
  unfold cov
  by_cases k : Covers (C a) (C b) (C c) (C d) z
  · rw [ite_eq_left k]
  · rw [ite_eq_right k]
end B360
#print axioms B360.in_four_space
