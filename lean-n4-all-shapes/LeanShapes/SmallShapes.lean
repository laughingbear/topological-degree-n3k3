import LeanShapes.ClosedSurface2
import LeanShapes.RowO

/-!
# Shapes with 5 and 6 corners (7.3 of the text): the six bounds hold there, too
For 6 corners no list of shapes is needed: every edge has degree at least 3 and the degrees sum to `6F = 6(E - 6)`; this alone
gives enough edges of degree 3.
-/
open Finset TwoPolygons Function

namespace Shapes

/-- **Five vectors in 4-space**, with the bound for the constant (proof as for `five` in Pencil.lean): the signed number of
the five cones that contain `u` is 1, 0 or -1. -/
lemma five_abs {p0 p1 p2 p3 x u : V4} (h : D p0 p1 p2 p3 ≠ 0) (h0 : D x p1 p2 p3 ≠ 0) (h1 : D x p0 p2 p3 ≠ 0)
    (h2 : D x p0 p1 p3 ≠ 0) (h3 : D x p0 p1 p2 ≠ 0) (a0 : D u p1 p2 p3 ≠ 0) (a1 : D u p0 p2 p3 ≠ 0) (a2 : D u p0 p1 p3 ≠ 0)
    (a3 : D u p0 p1 p2 ≠ 0) (k01 : D x u p0 p1 ≠ 0) (k02 : D x u p0 p2 ≠ 0) (k03 : D x u p0 p3 ≠ 0) (k12 : D x u p1 p2 ≠ 0)
    (k13 : D x u p1 p3 ≠ 0) (k23 : D x u p2 p3 ≠ 0) :
    |cov p0 p1 p2 p3 u - cov x p1 p2 p3 u + cov x p0 p2 p3 u - cov x p0 p1 p3 u + cov x p0 p1 p2 u| ≤ 1 := by
  classical
  -- `Σ δ k p k = 0` for `p = (x, p0, p1, p2, p3)`
  set δ : Fin 5 → ℝ := ![- D p0 p1 p2 p3, D x p1 p2 p3, - D x p0 p2 p3, D x p0 p1 p3, - D x p0 p1 p2] with hδ
  obtain ⟨c0, c1, c2, c3, hu⟩ := exists_coef h u
  set c : Fin 5 → ℝ := ![0, c0, c1, c2, c3] with hc
  have rel : (0 : V4) = (- D p0 p1 p2 p3) • x + D x p1 p2 p3 • p0 + (- D x p0 p2 p3) • p1 + D x p0 p1 p3 • p2
      + (- D x p0 p1 p2) • p3 := by
    funext i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  have d0 : δ 0 ≠ 0 := neg_ne_zero.mpr h
  have d1 : δ 1 ≠ 0 := h0
  have d2 : δ 2 ≠ 0 := neg_ne_zero.mpr h1
  have d3 : δ 3 ≠ 0 := h2
  have d4 : δ 4 ≠ 0 := neg_ne_zero.mpr h3
  have rep : ∀ μ : ℝ, u = (c 0 - μ * δ 0) • x + (c 1 - μ * δ 1) • p0 + (c 2 - μ * δ 2) • p1 + (c 3 - μ * δ 3) • p2
      + (c 4 - μ * δ 4) • p3 := by
    intro μ
    have e : u = u - μ • (0 : V4) := by rw [smul_zero, sub_zero]
    rw [e, rel]; nth_rewrite 1 [hu]
    change _ = ((0 : ℝ) - μ * (- D p0 p1 p2 p3)) • x + (c0 - μ * D x p1 p2 p3) • p0 + (c1 - μ * (- D x p0 p2 p3)) • p1
      + (c2 - μ * D x p0 p1 p3) • p2 + (c3 - μ * (- D x p0 p1 p2)) • p3
    module
  have z : ∀ i, δ i ≠ 0 → c i - c i / δ i * δ i = 0 := fun i hi => by rw [div_mul_cancel₀ _ hi, sub_self]
  have r0 := rep (c 0 / δ 0)
  have r1 := rep (c 1 / δ 1)
  have r2 := rep (c 2 / δ 2)
  have r3 := rep (c 3 / δ 3)
  have r4 := rep (c 4 / δ 4)
  rw [z 0 d0, zero_smul, zero_add] at r0
  rw [z 1 d1, zero_smul, add_zero] at r1
  rw [z 2 d2, zero_smul, add_zero] at r2
  rw [z 3 d3, zero_smul, add_zero] at r3
  rw [z 4 d4, zero_smul, add_zero] at r4
  have sw : ∀ v a b, D v u a b ≠ 0 → D v a u b ≠ 0 ∧ D v a b u ≠ 0 := by
    intro v a b hh
    refine ⟨?_, ?_⟩
    · rw [show D v a u b = - D v u a b by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
    · rw [show D v a b u = D v u a b by simp only [D_eq]; ring]; exact hh
  have sw2 : ∀ a b e, D u a b e ≠ 0 → D a u b e ≠ 0 ∧ D a b u e ≠ 0 ∧ D a b e u ≠ 0 := by
    intro a b e hh
    refine ⟨?_, ?_, ?_⟩
    · rw [show D a u b e = - D u a b e by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
    · rw [show D a b u e = D u a b e by simp only [D_eq]; ring]; exact hh
    · rw [show D a b e u = - D u a b e by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
  have L : ∀ {x y w : ℝ}, x ≠ 0 → x = y * w → y ≠ 0 := fun hx e hy => hx (by rw [e, hy, zero_mul])
  have hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact L a0 (coef0 r0)
    · exact L (sw2 _ _ _ a1).1 (coef1 r0)
    · exact L (sw2 _ _ _ a2).2.1 (coef2 r0)
    · exact L (sw2 _ _ _ a3).2.2 (coef3 r0)
    · exact L a0 (coef0 r1)
    · exact L k23 (coef1 r1)
    · exact L (sw _ _ _ k13).1 (coef2 r1)
    · exact L (sw _ _ _ k12).2 (coef3 r1)
    · exact L a1 (coef0 r2)
    · exact L k23 (coef1 r2)
    · exact L (sw _ _ _ k03).1 (coef2 r2)
    · exact L (sw _ _ _ k02).2 (coef3 r2)
    · exact L a2 (coef0 r3)
    · exact L k13 (coef1 r3)
    · exact L (sw _ _ _ k03).1 (coef2 r3)
    · exact L (sw _ _ _ k01).2 (coef3 r3)
    · exact L a3 (coef0 r4)
    · exact L k12 (coef1 r4)
    · exact L (sw _ _ _ k02).1 (coef2 r4)
    · exact L (sw _ _ _ k01).2 (coef3 r4)
  have hδ0 : ∀ i, δ i ≠ 0 := by intro i; fin_cases i; exacts [d0, d1, d2, d3, d4]
  have key := pencil_count hδ0 hne
  have q0 : PC δ c 0 ↔ Covers p0 p1 p2 p3 u := by
    rw [covers_iff' h r0]; simp [PC, Fin.forall_fin_succ]
  have q1 : PC δ c 1 ↔ Covers x p1 p2 p3 u := by
    rw [covers_iff' h0 r1]; simp [PC, Fin.forall_fin_succ]
  have q2 : PC δ c 2 ↔ Covers x p0 p2 p3 u := by
    rw [covers_iff' h1 r2]; simp [PC, Fin.forall_fin_succ]
  have q3 : PC δ c 3 ↔ Covers x p0 p1 p3 u := by
    rw [covers_iff' h2 r3]; simp [PC, Fin.forall_fin_succ]
  have q4 : PC δ c 4 ↔ Covers x p0 p1 p2 u := by
    rw [covers_iff' h3 r4]; simp [PC, Fin.forall_fin_succ]
  rw [Fin.sum_univ_five] at key
  simp only [q0, q1, q2, q3, q4] at key
  have s0 : (SignType.sign (δ 0) : ℤ) = - (SignType.sign (D p0 p1 p2 p3) : ℤ) := sgn_neg _
  have s2 : (SignType.sign (δ 2) : ℤ) = - (SignType.sign (D x p0 p2 p3) : ℤ) := sgn_neg _
  have s4 : (SignType.sign (δ 4) : ℤ) = - (SignType.sign (D x p0 p1 p2) : ℤ) := sgn_neg _
  have s1 : (SignType.sign (δ 1) : ℤ) = (SignType.sign (D x p1 p2 p3) : ℤ) := rfl
  have s3 : (SignType.sign (δ 3) : ℤ) = (SignType.sign (D x p0 p1 p3) : ℤ) := rfl
  have e : ∀ a b c d : V4, cov a b c d u = (SignType.sign (D a b c d) : ℤ) * if Covers a b c d u then 1 else 0 := by
    intro a b c d; unfold cov; split_ifs <;> simp
  rw [s0, s1, s2, s3, s4] at key
  have t : cov p0 p1 p2 p3 u - cov x p1 p2 p3 u + cov x p0 p2 p3 u - cov x p0 p1 p3 u + cov x p0 p1 p2 u = - kap δ := by
    rw [← key, e, e, e, e, e]; ring
  rw [t, abs_neg]
  unfold kap
  split_ifs <;> norm_num

/-! ## 5 corners -/

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

include hX in
/-- the simplex: every four of its five corners form a tetrahedron -/
lemma simplex_facet (hc : X.card = 5) {t : Finset V5} (ht : t ⊆ X) (h4 : t.card = 4) : IsFacet X t := by
  classical
  obtain ⟨y, hy⟩ := hX.exists_form (Subset.refl X) hc.le fun x => if x ∈ t then 0 else 1
  refine ⟨ht, h4, y, fun x hx => ?_, fun x hx hxt => ?_⟩
  · rw [hy x (ht hx), ite_eq_left hx]
  · rw [hy x hx, ite_eq_right hxt]; norm_num

set_option maxRecDepth 20000 in
lemma D5_perm (y : Fin 5 → V5) :
    D5 ![y 1, y 2, y 3, y 4, y 0] = D5 y ∧ D5 ![y 0, y 2, y 3, y 4, y 1] = - D5 y ∧ D5 ![y 0, y 1, y 3, y 4, y 2] = D5 y ∧
    D5 ![y 0, y 1, y 2, y 4, y 3] = - D5 y ∧ D5 ![y 0, y 1, y 2, y 3, y 4] = D5 y := by
  have s3 := D5_swap y (show (3 : Fin 5) ≠ 4 by decide)
  have e3 : y ∘ Equiv.swap 3 4 = ![y 0, y 1, y 2, y 4, y 3] := by funext i; fin_cases i <;> rfl
  rw [e3] at s3
  have s2 := D5_swap ![y 0, y 1, y 2, y 4, y 3] (show (2 : Fin 5) ≠ 4 by decide)
  have e2 : ![y 0, y 1, y 2, y 4, y 3] ∘ Equiv.swap 2 4 = ![y 0, y 1, y 3, y 4, y 2] := by funext i; fin_cases i <;> rfl
  rw [e2, s3, neg_neg] at s2
  have s1 := D5_swap ![y 0, y 1, y 3, y 4, y 2] (show (1 : Fin 5) ≠ 4 by decide)
  have e1 : ![y 0, y 1, y 3, y 4, y 2] ∘ Equiv.swap 1 4 = ![y 0, y 2, y 3, y 4, y 1] := by funext i; fin_cases i <;> rfl
  rw [e1, s2] at s1
  have s0 := D5_swap ![y 0, y 2, y 3, y 4, y 1] (show (0 : Fin 5) ≠ 4 by decide)
  have e0 : ![y 0, y 2, y 3, y 4, y 1] ∘ Equiv.swap 0 4 = ![y 1, y 2, y 3, y 4, y 0] := by funext i; fin_cases i <;> rfl
  rw [e0, s1, neg_neg] at s0
  have s4 : ![y 0, y 1, y 2, y 3, y 4] = y := by funext i; fin_cases i <;> rfl
  exact ⟨s0, s1, s2, s3, by rw [s4]⟩

/-- in the last place only the vector that is not among the first four counts -/
lemma D5_last (a b c d e : V5) : D5 ![a, b, c, d, a + b + c + d + e] = D5 ![a, b, c, d, e] := by
  have h := (D5lin a b c d).map_add (a + b + c + d) e
  have h1 := (D5lin a b c d).map_add (a + b + c) d
  have h2 := (D5lin a b c d).map_add (a + b) c
  have h3 := (D5lin a b c d).map_add a b
  simp only [D5lin_apply] at h h1 h2 h3
  have za : D5 ![a, b, c, d, a] = 0 := D5.map_eq_zero_of_eq _ (i := 0) (j := 4) rfl (by decide)
  have zb : D5 ![a, b, c, d, b] = 0 := D5.map_eq_zero_of_eq _ (i := 1) (j := 4) rfl (by decide)
  have zc : D5 ![a, b, c, d, c] = 0 := D5.map_eq_zero_of_eq _ (i := 2) (j := 4) rfl (by decide)
  have zd : D5 ![a, b, c, d, d] = 0 := D5.map_eq_zero_of_eq _ (i := 3) (j := 4) rfl (by decide)
  rw [h, h1, h2, h3, za, zb, zc, zd]; ring

set_option maxRecDepth 20000 in
/-- **5 corners**: the degree is 1, 0 or -1. -/
theorem simplex_degree (hc : X.card = 5) {C : V5 → V4} {z : V4} (hC : General X C z) :
    |shapeDegree X hX h5 C z| ≤ 1 := by
  classical
  let e := (X.equivFinOfCardEq hc).symm
  let y : Fin 5 → V5 := fun i => (e i : V5)
  have yi : Injective y := fun i j h => e.injective (Subtype.ext h)
  have yX : univ.image y = X := by
    ext x; rw [mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp [y]⟩
  have ysum : ∑ x ∈ X, x = y 0 + y 1 + y 2 + y 3 + y 4 := by
    rw [← yX, sum_image fun i _ j _ h => yi h, Fin.sum_univ_five]
  -- the five tetrahedra
  have fac : ∀ i j k l : Fin 5, ({i, j, k, l} : Finset (Fin 5)).card = 4 → IsFacet X {y i, y j, y k, y l} := by
    intro i j k l h
    have e1 : ({y i, y j, y k, y l} : Finset V5) = ({i, j, k, l} : Finset (Fin 5)).image y := by simp [image_insert]
    rw [e1]
    refine simplex_facet hX hc ?_ (by rw [card_image_of_injective _ yi, h])
    rw [← yX]; exact image_subset_image (subset_univ _)
  have R : ∀ i j k l : Fin 5, ({i, j, k, l} : Finset (Fin 5)).card = 4 → Reg (C (y i)) (C (y j)) (C (y k)) (C (y l)) z :=
    fun i j k l h => hC _ _ _ _ (fac i j k l h)
  have F : (surf X hX h5).facets = {{y 1, y 2, y 3, y 4}, {y 0, y 2, y 3, y 4}, {y 0, y 1, y 3, y 4}, {y 0, y 1, y 2, y 4},
      {y 0, y 1, y 2, y 3}} := by
    ext t
    rw [mem_facets]
    simp only [mem_insert, mem_singleton]
    constructor
    · intro ht
      have : (X \ t).card = 1 := by rw [card_sdiff_of_subset ht.1, ht.2.1, hc]
      obtain ⟨x, hx⟩ := card_eq_one.mp this
      have hx' : x ∈ X \ t := by rw [hx]; simp
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx'
      have ht' : t = X.erase x := by
        refine eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨fun h => hx2 (h ▸ hw), ht.1 hw⟩) ?_
        rw [card_erase_of_mem hx1, hc, ht.2.1]
      rw [← yX] at hx1
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
      have e2 : t = (univ.erase i).image y := by rw [ht', ← yX, image_erase yi]
      rw [e2]
      have cases5 : ∀ i : Fin 5, univ.erase i = {1, 2, 3, 4} ∨ univ.erase i = {0, 2, 3, 4} ∨ univ.erase i = {0, 1, 3, 4} ∨
          univ.erase i = {0, 1, 2, 4} ∨ univ.erase i = {0, 1, 2, 3} := by decide
      rcases cases5 i with h | h | h | h | h <;> rw [h] <;> simp [image_insert]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact fac 1 2 3 4 (by decide)
      · exact fac 0 2 3 4 (by decide)
      · exact fac 0 1 3 4 (by decide)
      · exact fac 0 1 2 4 (by decide)
      · exact fac 0 1 2 3 (by decide)
  have ne : ∀ s t : Finset (Fin 5), s ≠ t → s.image y ≠ t.image y := fun s t h h' => h (image_injective yi h')
  have im : ∀ i j k l : Fin 5, ({y i, y j, y k, y l} : Finset V5) = ({i, j, k, l} : Finset (Fin 5)).image y := fun i j k l => by
    simp [image_insert]
  have inj4 : ∀ i j k l : Fin 5, ({i, j, k, l} : Finset (Fin 5)).card = 4 → Injective ![y i, y j, y k, y l] := by
    intro i j k l h
    have hf : (surf X hX h5).IsFlag ![y i, y j, y k, y l] := mem_facets.mpr (fac i j k l h)
    exact hf.inj
  set o := orient X hX h5 with ho
  have q : ∀ i j k l : Fin 5, ({i, j, k, l} : Finset (Fin 5)).card = 4 →
      Surface.Qset o C z {y i, y j, y k, y l} = o.sgn (y i) (y j) (y k) (y l) * cov (C (y i)) (C (y j)) (C (y k)) (C (y l)) z :=
    fun i j k l h => Surface.Qset_eq (o := o) (C := C) (z := z) (inj4 i j k l h)
  obtain ⟨p0, p1, p2, p3, p4⟩ := D5_perm y
  have sg0 : o.sgn (y 1) (y 2) (y 3) (y 4) = (SignType.sign (D5 y) : ℤ) := by
    rw [ho, orient_val, ysum, show y 0 + y 1 + y 2 + y 3 + y 4 = y 1 + y 2 + y 3 + y 4 + y 0 by abel, D5_last, p0]
  have sg1 : o.sgn (y 0) (y 2) (y 3) (y 4) = - (SignType.sign (D5 y) : ℤ) := by
    rw [ho, orient_val, ysum, show y 0 + y 1 + y 2 + y 3 + y 4 = y 0 + y 2 + y 3 + y 4 + y 1 by abel, D5_last, p1, sgn_neg]
  have sg2 : o.sgn (y 0) (y 1) (y 3) (y 4) = (SignType.sign (D5 y) : ℤ) := by
    rw [ho, orient_val, ysum, show y 0 + y 1 + y 2 + y 3 + y 4 = y 0 + y 1 + y 3 + y 4 + y 2 by abel, D5_last, p2]
  have sg3 : o.sgn (y 0) (y 1) (y 2) (y 4) = - (SignType.sign (D5 y) : ℤ) := by
    rw [ho, orient_val, ysum, show y 0 + y 1 + y 2 + y 3 + y 4 = y 0 + y 1 + y 2 + y 4 + y 3 by abel, D5_last, p3, sgn_neg]
  have sg4 : o.sgn (y 0) (y 1) (y 2) (y 3) = (SignType.sign (D5 y) : ℤ) := by
    rw [ho, orient_val, ysum, D5_last, p4]
  have dd : shapeDegree X hX h5 C z = (SignType.sign (D5 y) : ℤ) *
      (cov (C (y 1)) (C (y 2)) (C (y 3)) (C (y 4)) z - cov (C (y 0)) (C (y 2)) (C (y 3)) (C (y 4)) z
        + cov (C (y 0)) (C (y 1)) (C (y 3)) (C (y 4)) z - cov (C (y 0)) (C (y 1)) (C (y 2)) (C (y 4)) z
        + cov (C (y 0)) (C (y 1)) (C (y 2)) (C (y 3)) z) := by
    unfold shapeDegree Surface.degree
    rw [F, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton, q 1 2 3 4 (by decide), q 0 2 3 4 (by decide),
      q 0 1 3 4 (by decide), q 0 1 2 4 (by decide), q 0 1 2 3 (by decide), sg0, sg1, sg2, sg3, sg4]
    · ring
    all_goals
      simp only [im, mem_insert, mem_singleton, not_or]
      first
        | exact ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩
        | exact ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩
        | exact ⟨ne _ _ (by decide), ne _ _ (by decide)⟩
        | exact ne _ _ (by decide)
  have f := five_abs (R 1 2 3 4 (by decide)).h0 (R 0 2 3 4 (by decide)).h0 (R 0 1 3 4 (by decide)).h0
    (R 0 1 2 4 (by decide)).h0 (R 0 1 2 3 (by decide)).h0 (R 0 2 3 4 (by decide)).h1 (R 0 1 3 4 (by decide)).h1
    (R 0 1 2 4 (by decide)).h1 (R 0 1 2 3 (by decide)).h1 (R 0 3 1 2 (by decide)).h2 (R 0 2 1 3 (by decide)).h2
    (R 0 2 1 4 (by decide)).h2 (R 0 1 2 3 (by decide)).h2 (R 0 1 2 4 (by decide)).h2 (R 0 1 3 4 (by decide)).h2
  rw [dd, abs_mul]
  have s1 : |(SignType.sign (D5 y) : ℤ)| ≤ 1 := by
    rcases SignType.sign (D5 y) with _ | _ | _ <;> decide
  calc _ ≤ 1 * 1 := mul_le_mul s1 f (abs_nonneg _) (by norm_num)
    _ = 1 := one_mul 1

/-! ## Counting -/

/-- every edge that is not of degree 3 adds at least 1: `4E ≤ 6F + E3`, with `F = E - V` -/
lemma E3_ge (hall : (surf X hX h5).verts = X) : 6 * X.card ≤ 2 * (shapeEdges X).card + E3 X := by
  classical
  have h1 := sum_edgeDeg hX h5
  have h2 := euler hX h5
  rw [hall, ← shapeEdges_eq] at h2
  have h3 : ∑ e ∈ shapeEdges X, 4 ≤ ∑ e ∈ shapeEdges X, (edgeDeg X e + if edgeDeg X e = 3 then 1 else 0) :=
    sum_le_sum fun e he => by have := three_le_edgeDeg hX h5 he; split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, h1] at h3
  change _ ≤ _ + E3 X at h3
  omega

lemma E3_add_E4_le (X : Finset V5) : E3 X + E4 X ≤ (shapeEdges X).card := by
  classical
  unfold E3 E4
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [disjoint_left]; intro e h1 h2
    have a := (mem_filter.mp h1).2
    have b := (mem_filter.mp h2).2
    omega

/-- `I ≤ 4M` for 6 corners -/
lemma Inew_le_four (hX : Config X) (h6 : 6 ≤ X.card) : Inew X ≤ 4 * missing X := by
  classical
  have h := sum_missing hX h6
  unfold Inew newE missing
  convert h

/-- the six bounds of Theorem 1 -/
def SixBoundsFor (X : Finset V5) (d : ℤ) : Prop :=
  12 * |d| ≤ 2 * (X.card : ℤ) ^ 2 - 7 * X.card - missing X ∧
  64 * |d| ≤ 9 * (X.card : ℤ) ^ 2 - 39 * X.card + 18 * missing X + 10 * E3 X ∧
  64 * |d| ≤ 9 * (X.card : ℤ) ^ 2 - 39 * X.card + 18 * missing X + 5 * oddEdges X ∧
  32 * |d| ≤ 5 * (X.card : ℤ) ^ 2 - 19 * X.card - 4 * missing X + oddEdges X ∧
  144 * |d| ≤ 24 * (X.card : ℤ) ^ 2 - 84 * X.card - 12 * missing X - 5 * E4 X ∧
  192 * |d| ≤ 32 * (X.card : ℤ) ^ 2 - 112 * X.card + 14 * missing X - 10 * E4 X

/-- **Theorem 1 of the text, complete, for all shapes with at least 5 corners.** -/
theorem theorem_1 (hall : (surf X hX h5).verts = X) {C : V5 → V4} {z : V4} (hC : General X C z) :
    SixBoundsFor X (shapeDegree X hX h5 C z) := by
  have a1 := E3_ge hX h5 hall
  have a2 := E3_add_E4_le X
  have a3 := E3_le_odd X
  have a4 := edges_add_missing X
  rcases Nat.lt_or_ge X.card 7 with h | h7
  swap
  · exact ⟨bound_1 hX h5 h7 hall hC, bound_2 hX h5 h7 hall hC, bound_3 hX h5 h7 hall hC, bound_4 hX h5 h7 hall hC,
      bound_5 hX h5 h7 hall hC, bound_6 hX h5 h7 hall hC⟩
  rcases Nat.lt_or_ge X.card 6 with h | h6
  · have hc : X.card = 5 := by omega
    have d := simplex_degree hX h5 hc hC
    have c5 : Nat.choose 5 2 = 10 := rfl
    rw [hc, c5] at a4
    rw [hc] at a1
    unfold SixBoundsFor
    rw [hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega
  have hc : X.card = 6 := by omega
  have c6 : Nat.choose 6 2 = 15 := rfl
  have hI := Inew_le_four hX h6
  rcases Nat.eq_zero_or_pos (missing X) with hM | hM
  · -- no new edges: the general proof works
    rw [hM, mul_zero, Nat.le_zero] at hI
    have b := two_edges X
    have go : ∀ (k : ℕ) (B : ℤ), (∀ (C : V5 → V4) (x z : V4), Tot X C x z → k * shapeDegree X hX h5 C z ≤ B) →
        k * |shapeDegree X hX h5 C z| ≤ B := fun k B h => abs_bound hX h5 hall h hC
    have n0 : ∀ C, (0 : ℤ) ≤ Surface.negF (orient X hX h5) C := fun C => Nat.cast_nonneg _
    have hI' : (Inew X : ℤ) = 0 := by exact_mod_cast hI
    have hM' : (missing X : ℤ) = 0 := by exact_mod_cast hM
    refine ⟨go 12 _ fun C x z T => ?_, go 64 _ fun C x z T => ?_, go 64 _ fun C x z T => ?_, go 32 _ fun C x z T => ?_,
      go 144 _ fun C x z T => ?_, go 192 _ fun C x z T => ?_⟩
    · have := rowS hX h5 h6 hall T; have := n0 C; push_cast; linarith
    · have := rowS hX h5 h6 hall T; have := rowT hX h5 h6 hall T; push_cast; linarith
    · have := rowS hX h5 h6 hall T; have := rowZ hX h5 h6 hall T; push_cast; linarith
    · have := rowS hX h5 h6 hall T; have := rowO hX h5 h6 hall T; push_cast; linarith
    · have := rowS hX h5 h6 hall T; have := rowFa hX h5 h6 hall T; push_cast; linarith
    · have := rowS hX h5 h6 hall T; have := rowFb hX h5 h6 hall T; push_cast; linarith
  · -- the degree is at most 2
    have d : 12 * |shapeDegree X hX h5 C z| ≤ 30 := by
      have := twelve_degree_le hX h5 h6 hall hC
      rw [hc] at this; push_cast at this; linarith
    rw [hc, c6] at a4
    rw [hc] at a1
    unfold SixBoundsFor
    rw [hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

end
end Shapes
