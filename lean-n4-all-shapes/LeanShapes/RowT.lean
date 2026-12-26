import LeanShapes.Bounds

/-!
# The inequality (T): edges of degree 3
If three tetrahedra `v u a b`, `v u b c`, `v u c a` of a convex shape exist, they are all tetrahedra at the edge `v u`, so
this edge has degree 3.
Shorter than the text: for every hole tetrahedron `2 c(T) ≤ (positive inner triangles) + (corners at which no inner
triangle meets)`, and the positive inner triangles are as many as the negative ones.
-/
open Finset TwoPolygons Function

namespace Shapes

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

include hX h5 in
/-- Three tetrahedra that close up around the edge `v u`: every tetrahedron at `v u` has its corners among the five. -/
lemma closes_up {v u a b c : V5} (hW : ({v, u, a, b, c} : Finset V5).card = 5)
    (h1 : IsFacet X {v, u, b, c}) (h2 : IsFacet X {v, u, a, c}) (h3 : IsFacet X {v, u, a, b})
    {t : Finset V5} (ht : IsFacet X t) (hvt : v ∈ t) (hut : u ∈ t) : t ⊆ {v, u, a, b, c} := by
  classical
  intro x hx
  by_contra hxW
  have hWX : ({v, u, a, b, c} : Finset V5) ⊆ X := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [h1.1 (by simp), h1.1 (by simp), h2.1 (by simp), h1.1 (by simp), h1.1 (by simp)]
  have hxX := ht.1 hx
  have hd : a ∉ ({v, u, b, c} : Finset V5) ∧ b ∉ ({v, u, a, c} : Finset V5) ∧ c ∉ ({v, u, a, b} : Finset V5) := by
    have e1 : ({v, u, a, b, c} : Finset V5) = insert a {v, u, b, c} := by reord
    have e2 : ({v, u, a, b, c} : Finset V5) = insert b {v, u, a, c} := by reord
    have e3 : ({v, u, a, b, c} : Finset V5) = insert c {v, u, a, b} := by reord
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [e1, insert_eq_of_mem h, h1.2.1] at hW; omega
    · rw [e2, insert_eq_of_mem h, h2.2.1] at hW; omega
    · rw [e3, insert_eq_of_mem h, h3.2.1] at hW; omega
  simp only [mem_insert, mem_singleton, not_or] at hxW
  obtain ⟨x1, x2, x3, x4, x5⟩ := hxW
  obtain ⟨_, _, y1, z1, p1⟩ := h1
  obtain ⟨_, _, y2, z2, p2⟩ := h2
  obtain ⟨_, _, y3, z3, p3⟩ := h3
  obtain ⟨htX, ht4, y, zy, py⟩ := ht
  have a1 := p1 a (hWX (by simp)) hd.1
  have b2 := p2 b (hWX (by simp)) hd.2.1
  have c3 := p3 c (hWX (by simp)) hd.2.2
  have q1 := p1 x hxX (by simp [x1, x2, x4, x5])
  have q2 := p2 x hxX (by simp [x1, x2, x3, x5])
  have q3 := p3 x hxX (by simp [x1, x2, x3, x4])
  have nn : ∀ w ∈ X, 0 ≤ y w := fun w hw => by
    by_cases h : w ∈ t
    · exact (zy w h).ge
    · exact (py w hw h).le
  have ya := nn a (hWX (by simp))
  have yb := nn b (hWX (by simp))
  have yc := nn c (hWX (by simp))
  have h0 := hX.form_ext hWX hW (y := y - (y a / y1 a) • y1 - (y b / y2 b) • y2 - (y c / y3 c) • y3) (by
    intro w hw
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h | h | h | h | h <;> rw [h]
    · rw [zy v hvt, z1 v (by simp), z2 v (by simp), z3 v (by simp)]; ring
    · rw [zy u hut, z1 u (by simp), z2 u (by simp), z3 u (by simp)]; ring
    · rw [z2 a (by simp), z3 a (by simp), div_mul_cancel₀ _ a1.ne']; ring
    · rw [z1 b (by simp), z3 b (by simp), div_mul_cancel₀ _ b2.ne']; ring
    · rw [z1 c (by simp), z2 c (by simp), div_mul_cancel₀ _ c3.ne']; ring)
  have ev := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x) h0
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, zy x hx] at ev
  have r1 := mul_nonneg (div_nonneg ya a1.le) q1.le
  have r2 := mul_nonneg (div_nonneg yb b2.le) q2.le
  have r3 := mul_nonneg (div_nonneg yc c3.le) q3.le
  have s1 : y a / y1 a = 0 := (mul_eq_zero.mp (by linarith : y a / y1 a * y1 x = 0)).resolve_right q1.ne'
  have s2 : y b / y2 b = 0 := (mul_eq_zero.mp (by linarith : y b / y2 b * y2 x = 0)).resolve_right q2.ne'
  have s3 : y c / y3 c = 0 := (mul_eq_zero.mp (by linarith : y c / y3 c * y3 x = 0)).resolve_right q3.ne'
  rw [s1, s2, s3] at h0
  simp only [zero_smul, sub_zero] at h0
  obtain ⟨p, hp⟩ : (X \ t).Nonempty := by rw [← card_pos, card_sdiff_of_subset htX]; omega
  obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
  have := py p hp1 hp2
  rw [h0] at this; exact lt_irrefl _ this

variable (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

/-- the three triangles at the first corner are border triangles -/
lemma border_three {f : Fin 4 → V5} (hf : f ∈ holeF X hX h5 h6 v hv) (h : oth (Surface.Inn (surf X hX h5) v f) 0 = 0) :
    IsFacet X {v, f 0, f 2, f 3} ∧ IsFacet X {v, f 0, f 1, f 3} ∧ IsFacet X {v, f 0, f 1, f 2} ∧
      ({v, f 0, f 1, f 2, f 3} : Finset V5).card = 5 := by
  classical
  rw [oth_zero_eq] at h
  have i1 : ¬ Surface.Inn (surf X hX h5) v f 1 := fun hh => by rw [ite_eq_left hh] at h; omega
  have i2 : ¬ Surface.Inn (surf X hX h5) v f 2 := fun hh => by rw [ite_eq_left hh] at h; omega
  have i3 : ¬ Surface.Inn (surf X hX h5) v f 3 := fun hh => by rw [ite_eq_left hh] at h; omega
  have j1 := mem_facets.mp (not_not.mp i1)
  have j2 := mem_facets.mp (not_not.mp i2)
  have j3 := mem_facets.mp (not_not.mp i3)
  change IsFacet X {f 0, v, f 2, f 3} at j1
  change IsFacet X {f 0, f 1, v, f 3} at j2
  change IsFacet X {f 0, f 1, f 2, v} at j3
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert j1 using 1; reord
  · convert j2 using 1; reord
  · convert j3 using 1; reord
  · have hf' := (Surface.mem_new.mp hf).1
    have n := K2 hX h6 hv f hf'
    have : ({f 0, f 1, f 2, f 3} : Finset V5).card = 4 := (mem_facets.mp hf').2.1
    rw [card_insert_of_notMem, this]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(n 0).symm, (n 1).symm, (n 2).symm, (n 3).symm⟩

open Classical in
/-- At the corner `u` at most one hole tetrahedron has three border triangles, and then `v u` has degree 3. -/
lemma border_three_le {u : V5} : ∑ f ∈ holeF X hX h5 h6 v hv,
      (if f 0 = u then (if oth (Surface.Inn (surf X hX h5) v f) 0 = 0 then (1 : ℤ) else 0) else 0)
      ≤ 6 * (if EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 3 then 1 else 0) := by
  have e : ∑ f ∈ holeF X hX h5 h6 v hv,
      (if f 0 = u then (if oth (Surface.Inn (surf X hX h5) v f) 0 = 0 then (1 : ℤ) else 0) else 0)
      = ((holeF X hX h5 h6 v hv).filter fun f => f 0 = u ∧ oth (Surface.Inn (surf X hX h5) v f) 0 = 0).card := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun f _ => ?_
    by_cases a : f 0 = u <;> simp [a]
  rw [e]
  rcases ((holeF X hX h5 h6 v hv).filter fun f => f 0 = u ∧
    oth (Surface.Inn (surf X hX h5) v f) 0 = 0).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · rw [h0]; split_ifs <;> simp
  obtain ⟨hg1, hg2, hg3⟩ := mem_filter.mp hg
  obtain ⟨b1, b2, b3, b5⟩ := border_three hX h5 h6 hv hg1 hg3
  rw [hg2] at b1 b2 b3 b5
  have huv : v ≠ u := fun h => K2 hX h6 hv g (Surface.mem_new.mp hg1).1 0 (hg2.trans h.symm)
  have hE : EdgeOf X {v, u} := ⟨_, b1, by intro w; simp; tauto, card_pair huv⟩
  have cl := fun {t} (ht : IsFacet X t) h1 h2 => closes_up hX h5 b5 b1 b2 b3 ht h1 h2
  have hdeg : edgeDeg X {v, u} = 3 := by
    refine le_antisymm ?_ (three_le_edgeDeg hX h5 (mem_shapeEdges.mpr hE))
    unfold edgeDeg
    have : (X.powersetCard 4).filter (fun t => IsFacet X t ∧ {v, u} ⊆ t)
        ⊆ ({g 1, g 2, g 3} : Finset V5).image fun w => ({v, u, g 1, g 2, g 3} : Finset V5).erase w := by
      intro t ht
      obtain ⟨_, ht, hvu⟩ := mem_filter.mp ht
      have hvt : v ∈ t := hvu (by simp)
      have hut : u ∈ t := hvu (by simp)
      have hs := cl ht hvt hut
      have hc : (({v, u, g 1, g 2, g 3} : Finset V5) \ t).card = 1 := by rw [card_sdiff_of_subset hs, b5, ht.2.1]
      obtain ⟨w, hw⟩ := card_eq_one.mp hc
      have hw' : w ∈ ({v, u, g 1, g 2, g 3} : Finset V5) \ t := by rw [hw]; simp
      obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw'
      refine mem_image.mpr ⟨w, ?_, ?_⟩
      · simp only [mem_insert, mem_singleton] at hw1 ⊢
        rcases hw1 with rfl | rfl | h
        exacts [absurd hvt hw2, absurd hut hw2, h]
      · symm
        refine eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun h => hw2 (h ▸ hz), hs hz⟩) ?_
        rw [card_erase_of_mem hw1, b5, ht.2.1]
    exact (card_le_card this).trans (card_image_le.trans card_le_three)
  rw [ite_eq_left ⟨hE, hdeg⟩, mul_one]
  have hginj := Surface.new_inj g hg1
  have : ((holeF X hX h5 h6 v hv).filter fun f => f 0 = u ∧ oth (Surface.Inn (surf X hX h5) v f) 0 = 0)
      ⊆ ((univ : Finset (Equiv.Perm (Fin 4))).filter fun σ => σ 0 = 0).image fun σ : Equiv.Perm (Fin 4) => g ∘ σ := by
    intro f hf
    obtain ⟨hf1, hf2, hf3⟩ := mem_filter.mp hf
    have hinj := Surface.new_inj f hf1
    obtain ⟨c1, c2, c3, _⟩ := border_three hX h5 h6 hv hf1 hf3
    rw [hf2] at c1 c2 c3
    have d1 := cl c1 (by simp) (by simp)
    have d3 := cl c3 (by simp) (by simp)
    have hfv := K2 hX h6 hv f (Surface.mem_new.mp hf1).1
    have cs1 : Surface.cs f ⊆ Surface.cs g := by
      intro w hw
      have hwv : w ≠ v := by
        rw [Surface.cs, Surface.cs_eq_image] at hw
        obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact hfv i
      have : w ∈ ({v, u, g 1, g 2, g 3} : Finset V5) := by
        simp only [Surface.cs, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · rw [hf2]; simp
        · exact d3 (by simp)
        · exact d1 (by simp)
        · exact d1 (by simp)
      simp only [Surface.cs, mem_insert, mem_singleton] at this ⊢
      rw [hg2]
      exact this.resolve_left hwv
    have cs2 : Surface.cs f = Surface.cs g := eq_of_subset_of_card_le cs1 (by
      rw [Surface.cs, Surface.cs, Surface.cs_eq_image, Surface.cs_eq_image, card_image_of_injective _ hinj,
        card_image_of_injective _ hginj])
    obtain ⟨σ, hσ⟩ := Surface.flag_perm hginj hinj cs2
    refine mem_image.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, hσ.symm⟩
    apply hginj
    have := congrFun hσ 0
    rw [comp_apply, hf2] at this
    rw [← this, hg2]
  have h6' := (card_le_card this).trans card_image_le
  have c : ((univ : Finset (Equiv.Perm (Fin 4))).filter fun σ => σ 0 = 0).card = 6 := by decide +kernel
  rw [c] at h6'
  exact_mod_cast h6'

variable {C : V5 → V4} {x z : V4} (T : Tot X C x z) (hall : (surf X hX h5).verts = X)

include T hall in
open Classical in
/-- **(T) at one corner** -/
lemma rowT_at : Wsum X hX h5 h6 C v hv ≤ 12 * mAt X hX h5 v + 24 * (newE X v).card - 48
    + 12 * (X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 3).card := by
  set K := surf X hX h5
  set o' := orientE X hX h6 v hv
  have h1 := sum_le_sum fun f (_ : f ∈ holeF X hX h5 h6 v hv) =>
    tableT (Surface.Neg o' C v f) (Surface.Inn K v f)
  rw [← mul_sum, sum_add_distrib,
    Surface.sum_index Surface.newFlags_closed
      (fun f i => if Surface.Inn K v f i ∧ ¬ Surface.Neg o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.Neg_perm, Surface.Inn_perm]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if oth (Surface.Inn K v f) i = 0 then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag (Surface.Inn_perm K v)])] at h1
  -- positive inner triangles are as many as negative ones
  have a := Surface.inner_half (orient X hX h5) o' (K1 hX h5 h6 hv) (K2 hX h6 hv) (genV hX h6 hv T) (fun _ => 1)
  have b := neg_inner hX h5 h6 hv T hall
  have c : ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.Inn K v f 0 ∧ ¬ Surface.Neg o' C v f 0 then (1 : ℤ) else 0)
      = ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.Inn K v f 0 then (1 : ℤ) else 0)
        - ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.NI K o' C v f 0 then (1 : ℤ) else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun f _ => ?_
    unfold Surface.NI
    by_cases h : Surface.Inn K v f 0 <;> by_cases h' : Surface.Neg o' C v f 0 <;> simp [h, h']
  have a' : ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.NI K o' C v f 0 then (1 : ℤ) else 0)
      = ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.Inn K v f 0 ∧ Surface.Neg o' C v f 0 then (1 : ℤ) else 0) :=
    sum_congr rfl fun f _ => if_congr Iff.rfl rfl rfl
  rw [← a'] at a
  have d : ∑ f ∈ holeF X hX h5 h6 v hv, (if oth (Surface.Inn K v f) 0 = 0 then (1 : ℤ) else 0)
      ≤ 6 * (X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 3).card := by
    rw [by_corner, card_filter]
    push_cast
    rw [mul_sum]
    exact sum_le_sum fun u _ => border_three_le hX h5 h6 hv
  change 2 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  rw [c, ← a, b] at h1
  linarith

/-- **(T)**, times 48: `4 d ≤ E - 2V + I + E3 + q/2`. -/
theorem rowT (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    192 * shapeDegree X hX h5 C z ≤ 48 * (shapeEdges X).card + 48 * Inew X - 96 * X.card + 48 * E3 X
      + Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 1) (by norm_num) _ fun v hv => by
    rw [one_mul]; exact rowT_at hX h5 h6 hv T hall
  have e1 := sum_edges_P (X := X) fun e => edgeDeg X e = 3
  have e1' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 3).card : ℤ) = 2 * E3 X := by
    unfold E3; exact_mod_cast e1
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_new, sum_const, nsmul_eq_mul] at h
  rw [e1'] at h
  linarith

/-- **Bound (2)**, edges of degree 3: `64 |deg| ≤ 9V² - 39V + 18M + 10 E3`. -/
theorem bound_2 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    64 * |shapeDegree X hX h5 C z| ≤ 9 * (X.card : ℤ) ^ 2 - 39 * X.card + 18 * missing X + 10 * E3 X := by
  refine abs_bound hX h5 hall (k := 64) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have a' := rowT hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  push_cast; linarith

/-- **Bound (7)**: `56 |deg| ≤ 9V² - 33V + 2 E3`. -/
theorem bound_7 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    56 * |shapeDegree X hX h5 C z| ≤ 9 * (X.card : ℤ) ^ 2 - 33 * X.card + 2 * E3 X := by
  have a := bound_1 hX h5 h7 hall hC
  have b := bound_2 hX h5 h7 hall hC
  linarith

end
end Shapes
