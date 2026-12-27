import LeanShapes.Grid3
import LeanShapes.Link
import LeanShapes.Sanity

/-!
# The degree of a vertex map of a convex shape, the constant `c*`, and the conditional theorem
-/
open Finset Filter Topology TwoPolygons Asymptotics

namespace Shapes

/-! ## Orientation -/

lemma abs_sign_eq {r : ℝ} (h : r ≠ 0) : |(SignType.sign r : ℤ)| = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sign_neg h]; rfl
  · rw [sign_pos h]; rfl

lemma detRow_eq {n : ℕ} (v : Fin n → Fin n → ℝ) :
    (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) v = (Matrix.of v).det := rfl

/-- determinant of five vectors of 5-space (as rows) -/
noncomputable def D5 : V5 [⋀^Fin 5]→ₗ[ℝ] ℝ := Matrix.detRowAlternating

lemma D5_swap (v : Fin 5 → V5) {i j : Fin 5} (h : i ≠ j) : D5 (v ∘ Equiv.swap i j) = - D5 v := D5.map_swap v h

/-- `D5 a b c d x` as a linear function of the last vector -/
noncomputable def D5lin (a b c d : V5) : V5 →ₗ[ℝ] ℝ where
  toFun x := D5 ![a, b, c, d, x]
  map_add' x y := by
    have := D5.map_update_add ![a, b, c, d, 0] 4 x y
    convert this using 2 <;> (try congr 1) <;> (funext i; fin_cases i <;> rfl)
  map_smul' r x := by
    have := D5.map_update_smul ![a, b, c, d, 0] 4 r x
    convert this using 2 <;> (try congr 1) <;> (funext i; fin_cases i <;> rfl)

lemma D5lin_apply (a b c d x : V5) : D5lin a b c d x = D5 ![a, b, c, d, x] := rfl

lemma D5_ne_zero {X : Finset V5} (hX : Config X) {v : Fin 5 → V5} (hv : Function.Injective v) (hs : ∀ i, v i ∈ X) :
    D5 v ≠ 0 := by
  classical
  have h1 := hX.indep (univ.image v) (by intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hs i)
    (card_image_le.trans (by simp))
  have h2 : LinearIndependent ℝ v := by
    have h3 : LinearIndepOn ℝ id (Set.range v) := by simpa using h1
    exact (linearIndepOn_id_range_iff hv).mp h3
  intro h0
  have h4 : (Matrix.of v).det = 0 := by
    rw [← detRow_eq]; exact h0
  have h5 : IsUnit (Matrix.of v) := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).mp h2
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h5).ne_zero h4

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

/-- For a facet `{a,b,c,d}`: the determinant with the sum `w` of all vectors (an inner direction) is not zero, and
`D5 a b c d x = D5 a b c d w · (supporting function at x)`. -/
lemma D5_facet {a b c d : V5} (ht : IsFacet X {a, b, c, d}) (x : V5) :
    D5 ![a, b, c, d, x] = D5 ![a, b, c, d, ∑ x ∈ X, x] * nf X {a, b, c, d} x := by
  have := eq_smul_nf hX h5 ht (y := D5lin a b c d) (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [D5lin_apply]
    rcases hy with rfl | rfl | rfl | rfl
    · exact D5.map_eq_zero_of_eq _ (i := 0) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 1) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 2) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 3) (j := 4) rfl (by decide))
  have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x) this
  simpa only [LinearMap.smul_apply, smul_eq_mul, D5lin_apply] using this

lemma D5_facet_ne {a b c d : V5} (ht : IsFacet X {a, b, c, d}) : D5 ![a, b, c, d, ∑ x ∈ X, x] ≠ 0 := by
  have hR : 0 < (X \ {a, b, c, d}).card := by rw [card_sdiff_of_subset ht.1, ht.2.1]; omega
  obtain ⟨p, hp⟩ := card_pos.mp hR
  obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
  intro h0
  have h1 := D5_facet hX h5 ht p
  rw [h0, zero_mul] at h1
  have hf : ({a, b, c, d} : Finset V5) ∈ (surf X hX h5).facets := mem_facets.mpr ht
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Surface.facet_ne hf
  simp only [mem_insert, mem_singleton, not_or] at hp2
  refine D5_ne_zero hX (v := ![a, b, c, d, p]) ?_ ?_ h1
  · obtain ⟨p1, p2, p3, p4⟩ := hp2
    intro i j e
    fin_cases i <;> fin_cases j <;> simp at e <;> first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)
  · intro i
    fin_cases i
    · exact ht.1 (by simp)
    · exact ht.1 (by simp)
    · exact ht.1 (by simp)
    · exact ht.1 (by simp)
    · exact hp1

end

/-- **Orientation of the surface**: the ordered facet `(a, b, c, d)` gets the sign of `det(a, b, c, d, w)`, where `w` is
the sum of all vectors of `X`, a direction inside the shape. -/
noncomputable def orient (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) : (surf X hX h5).Orient where
  sgn a b c d := (SignType.sign (D5 ![a, b, c, d, ∑ x ∈ X, x]) : ℤ)
  unit a b c d h := by
    exact abs_sign_eq (D5_facet_ne hX h5 (mem_facets.mp h))
  swap12 a b c d := by
    have := D5_swap ![a, b, c, d, ∑ x ∈ X, x] (show (0 : Fin 5) ≠ 1 by decide)
    have e : (![a, b, c, d, ∑ x ∈ X, x] ∘ Equiv.swap 0 1) = ![b, a, c, d, ∑ x ∈ X, x] := by
      funext i; fin_cases i <;> rfl
    rw [e] at this; rw [this, Left.sign_neg]; exact SignType.coe_neg _
  swap23 a b c d := by
    have := D5_swap ![a, b, c, d, ∑ x ∈ X, x] (show (1 : Fin 5) ≠ 2 by decide)
    have e : (![a, b, c, d, ∑ x ∈ X, x] ∘ Equiv.swap 1 2) = ![a, c, b, d, ∑ x ∈ X, x] := by
      funext i; fin_cases i <;> rfl
    rw [e] at this; rw [this, Left.sign_neg]; exact SignType.coe_neg _
  swap34 a b c d := by
    have := D5_swap ![a, b, c, d, ∑ x ∈ X, x] (show (2 : Fin 5) ≠ 3 by decide)
    have e : (![a, b, c, d, ∑ x ∈ X, x] ∘ Equiv.swap 2 3) = ![a, b, d, c, ∑ x ∈ X, x] := by
      funext i; fin_cases i <;> rfl
    rw [e] at this; rw [this, Left.sign_neg]; exact SignType.coe_neg _
  flip a b x y z hab ha hb := by
    have ha := mem_facets.mp ha
    have hb := mem_facets.mp hb
    -- `D5 a x y z b = c1 · (positive)`, `D5 b x y z a = c2 · (positive)`, and the two differ by one exchange
    have e1 := D5_facet hX h5 ha b
    have e2 := D5_facet hX h5 hb a
    have b1 : b ∉ ({a, x, y, z} : Finset V5) := fun h => by
      obtain ⟨n1, n2, n3, _⟩ := Surface.facet_ne (K := surf X hX h5) (mem_facets.mpr hb)
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h
      exacts [hab h.symm, n1 h, n2 h, n3 h]
    have a1 : a ∉ ({b, x, y, z} : Finset V5) := fun h => by
      obtain ⟨n1, n2, n3, _⟩ := Surface.facet_ne (K := surf X hX h5) (mem_facets.mpr ha)
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h
      exacts [hab h, n1 h, n2 h, n3 h]
    have p1 := (nf_spec hX h5 ha).2.1 b (hb.1 (by simp)) b1
    have p2 := (nf_spec hX h5 hb).2.1 a (ha.1 (by simp)) a1
    have e3 := D5_swap ![a, x, y, z, b] (show (0 : Fin 5) ≠ 4 by decide)
    have e : (![a, x, y, z, b] ∘ Equiv.swap 0 4) = ![b, x, y, z, a] := by
      funext i; fin_cases i <;> rfl
    rw [e, e1, e2] at e3
    set c1 := D5 ![a, x, y, z, ∑ x ∈ X, x]
    set c2 := D5 ![b, x, y, z, ∑ x ∈ X, x]
    have h1 : SignType.sign c2 = SignType.sign (-c1) := by
      calc SignType.sign c2 = SignType.sign (c2 * nf X {b, x, y, z} a) := by rw [sign_mul, sign_pos p2, mul_one]
        _ = SignType.sign (-c1 * nf X {a, x, y, z} b) := by rw [e3, neg_mul]
        _ = _ := by rw [sign_mul, sign_pos p1, mul_one]
    rw [h1, Left.sign_neg]; exact SignType.coe_neg _

/-! ## The degree and the constant -/

/-- A vertex map `C` (every corner goes to a vector of 4-space, that is to a point of the 3-sphere) and a counting point
`z` are in GENERAL POSITION for `X`: for every facet the four image vectors are independent, and `z` is in no
3-dimensional subspace spanned by three of them. -/
def General (X : Finset V5) (C : V5 → V4) (z : V4) : Prop :=
  ∀ a b c d, IsFacet X {a, b, c, d} → Reg (C a) (C b) (C c) (C d) z

/-- **The degree** of the vertex map `C` on the surface of the shape `X`, counted at `z`: the sum over all facets
`{a, b, c, d}` whose image cone contains `z` of (sign of the facet) · (sign of `det(C a, C b, C c, C d)`). -/
noncomputable def shapeDegree (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4) : ℤ :=
  Surface.degree (orient X hX h5) C z

/-- the degrees (absolute values) of vertex maps of shapes with exactly `n` corners -/
def degSizes (n : ℕ) : Set ℕ := {k | ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4),
  X.card = n ∧ (surf X hX h5).verts = X ∧ General X C z ∧ k = (shapeDegree X hX h5 C z).natAbs}

/-- the largest degree of a vertex map of a shape with `n` corners -/
noncomputable def maxDeg (n : ℕ) : ℕ := sSup (degSizes n)

/-- **The constant `c*`**: the upper limit of (largest degree)/`n²`. -/
noncomputable def cstar : ℝ := limsup (fun n : ℕ => (maxDeg n : ℝ) / (n : ℝ) ^ 2) atTop

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

lemma facets_le : ((surf X hX h5).facets.card : ℝ) ≤ (X.card : ℝ) ^ 2 / 2 := by
  have h1 := euler hX h5
  have h2 : (surf X hX h5).edges.card ≤ X.card.choose 2 := by
    rw [← card_powersetCard]
    refine card_le_card fun e he => ?_
    obtain ⟨t, ht, het, h2⟩ := Surface.mem_edges.mp he
    exact mem_powersetCard.mpr ⟨het.trans (mem_facets.mp ht).1, h2⟩
  have h3 : ((X.card.choose 2 : ℕ) : ℝ) ≤ (X.card : ℝ) ^ 2 / 2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 X.card
    simpa using this
  have h4 : (surf X hX h5).facets.card ≤ X.card.choose 2 := by omega
  exact (Nat.cast_le.mpr h4).trans h3

/-- **All shapes, all maps, explicit** (formula (3) of P648 with L19 inserted): for all `m ≥ 1`, `D ≥ 1`,
`|deg| ≤ F/4 + 3n²/m + 9m² n + 126 m² (27 (3D-5) L(n) + 495 n²/D)`; no open hypothesis. -/
theorem degree_le (C : V5 → V4) (z : V4) (hC : General X C z) {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) :
    (|shapeDegree X hX h5 C z| : ℝ) ≤ (surf X hX h5).facets.card / 4 + 3 * (X.card : ℝ) ^ 2 / m
      + 9 * (m : ℝ) ^ 2 * X.card
      + 126 * (m : ℝ) ^ 2 * (27 * ((3 * D - 5 : ℕ) * L X.card) + 495 * (X.card : ℝ) ^ 2 / D) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hE := euler hX h5
  have g := Surface.grid (planar hX h5) hE.le (orient X hX h5) C z (fun a b c d h => hC a b c d (mem_facets.mp h)) hm
  have b := Surface.beta_le (planar hX h5) (by omega) D
  have t := lowTris_le (hX := hX) (h5 := h5) le_rfl D
  have hF := facets_le hX h5
  have hV : (((surf X hX h5).verts.card : ℕ) : ℝ) ≤ X.card := by exact_mod_cast card_le_card verts_subset
  set F := (surf X hX h5).facets.card
  set β := (surf X hX h5).non4.card
  set TD := ((surf X hX h5).lowTris D).card
  have b' : (D : ℝ) * β ≤ 27 * (D * TD) + 990 * F := by exact_mod_cast b
  have t' : (TD : ℝ) ≤ (3 * D - 5 : ℕ) * L X.card := by exact_mod_cast t
  have hβ : (β : ℝ) ≤ 27 * ((3 * D - 5 : ℕ) * L X.card) + 495 * (X.card : ℝ) ^ 2 / D := by
    have h1 : (β : ℝ) ≤ 27 * TD + 990 * F / D := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hD0]; linarith
    have h2 : 990 * (F : ℝ) / D ≤ 495 * (X.card : ℝ) ^ 2 / D := by
      gcongr ?_ / D; linarith
    linarith
  have h1 : 6 * (F : ℝ) / m ≤ 3 * (X.card : ℝ) ^ 2 / m := by gcongr ?_ / m; linarith
  have h2 : 9 * (m : ℝ) ^ 2 * (surf X hX h5).verts.card ≤ 9 * (m : ℝ) ^ 2 * X.card := by gcongr
  have h3 : 126 * (m : ℝ) ^ 2 * β ≤ 126 * (m : ℝ) ^ 2 * (27 * ((3 * D - 5 : ℕ) * L X.card) + 495 * (X.card : ℝ) ^ 2 / D) := by
    gcongr
  change (|(shapeDegree X hX h5 C z : ℝ)|) ≤ _
  change (|(shapeDegree X hX h5 C z : ℝ)|) ≤ _ at g
  linarith

end

/-- **(LOW\*) implies the constant 1/8, uniformly over all shapes, all vertex maps and all counting points.** -/
theorem degree_bound_of_lowstar (h : LOWstar) {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (X : Finset V5) (hX : Config X)
    (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), n0 ≤ X.card → General X C z →
    (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 8 + ε) * (X.card : ℝ) ^ 2 := by
  -- first `m`, then `D`, then the size
  obtain ⟨m, hm⟩ := exists_nat_gt (12 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨D, hD⟩ := exists_nat_gt (4 * (126 * (m : ℝ) ^ 2 * 495) / ε)
  have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hD1 : 1 ≤ D := by exact_mod_cast hD0
  have hc : 0 < ε / (4 * (126 * (m : ℝ) ^ 2 * 27 * ((3 * D - 5 : ℕ) + 1))) := by positivity
  obtain ⟨n1, h1⟩ := eventually_atTop.mp (isLittleO_iff.mp h hc)
  obtain ⟨n2, hn2⟩ := exists_nat_gt (4 * (9 * (m : ℝ) ^ 2) / ε)
  refine ⟨max n1 n2, fun X hX h5 C z hn hC => ?_⟩
  have key := degree_le hX h5 C z hC hm1 hD1
  have hF := facets_le hX h5
  have hL := h1 X.card ((le_max_left _ _).trans hn)
  have hnn : (n2 : ℝ) ≤ X.card := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < X.card := by
    have : 0 < X.card := by omega
    exact_mod_cast this
  set n : ℝ := (X.card : ℝ) with hn'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hL
  have a1 : 3 * n ^ 2 / m ≤ ε / 4 * n ^ 2 := by
    rw [div_le_iff₀ hm0]
    have : 12 < m * ε := by rwa [div_lt_iff₀ hε] at hm
    nlinarith [sq_nonneg n]
  have a2 : 9 * (m : ℝ) ^ 2 * n ≤ ε / 4 * n ^ 2 := by
    have : 4 * (9 * (m : ℝ) ^ 2) < n * ε := by
      rw [div_lt_iff₀ hε] at hn2; exact hn2.trans_le (by gcongr)
    nlinarith
  have a3 : 126 * (m : ℝ) ^ 2 * (495 * n ^ 2 / D) ≤ ε / 4 * n ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hD0]
    have : 4 * (126 * (m : ℝ) ^ 2 * 495) < D * ε := by rwa [div_lt_iff₀ hε] at hD
    nlinarith [sq_nonneg n]
  have a4 : 126 * (m : ℝ) ^ 2 * (27 * ((3 * D - 5 : ℕ) * L X.card)) ≤ ε / 4 * n ^ 2 := by
    calc 126 * (m : ℝ) ^ 2 * (27 * ((3 * D - 5 : ℕ) * L X.card))
        ≤ 126 * (m : ℝ) ^ 2 * (27 * (((3 * D - 5 : ℕ) + 1) *
          (ε / (4 * (126 * (m : ℝ) ^ 2 * 27 * ((3 * D - 5 : ℕ) + 1))) * n ^ 2))) := by
          gcongr; linarith
      _ = _ := by field_simp
  rw [mul_add] at key
  linarith

/-- **(2C) implies `|deg| ≤ (1/8 + ε) V²`** for all shapes with sufficiently many corners. -/
theorem degree_bound_of_twoC (h : TwoC) {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (X : Finset V5) (hX : Config X)
    (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), n0 ≤ X.card → General X C z →
    (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 8 + ε) * (X.card : ℝ) ^ 2 :=
  degree_bound_of_lowstar (twoC_iff_lowstar.mp h) hε

lemma degSizes_le {n k : ℕ} (hk : k ∈ degSizes n) : (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  obtain ⟨X, hX, h5, C, z, rfl, _, _, rfl⟩ := hk
  have h1 := Surface.abs_degree_le (o := orient X hX h5) (C := C) (z := z)
  have h2 : (((shapeDegree X hX h5 C z).natAbs : ℕ) : ℝ) ≤ (surf X hX h5).facets.card := by
    rw [Nat.cast_natAbs]; exact_mod_cast h1
  exact h2.trans (facets_le hX h5)

lemma bddAbove_degSizes (n : ℕ) : BddAbove (degSizes n) :=
  ⟨⌊(n : ℝ) ^ 2 / 2⌋₊, fun _ hk => Nat.le_floor (degSizes_le hk)⟩

lemma maxDeg_le_of {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ∈ degSizes n, (k : ℝ) ≤ B) : (maxDeg n : ℝ) ≤ B := by
  rcases (degSizes n).eq_empty_or_nonempty with h0 | h0
  · rw [maxDeg, h0]; simpa using hB
  · exact h _ (Nat.sSup_mem h0 (bddAbove_degSizes n))

lemma ratio_le (n : ℕ) : (maxDeg n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
  have := maxDeg_le_of (n := n) (B := (n : ℝ) ^ 2 / 2) (by positivity) fun k hk => degSizes_le hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]; linarith

/-- **(2C) implies `c* ≤ 1/8`.** -/
theorem cstar_le_of_twoC (h : TwoC) : cstar ≤ 1 / 8 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n0, hn0⟩ := degree_bound_of_twoC h hε
  refine limsup_le_of_le ?_ ?_
  · exact IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max n0 1)] with n hn
    have hn1 : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    refine maxDeg_le_of (by positivity) fun k hk => ?_
    obtain ⟨X, hX, h5, C, z, h1, _, h3, rfl⟩ := hk
    have := hn0 X hX h5 C z (by rw [h1]; exact (le_max_left _ _).trans hn) h3
    rw [h1] at this
    rw [Nat.cast_natAbs]; exact_mod_cast this

end Shapes
