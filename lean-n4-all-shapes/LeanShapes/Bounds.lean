import LeanShapes.Rows

/-!
# Summing over the corners, and the bounds that follow from (S), (Z), (Fb)
The numbers (1) to (9) of the bounds are those of Addendum 55, section 1.
-/
open Finset TwoPolygons Function

namespace Shapes

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

/-- `I`: the number of new edges, summed over all corners that are removed -/
noncomputable def Inew (X : Finset V5) : ℕ := ∑ v ∈ X, (newE X v).card

/-- **Lemma 1.6 of Addendum 55** in flags: `8 · 24 d ≤ 2 Σ_v W_v + 24 q`, with any upper bound `B v` for `k W_v`. -/
lemma degree_le_W (h6 : 6 ≤ X.card) {C : V5 → V4} {x z : V4} (T : Tot X C x z) {k : ℤ} (hk : 0 ≤ k) (B : V5 → ℤ)
    (hB : ∀ v (hv : v ∈ X), k * Wsum X hX h5 h6 C v hv ≤ B v) :
    192 * (k * shapeDegree X hX h5 C z) ≤ 2 * ∑ v ∈ X, B v + k * Surface.negF (orient X hX h5) C := by
  classical
  set K := surf X hX h5 with hK
  set o := orient X hX h5 with ho
  have Tn : Tot X C x (-z) := by
    refine ⟨T.t4, fun a ha b hb c hc h1 h2 h3 => ?_, T.tx, fun a ha b hb h1 => ?_⟩
    · rw [D_neg1]; exact neg_ne_zero.mpr (T.tz a ha b hb c hc h1 h2 h3)
    · rw [D_neg2]; exact neg_ne_zero.mpr (T.txz a ha b hb h1)
  have gx : ∀ u, Tot X C x u → Surface.Gx K C x u := by
    intro u T
    have h : ∀ a b c d, ({a, b, c, d} : Finset V5) ∈ K.facets → (a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X) ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
      intro a b c d hf
      have hs := (mem_facets.mp hf).1
      exact ⟨⟨hs (by simp), hs (by simp), hs (by simp), hs (by simp)⟩, Surface.facet_ne hf⟩
    constructor <;> intro a b c d hf <;> obtain ⟨⟨m1, m2, m3, m4⟩, n1, n2, n3, n4, n5, n6⟩ := h a b c d hf
    · exact T.t4 a m1 b m2 c m3 d m4 n1 n2 n3 n4 n5 n6
    · exact T.tx a m1 b m2 c m3 n1 n2 n4
    · exact T.tz a m1 b m2 c m3 n1 n2 n4
    · exact T.txz a m1 b m2 n1
  have g1 := gx z T
  have g2 := gx (-z) Tn
  have dd : Surface.degree o C (-z) = Surface.degree o C z := Surface.degree_indep o g2 g1
  have pb := Surface.point_bound o (C := C) (u := z) (fun f hf => g1.h0 _ _ _ _ hf) (fun f hf => by
    have : ({f 1, f 2, f 3, f 0} : Finset V5) ∈ K.facets := by
      have e : ({f 1, f 2, f 3, f 0} : Finset V5) = {f 0, f 1, f 2, f 3} := by reord
      rw [e]; exact hf
    exact g1.hu _ _ _ _ this)
  rw [dd] at pb
  have f0 : ∀ f ∈ K.flags, f 0 ∈ X := fun f hf => (mem_facets.mp (Surface.mem_flags.mp hf)).1 (by simp)
  have sumup : ∀ u, Tot X C x u → k * (4 * Surface.AA o C u) ≤ ∑ v ∈ X, B v := by
    intro u T
    have e : Surface.AA o C u = ∑ v ∈ X, ∑ f ∈ K.flags.filter (fun f => f 0 = v),
        Surface.sg o f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u := (sum_fiberwise_of_maps_to f0 _).symm
    rw [e, mul_sum, mul_sum]
    refine sum_le_sum fun v hv => ?_
    exact (mul_le_mul_of_nonneg_left (corner_le hX h5 h6 hv T) hk).trans (hB v hv)
  have b1 := sumup z T
  have b2 := sumup (-z) Tn
  have pb' := mul_le_mul_of_nonneg_left pb hk
  change 192 * (k * Surface.degree o C z) ≤ _
  linarith

/-- the sum of the numbers `negAt` over the corners -/
lemma sum_negAt (C : V5 → V4) : ∑ v ∈ X, negAt X hX h5 C v = Surface.negF (orient X hX h5) C := by
  classical
  have f0 : ∀ f ∈ (surf X hX h5).flags, f 0 ∈ X := fun f hf => (mem_facets.mp (Surface.mem_flags.mp hf)).1 (by simp)
  unfold negAt Surface.negF
  rw [sum_fiberwise_of_maps_to f0, card_filter]; push_cast; exact sum_congr rfl fun f _ => by congr!

lemma sum_mAt : ∑ v ∈ X, (mAt X hX h5 v : ℤ) = 2 * (shapeEdges X).card := by
  classical
  have := sum_mem_pairs (X := X) (T := shapeEdges X) fun e he => shapeEdges_sub he
  unfold mAt
  rw [← shapeEdges_eq hX h5]; exact_mod_cast this

lemma sum_new : ∑ v ∈ X, ((newE X v).card : ℤ) = Inew X := by unfold Inew; push_cast; rfl

/-- **(S)**, times 48 (`E - V = F`, `negF = 24 q`): `12 d ≤ 4E - 5V + I - 5q/2`. -/
theorem rowS (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    576 * shapeDegree X hX h5 C z ≤
      192 * (shapeEdges X).card + 48 * Inew X - 240 * X.card - 5 * Surface.negF (orient X hX h5) C := by
  have h := degree_le_W hX h5 h6 T (k := 3) (by norm_num) _ fun v hv => rowS_at hX h5 h6 hv T hall
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_negAt, sum_mAt, sum_new, sum_const, nsmul_eq_mul] at h
  linarith

/-- **(Z)**, times 48: `4 d ≤ E - 2V + I + Odd/2 + q/2`. -/
theorem rowZ (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    192 * shapeDegree X hX h5 C z ≤ 48 * (shapeEdges X).card + 48 * Inew X - 96 * X.card + 24 * oddEdges X
      + Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 1) (by norm_num) _ fun v hv => by
    rw [one_mul]; exact rowZ_at hX h5 h6 hv T hall
  have e1 := sum_edges_P (X := X) fun e => ¬ Odd (edgeDeg X e)
  have e1' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card : ℤ)
      = 2 * ((shapeEdges X).filter fun e => ¬ Odd (edgeDeg X e)).card := by exact_mod_cast e1
  have e2 := card_filter_add_card_filter_not (s := shapeEdges X) (fun e => Odd (edgeDeg X e))
  have e2' : (oddEdges X : ℤ) + ((shapeEdges X).filter fun e => ¬ Odd (edgeDeg X e)).card = (shapeEdges X).card := by
    unfold oddEdges; rw [← e2]; push_cast; congr!
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_new, sum_const, nsmul_eq_mul] at h
  rw [e1'] at h
  linarith

/-- **(Fb)**, times 16: `12 d ≤ 4E - 5V + 2I - E4 + 3q/2`. -/
theorem rowFb (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    192 * shapeDegree X hX h5 C z ≤ 64 * (shapeEdges X).card + 32 * Inew X - 80 * X.card - 16 * E4 X
      + Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 1) (by norm_num) _ fun v hv => by
    rw [one_mul]; exact rowFb_at hX h5 h6 hv T hall
  have e1 := sum_edges_P (X := X) fun e => edgeDeg X e = 4
  have e1' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ) = 2 * E4 X := by
    unfold E4; exact_mod_cast e1
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_new, sum_const, nsmul_eq_mul] at h
  rw [e1'] at h
  linarith

/-! ## From total general position to all maps -/

/-- An upper bound for the degree of all maps in total general position holds for the absolute value of the degree of
every general map: move the map a little, and reflect 4-space. -/
lemma abs_bound (hall : (surf X hX h5).verts = X) {k : ℕ} {B : ℤ}
    (h : ∀ (C : V5 → V4) (x z : V4), Tot X C x z → k * shapeDegree X hX h5 C z ≤ B) {C : V5 → V4} {z : V4}
    (hC : General X C z) : k * |shapeDegree X hX h5 C z| ≤ B := by
  have one : ∀ (C : V5 → V4) (z : V4), General X C z → k * shapeDegree X hX h5 C z ≤ B := by
    intro C z hC
    obtain ⟨C', x, T, e⟩ := exists_total hX h5 hall hC
    rw [← e]; exact h C' x z T
  have a := one C z hC
  have b := one _ _ hC.refl
  rw [degree_refl hX h5] at b
  rcases abs_cases (shapeDegree X hX h5 C z) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption

/-- `2E = V² - V - 2M` -/
lemma two_edges (X : Finset V5) : 2 * ((shapeEdges X).card : ℤ) = (X.card : ℤ) ^ 2 - X.card - 2 * missing X := by
  have h := edges_add_missing X
  have h' : ((shapeEdges X).card : ℤ) + missing X = X.card.choose 2 := by exact_mod_cast h
  have b7 : 2 * (X.card.choose 2 : ℤ) = (X.card : ℤ) ^ 2 - X.card := by
    have h1 : ((X.card.choose 2 : ℕ) : ℚ) = X.card * (X.card - 1) / 2 := Nat.cast_choose_two ℚ X.card
    have h2 : (2 : ℚ) * (X.card.choose 2 : ℕ) = (X.card : ℚ) ^ 2 - X.card := by rw [h1]; ring
    exact_mod_cast h2
  linarith

lemma Inew_le (hX : Config X) (h7 : 7 ≤ X.card) : (Inew X : ℤ) ≤ 3 * missing X := by exact_mod_cast sum_newE_le hX h7

variable {C : V5 → V4} {z : V4}

/-- **Bound (1)**: `12 |deg| ≤ 2V² - 7V - M`. -/
theorem bound_1 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    12 * |shapeDegree X hX h5 C z| ≤ 2 * (X.card : ℤ) ^ 2 - 7 * X.card - missing X := by
  refine abs_bound hX h5 hall (k := 12) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  have d : (0 : ℤ) ≤ Surface.negF (orient X hX h5) C := Nat.cast_nonneg _
  push_cast; linarith

/-- **Bound (3)**, odd edges: `64 |deg| ≤ 9V² - 39V + 18M + 5 Odd`. -/
theorem bound_3 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    64 * |shapeDegree X hX h5 C z| ≤ 9 * (X.card : ℤ) ^ 2 - 39 * X.card + 18 * missing X + 5 * oddEdges X := by
  refine abs_bound hX h5 hall (k := 64) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have a' := rowZ hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  push_cast; linarith

/-- **Bound (6)**, edges of degree 4: `192 |deg| ≤ 32V² - 112V + 14M - 10 E4`. -/
theorem bound_6 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    192 * |shapeDegree X hX h5 C z| ≤ 32 * (X.card : ℤ) ^ 2 - 112 * X.card + 14 * missing X - 10 * E4 X := by
  refine abs_bound hX h5 hall (k := 192) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have a' := rowFb hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  push_cast; linarith

end
end Shapes
