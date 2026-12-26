import LeanShapes.SixFan
import LeanShapes.SmallShapes

/-!
# The row (Fc) and the bound with `E4` and `E6`, for shapes with all edges present
`192 |deg| ≤ 32V² - 112V - 10 E4 - 5 E6` (`bound_E6`), for every shape with at least 5 corners in which all pairs of corners are
edges.  `E6` is the number of edges that lie in exactly 6 tetrahedra.
-/
open Finset TwoPolygons Function

namespace Shapes

/-- `E6`: the number of edges of degree 6 -/
noncomputable def E6 (X : Finset V5) : ℕ := ((shapeEdges X).filter fun e => edgeDeg X e = 6).card

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card)

lemma all_pairs (hM : missing X = 0) {p q : V5} (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) : EdgeOf X {p, q} := by
  classical
  by_contra h
  have : ({p, q} : Finset V5) ∈ (X.powersetCard 2).filter fun e => ¬ EdgeOf X e :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq), card_pair hpq⟩, h⟩
  have h0 : ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e) = ∅ := by
    rw [← card_eq_zero, ← hM]; unfold missing; congr!
  rw [h0] at this; exact notMem_empty _ this

lemma no_new (hM : missing X = 0) (v : V5) : newE X v = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_newE.mp he
  obtain ⟨hs, hc⟩ := newE_sub he
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hc
  exact h2 (all_pairs hM (hs (by simp)) (hs (by simp)) hpq)

variable {C : V5 → V4} {x z : V4}

open Classical in
/-- 6 times the number of tetrahedra in the fan of `(v,u)` with exactly one negative inner side -/
noncomputable def oneFan (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (C : V5 → V4) (v u : V5) : ℤ :=
  if hv : v ∈ X then ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then
    (if oth (Surface.NI (surf X hX h5) (orientE X hX h6 v hv) C v f) 0 = 1 then (1 : ℤ) else 0) else 0) else 0

lemma oneFan_nonneg (v u : V5) : 0 ≤ oneFan X hX h5 h6 C v u := by
  classical
  unfold oneFan
  split_ifs with hv
  · exact sum_nonneg fun f _ => by split_ifs <;> norm_num
  · exact le_rfl

/-- an edge of degree 6 whose fan has no such tetrahedron has a middle tetrahedron -/
lemma middle (hall : (surf X hX h5).verts = X) (hM : missing X = 0) (T : Tot X C x z) {v u : V5} (hv : v ∈ X) (hu : u ∈ X)
    (huv : u ≠ v) (hd : edgeDeg X {v, u} = 6) (h0 : oneFan X hX h5 h6 C v u < 6) :
    ∃ a x b y c z, HexAt X v u a x b y c z := by
  classical
  have hE := all_pairs hM hv hu huv.symm
  set K := surf X hX h5 with hK
  set o' := orientE X hX h6 v hv with ho'
  have p1 : ∀ f (σ : Equiv.Perm (Fin 4)) i, Surface.NI K o' C v (f ∘ σ) i ↔ Surface.NI K o' C v f (σ i) := fun f σ i =>
    Surface.NI_perm o' C f σ i
  have eq1 : oneFan X hX h5 h6 C v u = ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then
      (if oth (Surface.NI K o' C v f) 0 = 1 then (1 : ℤ) else 0) else 0) := by unfold oneFan; rw [dite_eq_left hv]
  -- no tetrahedron with exactly one
  have none : ∀ f ∈ holeF X hX h5 h6 v hv, f 0 = u → oth (Surface.NI K o' C v f) 0 ≠ 1 := by
    intro f hf hfu h1
    obtain ⟨k, hk⟩ := Surface.six_dvd (S := holeF X hX h5 h6 v hv) Surface.newFlags_closed Surface.new_inj u
      (fun f => if oth (Surface.NI K o' C v f) 0 = 1 then (1 : ℤ) else 0)
      (fun f σ h => by rw [Surface.oth_flag p1, h])
    have pos : (0 : ℤ) < ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then
        (if oth (Surface.NI K o' C v f) 0 = 1 then (1 : ℤ) else 0) else 0) :=
      sum_pos' (fun g _ => by split_ifs <;> norm_num) ⟨f, hf, by rw [ite_eq_left hfu, ite_eq_left h1]; norm_num⟩
    rw [eq1] at h0
    omega
  have hs := fan_neg hX h5 h6 hv T hall hu hE
  have hn0 : newAt X v u = 0 := by unfold newAt; rw [no_new hM]; simp
  rw [hd, hn0] at hs
  have od := Surface.odd_fan p1 u (s := 3) (by rw [hs]; norm_num) (by decide)
  obtain ⟨f, hf, hfu, ho⟩ : ∃ f ∈ holeF X hX h5 h6 v hv, f 0 = u ∧ Odd (oth (Surface.NI K o' C v f) 0) := by
    by_contra! hh
    rw [sum_eq_zero] at od
    · norm_num at od
    · intro f hf
      by_cases e : f 0 = u
      · rw [ite_eq_left e, ite_eq_right (Nat.not_odd_iff_even.mpr (Nat.not_odd_iff_even.mp (by simpa using hh f hf e)))]
      · rw [ite_eq_right e]
  have h3 : oth (Surface.NI K o' C v f) 0 = 3 := by
    have a := oth_le (Surface.NI K o' C v f)
    have b := none f hf hfu
    obtain ⟨r, hr⟩ := ho
    omega
  rw [oth_zero_eq] at h3
  have n1 : Surface.NI K o' C v f 1 := by by_contra h; rw [ite_eq_right h] at h3; split_ifs at h3 <;> omega
  have n2 : Surface.NI K o' C v f 2 := by by_contra h; rw [ite_eq_right h] at h3; split_ifs at h3 <;> omega
  have n3 : Surface.NI K o' C v f 3 := by by_contra h; rw [ite_eq_right h] at h3; split_ifs at h3 <;> omega
  obtain ⟨m1, m2⟩ := Surface.mem_new.mp hf
  have m1' := mem_facets.mp m1
  have m2' : ¬ IsFacet X {f 0, f 1, f 2, f 3} := fun hh => m2 (mem_facets.mpr hh)
  have key : ∀ (i : Fin 4) (S : Finset V5), Surface.NI K o' C v f i →
      ({update f i v 0, update f i v 1, update f i v 2, update f i v 3} : Finset V5) = S → ¬ IsFacet X S := by
    intro i S hi e hh
    exact hi.1 (mem_facets.mpr (by rw [e]; exact hh))
  rw [hfu] at m1' m2'
  have r1 : ¬ IsFacet X {v, u, f 2, f 3} := key 1 _ n1 (by
    simp only [update, eq_rec_constant, dite_eq_ite, Fin.reduceEq, ite_false, ite_true, hfu]; exact insert_comm _ _ _)
  have r2 : ¬ IsFacet X {v, u, f 3, f 1} := key 2 _ n2 (by
    simp only [update, eq_rec_constant, dite_eq_ite, Fin.reduceEq, ite_false, ite_true, hfu]
    ext w; simp only [mem_insert, mem_singleton]; tauto)
  have r3 : ¬ IsFacet X {v, u, f 1, f 2} := key 3 _ n3 (by
    simp only [update, eq_rec_constant, dite_eq_ite, Fin.reduceEq, ite_false, ite_true, hfu]
    ext w; simp only [mem_insert, mem_singleton]; tauto)
  obtain ⟨x, y, z, H⟩ := hexAt hX h5 h6 hv hall hu huv hd hE (no_new hM v) ⟨m1', m2'⟩ r3 r1 r2
  exact ⟨_, _, _, _, _, _, H⟩

/-- **Lemma 2.6 of Addendum 55 for shapes with all edges**: the two fans of an edge of degree 6 contain together a tetrahedron with
exactly one negative inner side. -/
lemma oneFan_six (hall : (surf X hX h5).verts = X) (hM : missing X = 0) (T : Tot X C x z) {v u : V5} (hv : v ∈ X) (hu : u ∈ X)
    (huv : u ≠ v) (hd : edgeDeg X {v, u} = 6) : 6 ≤ oneFan X hX h5 h6 C v u + oneFan X hX h5 h6 C u v := by
  by_contra! hh
  have a := oneFan_nonneg hX h5 h6 (C := C) v u
  have b := oneFan_nonneg hX h5 h6 (C := C) u v
  obtain ⟨_, _, _, _, _, _, H⟩ := middle hX h5 h6 hall hM T hv hu huv hd (by linarith)
  obtain ⟨_, _, _, _, _, _, H'⟩ := middle hX h5 h6 hall hM T hu hv huv.symm (by rw [pair_comm]; exact hd) (by linarith)
  exact no_two_middles hX h6 (fun p hp q hq h => all_pairs hM hp hq h) hv hu H H'

lemma oneFan_four (hall : (surf X hX h5).verts = X) (hM : missing X = 0) (T : Tot X C x z) {v u : V5} (hv : v ∈ X) (hu : u ∈ X)
    (huv : u ≠ v) (hd : edgeDeg X {v, u} = 4) : 6 ≤ oneFan X hX h5 h6 C v u := by
  classical
  unfold oneFan; rw [dite_eq_left hv]
  refine Surface.one_fan (fun f σ i => Surface.NI_perm _ C f σ i) u ?_
  have hn0 : newAt X v u = 0 := by unfold newAt; rw [no_new hM]; simp
  rw [fan_neg hX h5 h6 hv T hall hu (all_pairs hM hv hu huv.symm), hd, hn0]; norm_num

/-- the sum over the hole of one corner -/
lemma rowFc_at (hall : (surf X hX h5).verts = X) (T : Tot X C x z) {v : V5} (hv : v ∈ X) :
    6 * Wsum X hX h5 h6 C v hv ≤ 96 * mAt X hX h5 v + 48 * (newE X v).card - 240 - 4 * ∑ u ∈ X, oneFan X hX h5 h6 C v u := by
  classical
  set K := surf X hX h5
  set o' := orientE X hX h6 v hv
  have h0 : ∀ f ∈ holeF X hX h5 h6 v hv, 6 * cP (Surface.Neg o' C v f) ≤
      6 - 2 * ∑ i, (if Surface.NI K o' C v f i then (1 : ℤ) else 0)
        - ∑ i, (if oth (Surface.NI K o' C v f) i = 1 then (1 : ℤ) else 0) := fun f _ =>
    tableFb (Surface.Neg o' C v f) (Surface.NI K o' C v f) fun _ h => h.2
  have h1 := sum_le_sum h0
  have p1 : ∀ f (σ : Equiv.Perm (Fin 4)) i, Surface.NI K o' C v (f ∘ σ) i ↔ Surface.NI K o' C v f (σ i) := fun f σ i =>
    Surface.NI_perm o' C f σ i
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.NI K o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [p1]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if oth (Surface.NI K o' C v f) i = 1 then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag p1]), neg_inner hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 6 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  have h2 : ∑ f ∈ holeF X hX h5 h6 v hv, (if oth (Surface.NI K o' C v f) 0 = 1 then (1 : ℤ) else 0)
      = ∑ u ∈ X, oneFan X hX h5 h6 C v u := by
    rw [by_corner]
    refine sum_congr rfl fun u _ => ?_
    unfold oneFan; rw [dite_eq_left hv]
  rw [h2] at h1
  linarith

/-- **(Fc)** for shapes with all edges, times 96: `12 d ≤ 4E - 5V - E4 - E6/2 + 3q/2`. -/
theorem rowFc (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) (hM : missing X = 0) (T : Tot X C x z) :
    1152 * shapeDegree X hX h5 C z ≤ 384 * (shapeEdges X).card - 480 * X.card - 96 * E4 X - 48 * E6 X
      + 6 * Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 6) (by norm_num) _ fun v hv => rowFc_at hX h5 h6 hall T hv
  have e4 := sum_edges_P (X := X) fun e => edgeDeg X e = 4
  have e6 := sum_edges_P (X := X) fun e => edgeDeg X e = 6
  have e4' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ) = 2 * E4 X := by
    unfold E4; exact_mod_cast e4
  have e6' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 6).card : ℤ) = 2 * E6 X := by
    unfold E6; exact_mod_cast e6
  have two : ∀ v ∈ X, ∀ u ∈ X, 12 * (if EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4 then (1 : ℤ) else 0)
      + 6 * (if EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 6 then (1 : ℤ) else 0)
      ≤ oneFan X hX h5 h6 C v u + oneFan X hX h5 h6 C u v := by
    intro v hv u hu
    have a := oneFan_nonneg hX h5 h6 (C := C) v u
    have b := oneFan_nonneg hX h5 h6 (C := C) u v
    by_cases hE : EdgeOf X {v, u}
    · have huv : u ≠ v := by rintro rfl; obtain ⟨_, _, _, h2⟩ := hE; simp at h2
      by_cases d4 : edgeDeg X {v, u} = 4
      · have a := oneFan_four hX h5 h6 hall hM T hv hu huv d4
        have b := oneFan_four hX h5 h6 hall hM T hu hv huv.symm (by rw [pair_comm]; exact d4)
        simp [hE, d4]; linarith
      · by_cases d6 : edgeDeg X {v, u} = 6
        · have a := oneFan_six hX h5 h6 hall hM T hv hu huv d6
          simp [hE, d6]; linarith
        · simp [d4, d6]; linarith
    · simp [hE]; linarith
  have s := sum_le_sum fun v hv => sum_le_sum (two v hv)
  have sw : ∑ v ∈ X, ∑ u ∈ X, oneFan X hX h5 h6 C u v = ∑ v ∈ X, ∑ u ∈ X, oneFan X hX h5 h6 C v u := sum_comm
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at s
  have c4 : ∀ v, ∑ u ∈ X, (if EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4 then (1 : ℤ) else 0)
      = ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ) := fun v => by rw [card_filter]; push_cast; rfl
  have c6 : ∀ v, ∑ u ∈ X, (if EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 6 then (1 : ℤ) else 0)
      = ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 6).card : ℤ) := fun v => by rw [card_filter]; push_cast; rfl
  simp only [c4, c6] at s
  rw [e4', e6', sw] at s
  have n0 : ∀ v, ((newE X v).card : ℤ) = 0 := fun v => by rw [no_new hM]; simp
  simp only [n0, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_const, nsmul_eq_mul, sum_const_zero, mul_zero] at h
  linarith

/-- **The bound (12) of Addendum 55**: if all pairs of corners are edges, `192 |deg| ≤ 32V² - 112V - 10 E4 - 5 E6`, for every
shape with at least 5 corners. -/
theorem bound_E6 (hall : (surf X hX h5).verts = X) (hM : missing X = 0) {C : V5 → V4} {z : V4} (hC : General X C z) :
    192 * |shapeDegree X hX h5 C z| ≤ 32 * (X.card : ℤ) ^ 2 - 112 * X.card - 10 * E4 X - 5 * E6 X := by
  have b := two_edges X
  have hM' : (missing X : ℤ) = 0 := by exact_mod_cast hM
  rcases Nat.lt_or_ge X.card 6 with h | h6
  · -- 5 corners: every edge has degree 3
    have hc : X.card = 5 := by omega
    have d := simplex_degree hX h5 hc hC
    have a1 := E3_ge hX h5 hall
    have a4 := edges_add_missing X
    have c5 : Nat.choose 5 2 = 10 := rfl
    have a5 : E3 X + E4 X + E6 X ≤ (shapeEdges X).card := by
      classical
      unfold E3 E4 E6
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
      · rw [disjoint_left]; intro e h1 h2
        have b := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1 | h1 <;> have a := (mem_filter.mp h1).2 <;> omega
      · rw [disjoint_left]; intro e h1 h2
        have a := (mem_filter.mp h1).2
        have b := (mem_filter.mp h2).2
        omega
    rw [hc, c5] at a4
    rw [hc] at a1 ⊢
    push_cast; omega
  · refine abs_bound hX h5 hall (k := 192) (fun C x z T => ?_) hC
    have r1 := rowS hX h5 h6 hall T
    have r2 := rowFc hX h5 h6 hall hM T
    have hI : (Inew X : ℤ) = 0 := by unfold Inew; simp [no_new hM]
    push_cast; linarith

/-- The bound (12) in two weaker forms: with `E6` alone, and with `E4` and `E6`. -/
theorem bound_R6 (hall : (surf X hX h5).verts = X) (hM : missing X = 0) {C : V5 → V4} {z : V4} (hC : General X C z) :
    48 * |shapeDegree X hX h5 C z| ≤ 8 * (X.card : ℤ) ^ 2 - 28 * X.card - E6 X ∧
    288 * |shapeDegree X hX h5 C z| ≤ 48 * (X.card : ℤ) ^ 2 - 168 * X.card - 10 * E4 X - 5 * E6 X := by
  have h := bound_E6 hX h5 hall hM hC
  have a : (0 : ℤ) ≤ E4 X := Nat.cast_nonneg _
  have b : (0 : ℤ) ≤ E6 X := Nat.cast_nonneg _
  have c := abs_nonneg (shapeDegree X hX h5 C z)
  constructor <;> linarith

end
end Shapes
