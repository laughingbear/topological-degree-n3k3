import LeanShapes.RowT
import LeanShapes.Winding

/-!
# The inequalities (O) and (Fa), and the bounds (4), (5), (8), (9)
-/
open Finset TwoPolygons Function

namespace Shapes

lemma w3_eq (N : Fin 4 → Prop) : w3 N = (if oth N 0 = 0 then 1 else 0) - (if oth N 0 = 3 then 1 else 0) := by
  classical
  rw [oth_zero_eq]; unfold w3
  by_cases a : N 1 <;> by_cases b : N 2 <;> by_cases c : N 3 <;> simp [a, b, c]

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

open Classical in
/-- the ordered negative tetrahedra that begin with `v, u` (two for each negative tetrahedron at the edge) -/
noncomputable def negEdge (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (v u : V5) : ℤ :=
  ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v), (if f 1 = u ∧ Surface.ss (orient X hX h5) C f = -1 then 1 else 0)

lemma sum_negEdge (C : V5 → V4) (v : V5) : ∑ u ∈ X, negEdge X hX h5 C v u = negAt X hX h5 C v := by
  classical
  unfold negEdge negAt
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  have h1 : f 1 ∈ X := (mem_facets.mp (Surface.mem_flags.mp (mem_filter.mp hf).1)).1 (by simp)
  have : ∀ u ∈ X, (if f 1 = u ∧ Surface.ss (orient X hX h5) C f = -1 then (1 : ℤ) else 0)
      = if f 1 = u then (if Surface.ss (orient X hX h5) C f = -1 then 1 else 0) else 0 := fun u _ => by
    by_cases a : f 1 = u <;> simp [a]
  rw [sum_congr rfl this, sum_ite_eq X (f 1) fun _ => _, ite_eq_left h1]

open Classical in
lemma negEdge_eq (C : V5 → V4) (v u : V5) : negEdge X hX h5 C v u
    = ∑ f ∈ Surface.edgeF (surf X hX h5) v u, (if Surface.ss (orient X hX h5) C f = -1 then 1 else 0) := by
  unfold negEdge Surface.edgeF
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun f _ => by by_cases a : f 0 = v <;> by_cases b : f 1 = u <;> simp [a, b]

lemma negEdge_nonneg (C : V5 → V4) (v u : V5) : 0 ≤ negEdge X hX h5 C v u := by
  classical
  exact sum_nonneg fun f _ => by split_ifs <;> norm_num

/-- a negative tetrahedron at the edge gives two ordered ones -/
lemma negEdge_two (C : V5 → V4) (v u : V5) : negEdge X hX h5 C v u = 0 ∨ 2 ≤ negEdge X hX h5 C v u := by
  classical
  by_cases h : ∃ g ∈ Surface.edgeF (surf X hX h5) v u, Surface.ss (orient X hX h5) C g = -1
  · right
    obtain ⟨g, hg, hs⟩ := h
    obtain ⟨g1, g2, g3⟩ := Surface.mem_edgeF.mp hg
    rw [negEdge_eq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hne : g ∘ Equiv.swap 2 3 ≠ g := fun h => absurd (g1.inj (congrFun h 3)) (by decide)
    have : ({g ∘ Equiv.swap 2 3, g} : Finset (Fin 4 → V5)) ⊆
        (Surface.edgeF (surf X hX h5) v u).filter fun f => Surface.ss (orient X hX h5) C f = -1 := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact mem_filter.mpr ⟨Surface.mem_edgeF.mpr ⟨g1.perm _, g2, g3⟩, by rw [Surface.ss_perm, hs]⟩
      · exact mem_filter.mpr ⟨hg, hs⟩
    have := card_le_card this
    rw [card_pair hne] at this
    exact_mod_cast this
  · left
    push Not at h
    rw [negEdge_eq]
    exact sum_eq_zero fun f hf => ite_eq_right (h f hf)

variable {C : V5 → V4} {x z : V4} (T : Tot X C x z) (hall : (surf X hX h5).verts = X)

/-- the hole tetrahedra at `u`, by the number of negative triangles there -/
noncomputable def fanSum (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (v : V5) (hv : v ∈ X)
    (C : V5 → V4) (u : V5) (G : ℕ → ℤ) : ℤ :=
  ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then G (oth (Surface.Neg (orientE X hX h6 v hv) C v f) 0) else 0)

include T hall in
open Classical in
/-- the negative triangles of the hole at the end `u` of an edge: inner ones and border ones -/
lemma fan_neg_all {u : V5} (hu : u ∈ X) (huv : u ≠ v) : fanSum X hX h5 h6 v hv C u (fun k => k)
    = 3 * (3 * (edgeDeg X {v, u} + 2 * newAt X v u - (if EdgeOf X {v, u} then 2 else 0)) - edgeDeg X {v, u}
      + negEdge X hX h5 C v u) := by
  set o' := orientE X hX h6 v hv
  have a := Surface.sum_oth (K := surf X hX h5) (K' := surfE X hX h6 v hv) (M := Surface.Neg o' C v)
    (fun f σ i => Surface.Neg_perm o' C v f σ i) u
  have b := Surface.fan_inner (orient X hX h5) o' (K1 hX h5 h6 hv) (K2 hX h6 hv) (genV hX h6 hv T) huv
  have c := fan_card hX h5 h6 hv hall hu huv
  rw [c, ← edgeDeg_eq hX h5] at b
  have d := Surface.border_sum (orient X hX h5) o' (K1 hX h5 h6 hv) (K2 hX h6 hv) C
    fun a _ _ s => if a = u ∧ s = -1 then 1 else 0
  have e : ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u ∧ Surface.Neg o' C v f 1 then (1 : ℤ) else 0)
      = ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u ∧ Surface.NI (surf X hX h5) o' C v f 1 then (1 : ℤ) else 0)
        + negEdge X hX h5 C v u := by
    unfold negEdge
    rw [← d, sum_filter, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
      ← Surface.sum_reorder Surface.newFlags_closed (Equiv.swap 0 1)]
    refine sum_congr rfl fun f _ => ?_
    have p1 : Surface.Neg o' C v (f ∘ Equiv.swap 0 1) 1 ↔ Surface.Neg o' C v f 0 := Surface.Neg_perm o' C v f _ 1
    have p2 : Surface.NI (surf X hX h5) o' C v (f ∘ Equiv.swap 0 1) 1 ↔ Surface.NI (surf X hX h5) o' C v f 0 := Surface.NI_perm o' C f _ 1
    have p3 : (f ∘ Equiv.swap 0 1) 0 = f 1 := rfl
    simp only [p1, p2, p3]
    unfold Surface.NI
    have q : Surface.tsg o' C v f 0 = -1 ↔ Surface.Neg o' C v f 0 := Iff.rfl
    simp only [q]
    by_cases q1 : f 1 = u <;> by_cases q2 : Surface.Neg o' C v f 0 <;> by_cases q3 : Surface.Inn (surf X hX h5) v f 0 <;>
      simp [q1, q2, q3]
  change fanSum X hX h5 h6 v hv C u (fun k => k) = _ at a
  rw [a, e]
  change 2 * ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u ∧ Surface.NI (surf X hX h5) o' C v f 1 then (1 : ℤ) else 0) = _ at b
  change 2 * _ = 6 * ((edgeDeg X {v, u} : ℤ) + 2 * newAt X v u - _) - _ at b
  linarith

include T in
lemma det_edge {u : V5} (hu : u ∈ X) (huv : u ≠ v) (hv : v ∈ X) :
    ∀ a ∈ X, a ≠ v → a ≠ u → D (C v) (C u) z (C a) ≠ 0 := fun a ha h1 h2 => by
  rw [D_swap23, D_swap12, neg_neg]
  exact T.tz _ hv _ hu _ ha huv.symm h1.symm h2.symm

/-- the sum of `w3` over the hole tetrahedra at `u` -/
noncomputable def windSum (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (v : V5) (hv : v ∈ X)
    (C : V5 → V4) (u : V5) : ℤ :=
  ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then w3 (Surface.Neg (orientE X hX h6 v hv) C v f) else 0)

include T in
open Classical in
lemma wind_eq {u : V5} {w : V4} (hw : ∀ a ∈ X, a ≠ v → a ≠ u → D (C v) (C u) w (C a) ≠ 0) :
    windSum X hX h5 h6 v hv C u = 3 * ∑ f ∈ Surface.edgeF (surf X hX h5) v u,
      (if Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then Surface.ss (orient X hX h5) C f else 0) := by
  have a := Surface.fan_wind (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv)
    (genV hX h6 hv T) (u := u) (w := w) (fun f hf h0 => hw _ (flagE_mem hX h6 hv hf 1) (K2 hX h6 hv f hf 1)
      fun h => absurd (hf.inj (h.trans h0.symm)) (by decide))
  unfold windSum
  rw [a]
  unfold Surface.edgeF
  rw [sum_filter, sum_filter]
  congr 1
  exact sum_congr rfl fun f _ => by by_cases a : f 0 = v <;> by_cases b : f 1 = u <;> simp [a, b]

include T in
lemma ss_edge {u : V5} : ∀ f ∈ Surface.edgeF (surf X hX h5) v u,
    Surface.ss (orient X hX h5) C f = 1 ∨ Surface.ss (orient X hX h5) C f = -1 := by
  intro f hf
  have hf := (Surface.mem_edgeF.mp hf).1
  have m : ∀ i, f i ∈ X := fun i => by apply (mem_facets.mp hf).1; fin_cases i <;> simp
  have inj := hf.inj
  exact Surface.ss_cases _ hf (T.t4 _ (m 0) _ (m 1) _ (m 2) _ (m 3) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)))

include T in
/-- **(f)**: twice the winding number is at most (positive tetrahedra at the edge) - 1. -/
lemma wind_le {u : V5} (hv : v ∈ X) (hu : u ∈ X) (hE : EdgeOf X {v, u}) :
    2 * windSum X hX h5 h6 v hv C u ≤ 3 * (2 * edgeDeg X {v, u} - negEdge X hX h5 C v u - 2) := by
  classical
  have huv : u ≠ v := by
    rintro rfl; obtain ⟨_, _, _, h2⟩ := hE; simp at h2
  have hc : ((Surface.edgeF (surf X hX h5) v u).card : ℤ) = 2 * edgeDeg X {v, u} := by
    have := Surface.flags_at2 (surf X hX h5) huv.symm
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← edgeDeg_eq hX h5] at this
    rw [← this]; unfold Surface.edgeF; congr!
  have h3 := three_le_edgeDeg hX h5 (mem_shapeEdges.mpr hE)
  have hne : (Surface.edgeF (surf X hX h5) v u).Nonempty := by rw [← card_pos]; omega
  have hss := ss_edge hX h5 T (v := v) (u := u)
  obtain ⟨w, w1, w2⟩ := Surface.good_direction (orient X hX h5) (C := C) X
    (fun f hf i => by apply (mem_facets.mp hf).1; fin_cases i <;> simp)
    (fun a ha b hb h1 h2 h3 h4 h5 => T.t4 _ hv _ hu _ ha _ hb huv.symm h1.symm h3.symm h2.symm h4.symm h5) hne hss
  have e1 := wind_eq hX h5 h6 hv T (u := u) w1
  have e2 := wind_eq hX h5 h6 hv T (u := u) (w := -w) fun a ha h1 h2 => by
    rw [show D (C v) (C u) (-w) (C a) = - D (C v) (C u) w (C a) by simp only [D_eq, Pi.neg_apply]; ring]
    exact neg_ne_zero.mpr (w1 a ha h1 h2)
  have e3 : ∑ f ∈ Surface.edgeF (surf X hX h5) v u, (if Surface.ss (orient X hX h5) C f = 1 then (1 : ℤ) else 0)
      = 2 * edgeDeg X {v, u} - negEdge X hX h5 C v u := by
    rw [← hc, negEdge_eq, card_eq_sum_ones]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun f hf => ?_
    rcases hss f hf with e | e <;> rw [e] <;> norm_num
  rw [e3] at w2
  linarith

include T in
lemma wind_zero {u : V5} (hv : v ∈ X) (hu : u ∈ X) (huv : u ≠ v) (hE : ¬ EdgeOf X {v, u}) :
    windSum X hX h5 h6 v hv C u = 0 ∧ edgeDeg X {v, u} = 0 ∧ negEdge X hX h5 C v u = 0 := by
  classical
  have e0 : ∀ t, IsFacet X t → ¬ {v, u} ⊆ t := fun t ht h => hE ⟨t, ht, h, card_pair huv.symm⟩
  have e : Surface.edgeF (surf X hX h5) v u = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨h1, h2, h3⟩ := Surface.mem_edgeF.mp hf
    refine e0 _ (mem_facets.mp h1) ?_
    rw [← h2, ← h3]; intro w; simp; tauto
  refine ⟨?_, ?_, ?_⟩
  · rw [wind_eq hX h5 h6 hv T (det_edge T hu huv hv), e]; simp
  · unfold edgeDeg; rw [card_eq_zero, filter_eq_empty_iff]; exact fun t _ h => e0 t h.1 h.2
  · rw [negEdge_eq, e]; simp

include hall in
open Classical in
/-- (e) of the text: the hole tetrahedra with an odd number of negative triangles at `u` -/
lemma fan_odd_eq {u : V5} (hu : u ∈ X) (huv : u ≠ v) :
    fanSum X hX h5 h6 v hv C u (fun k => if Odd k then 1 else 0)
    = 12 * (edgeDeg X {v, u} + 2 * newAt X v u - (if EdgeOf X {v, u} then 2 else 0))
      - fanSum X hX h5 h6 v hv C u (fun k => k) - 2 * windSum X hX h5 h6 v hv C u := by
  have c := fan_card hX h5 h6 hv hall hu huv
  change _ = 6 * ((edgeDeg X {v, u} : ℤ) + 2 * newAt X v u - _) at c
  have : (12 : ℤ) * (edgeDeg X {v, u} + 2 * newAt X v u - (if EdgeOf X {v, u} then 2 else 0))
      = 2 * ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then (1 : ℤ) else 0) := by rw [c]; ring
  rw [this]
  unfold fanSum windSum
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : f 0 = u
  · simp only [h, ite_true]
    have := w3_oth (Surface.Neg (orientE X hX h6 v hv) C v f)
    convert this using 1; ring
  · simp [h]

/-- the sum of `w3` over the hole tetrahedra at `u` is divisible by 6 -/
lemma wind_dvd (C : V5 → V4) (u : V5) : (6 : ℤ) ∣ windSum X hX h5 h6 v hv C u := by
  refine Surface.six_dvd Surface.newFlags_closed Surface.new_inj u
    (fun f => w3 (Surface.Neg (orientE X hX h6 v hv) C v f)) fun f σ h => ?_
  rw [w3_eq, w3_eq, Surface.oth_flag (fun f σ i => Surface.Neg_perm _ C v f σ i), h]

include T hall in
/-- **Lemma 1.7 of Addendum 55**: `x₁ + x₃ ≥ i_vu`, and one more if the degree of the edge `v u` is even and it lies in no
negative tetrahedron. -/
lemma fan_odd_ge {u : V5} (hu : u ∈ X) :
    6 * (newAt X v u : ℤ) ≤ fanSum X hX h5 h6 v hv C u (fun k => if Odd k then 1 else 0) ∧
    (EdgeOf X {v, u} → ¬ Odd (edgeDeg X {v, u}) → negEdge X hX h5 C v u = 0 →
      6 * (newAt X v u : ℤ) + 6 ≤ fanSum X hX h5 h6 v hv C u (fun k => if Odd k then 1 else 0)) := by
  classical
  by_cases huv : u = v
  · subst huv
    have h0 : newAt X u u = 0 := by
      unfold newAt
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he h
      obtain ⟨⟨t, ht, het, _⟩, _⟩ := mem_newE.mp he
      exact (mem_erase.mp (ht.1 (het h))).1 rfl
    rw [h0]
    refine ⟨?_, fun hE => ?_⟩
    · refine (by norm_num : (6 : ℤ) * ((0 : ℕ) : ℤ) ≤ 0).trans (sum_nonneg fun f _ => ?_)
      dsimp only; split_ifs <;> norm_num
    · obtain ⟨_, _, _, h2⟩ := hE; simp at h2
  have a := fan_odd_eq (C := C) hX h5 h6 hv hall hu huv
  have b := fan_neg_all hX h5 h6 hv T hall hu huv
  by_cases hE : EdgeOf X {v, u}
  · have c := wind_le hX h5 h6 T hv hu hE
    rw [ite_eq_left hE] at a b
    rw [b] at a
    refine ⟨by linarith, fun _ hev hn => ?_⟩
    obtain ⟨m, hm⟩ := wind_dvd hX h5 h6 hv C u
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hev
    rw [hn, hm, hr] at c
    rw [hn, hm, hr] at a
    push_cast at a c
    omega
  · obtain ⟨c1, c2, c3⟩ := wind_zero hX h5 h6 T hv hu huv hE
    rw [ite_eq_right hE] at a b
    rw [b, c1, c2, c3] at a
    refine ⟨by push_cast at a; linarith, fun h => absurd h hE⟩

include T hall in
open Classical in
/-- **(O) at one corner** -/
lemma rowO_at : Wsum X hX h5 h6 C v hv ≤ 18 * mAt X hX h5 v - 48 + 2 * negAt X hX h5 C v
    - 6 * (X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card := by
  set o' := orientE X hX h6 v hv
  have h1 := sum_le_sum fun f (_ : f ∈ holeF X hX h5 h6 v hv) => tableO (Surface.Neg o' C v f)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.Neg o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.Neg_perm]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if Odd (oth (Surface.Neg o' C v f) i) then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag (fun f σ i => Surface.Neg_perm o' C v f σ i)]),
    neg_all hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 4 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  have h2 : 12 * ((newE X v).card : ℤ) + 6 * (X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card
      - 3 * negAt X hX h5 C v
      ≤ ∑ f ∈ holeF X hX h5 h6 v hv, (if Odd (oth (Surface.Neg o' C v f) 0) then (1 : ℤ) else 0) := by
    have e1 : (12 : ℤ) * (newE X v).card = ∑ u ∈ X, 6 * (newAt X v u : ℤ) := by
      rw [← mul_sum]; have := sum_newAt (X := X) v
      have : ∑ u ∈ X, (newAt X v u : ℤ) = 2 * (newE X v).card := by exact_mod_cast this
      rw [this]; ring
    rw [by_corner, card_filter, ← sum_negEdge, e1]
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨b1, b2⟩ := fan_odd_ge hX h5 h6 hv T hall hu
    have b3 := negEdge_nonneg hX h5 C v u
    change _ ≤ fanSum X hX h5 h6 v hv C u (fun k => if Odd k then 1 else 0)
    by_cases hh : EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})
    · rw [ite_eq_left hh]
      rcases negEdge_two hX h5 C v u with h | h
      · have := b2 hh.1 hh.2 h; linarith
      · linarith
    · rw [ite_eq_right hh]; linarith
  linarith

include T hall in
open Classical in
/-- **(Fa) at one corner** -/
lemma rowFa_at : 3 * Wsum X hX h5 h6 C v hv ≤ 48 * mAt X hX h5 v + 24 * (newE X v).card - 120 + 2 * negAt X hX h5 C v
    - 12 * (X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card := by
  set o' := orientE X hX h6 v hv
  have h1 := sum_le_sum fun f (_ : f ∈ holeF X hX h5 h6 v hv) => tableFa (Surface.Neg o' C v f)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.Neg o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.Neg_perm]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if oth (Surface.Neg o' C v f) i = 1 then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag (fun f σ i => Surface.Neg_perm o' C v f σ i)]),
    neg_all hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 6 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  have h2 : 6 * ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ) - 3 * negAt X hX h5 C v
      ≤ ∑ f ∈ holeF X hX h5 h6 v hv, (if oth (Surface.Neg o' C v f) 0 = 1 then (1 : ℤ) else 0) := by
    rw [by_corner, card_filter, ← sum_negEdge]
    push_cast
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun u hu => ?_
    have b3 := negEdge_nonneg hX h5 C v u
    have b4 : 0 ≤ ∑ f ∈ holeF X hX h5 h6 v hv,
        (if f 0 = u then (if oth (Surface.Neg o' C v f) 0 = 1 then (1 : ℤ) else 0) else 0) :=
      sum_nonneg fun f _ => by split_ifs <;> norm_num
    by_cases hh : EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4
    · rw [ite_eq_left hh]
      rcases negEdge_two hX h5 C v u with h | h
      · have huv : u ≠ v := by
          rintro rfl; obtain ⟨⟨_, _, _, h2⟩, _⟩ := hh; simp at h2
        have d1 := (fan_odd_ge hX h5 h6 hv T hall hu).2 hh.1 (by rw [hh.2]; decide) h
        have d2 := fan_neg_all hX h5 h6 hv T hall hu huv
        rw [ite_eq_left hh.1, hh.2, h] at d2
        -- every hole tetrahedron with an odd number has 1 or 3 negative triangles at `u`
        have d3 : 3 * fanSum X hX h5 h6 v hv C u (fun k => if Odd k then 1 else 0)
            - 2 * ∑ f ∈ holeF X hX h5 h6 v hv,
              (if f 0 = u then (if oth (Surface.Neg o' C v f) 0 = 1 then (1 : ℤ) else 0) else 0)
            ≤ fanSum X hX h5 h6 v hv C u (fun k => k) := by
          unfold fanSum
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_le_sum fun f _ => ?_
          by_cases h0 : f 0 = u
          · simp only [h0, ite_true]
            have := oth_le (Surface.Neg o' C v f)
            change 3 * (if Odd (oth (Surface.Neg o' C v f) 0) then (1 : ℤ) else 0) - _
              ≤ ((oth (Surface.Neg o' C v f) 0 : ℕ) : ℤ)
            generalize oth (Surface.Neg o' C v f) 0 = k at *
            interval_cases k <;> decide
          · simp [h0]
        push_cast at d2
        linarith
      · linarith
    · rw [ite_eq_right hh]; linarith
  linarith

/-! ## Sums over the corners, and the bounds -/

/-- **(O)**, times 48: `4 d ≤ E - 2V + Odd/2 + 5q/2`. -/
theorem rowO (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    192 * shapeDegree X hX h5 C z ≤ 48 * (shapeEdges X).card - 96 * X.card + 24 * oddEdges X
      + 5 * Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 1) (by norm_num) _ fun v hv => by
    rw [one_mul]; exact rowO_at hX h5 h6 hv T hall
  have e1 := sum_edges_P (X := X) fun e => ¬ Odd (edgeDeg X e)
  have e1' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card : ℤ)
      = 2 * ((shapeEdges X).filter fun e => ¬ Odd (edgeDeg X e)).card := by exact_mod_cast e1
  have e2 := card_filter_add_card_filter_not (s := shapeEdges X) (fun e => Odd (edgeDeg X e))
  have e2' : (oddEdges X : ℤ) + ((shapeEdges X).filter fun e => ¬ Odd (edgeDeg X e)).card = (shapeEdges X).card := by
    unfold oddEdges; rw [← e2]; push_cast; congr!
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_negAt, sum_const, nsmul_eq_mul] at h
  rw [e1'] at h
  linarith

/-- **(Fa)**, times 48: `12 d ≤ 4E - 5V + I - E4 + 7q/2`. -/
theorem rowFa (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {x z : V4} (T : Tot X C x z) :
    576 * shapeDegree X hX h5 C z ≤ 192 * (shapeEdges X).card + 48 * Inew X - 240 * X.card - 48 * E4 X
      + 7 * Surface.negF (orient X hX h5) C := by
  classical
  have h := degree_le_W hX h5 h6 T (k := 3) (by norm_num) _ fun v hv => rowFa_at hX h5 h6 hv T hall
  have e1 := sum_edges_P (X := X) fun e => edgeDeg X e = 4
  have e1' : ∑ v ∈ X, ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ) = 2 * E4 X := by
    unfold E4; exact_mod_cast e1
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mAt, sum_new, sum_negAt, sum_const, nsmul_eq_mul] at h
  rw [e1'] at h
  linarith

variable {C : V5 → V4} {z : V4}

/-- **Bound (4)**: `32 |deg| ≤ 5V² - 19V - 4M + Odd`. -/
theorem bound_4 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    32 * |shapeDegree X hX h5 C z| ≤ 5 * (X.card : ℤ) ^ 2 - 19 * X.card - 4 * missing X + oddEdges X := by
  refine abs_bound hX h5 hall (k := 32) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have a' := rowO hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  push_cast; linarith

/-- **Bound (5)**: `144 |deg| ≤ 24V² - 84V - 12M - 5 E4`. -/
theorem bound_5 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    144 * |shapeDegree X hX h5 C z| ≤ 24 * (X.card : ℤ) ^ 2 - 84 * X.card - 12 * missing X - 5 * E4 X := by
  refine abs_bound hX h5 hall (k := 144) (fun C x z T => ?_) hC
  have a := rowS hX h5 (by omega) hall T
  have a' := rowFa hX h5 (by omega) hall T
  have b := two_edges X
  have c := Inew_le hX h7
  push_cast; linarith

/-- **Bound (8)**: `416 |deg| ≤ 63V² - 249V + 19 Odd`. -/
theorem bound_8 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    416 * |shapeDegree X hX h5 C z| ≤ 63 * (X.card : ℤ) ^ 2 - 249 * X.card + 19 * oddEdges X := by
  have a := bound_4 hX h5 h7 hall hC
  have b := bound_3 hX h5 h7 hall hC
  linarith

/-- **Bound (9)**: `432 |deg| ≤ 72V² - 252V - 19 E4`. -/
theorem bound_9 (h7 : 7 ≤ X.card) (hall : (surf X hX h5).verts = X) (hC : General X C z) :
    432 * |shapeDegree X hX h5 C z| ≤ 72 * (X.card : ℤ) ^ 2 - 252 * X.card - 19 * E4 X := by
  have a := bound_5 hX h5 h7 hall hC
  have b := bound_6 hX h5 h7 hall hC
  linarith

end
end Shapes
