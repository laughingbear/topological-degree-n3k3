import LeanShapes.HoleCount
import LeanShapes.EdgeNumbers

/-!
# The exact numbers of the hole of a convex shape
`v` is a corner of `X`, `m` the number of edges at `v`, `newE X v` the NEW EDGES at `v`: the pairs that become edges when `v`
is removed.  The hole has `m - 3 + |newE X v|` tetrahedra (text: (a)), `m - 4 + 2|newE X v|` inner triangles ((b)), and at the
end `u` of an edge `vu` of degree `k` it has `k - 2 + 2 i_vu` tetrahedra ((c)), `i_vu` = number of new edges at `u`.
Also: the number of removed corners that turn a missing pair into an edge is at most 3 if there are at least 7 corners.
-/
open Finset TwoPolygons Function

namespace Shapes

open Classical in
/-- the NEW EDGES at `v`: pairs of corners that are edges of `X ∖ v` but not of `X` -/
noncomputable def newE (X : Finset V5) (v : V5) : Finset (Finset V5) :=
  (X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

lemma mem_newE {e : Finset V5} : e ∈ newE X v ↔ EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e := by
  classical
  unfold newE
  rw [mem_filter, mem_powersetCard, and_iff_right_iff_imp]
  rintro ⟨⟨t, ht, het, h2⟩, _⟩
  exact ⟨(het.trans ht.1).trans (erase_subset _ _), h2⟩

/-- the surface after `v` has been removed -/
noncomputable abbrev surfE (X : Finset V5) (hX : Config X) (h6 : 6 ≤ X.card) (v : V5) (hv : v ∈ X) : Surface V5 :=
  surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)

include hX h5 in
/-- An edge without `v` lies in a tetrahedron without `v`. -/
lemma edge_keep {e : Finset V5} (he : EdgeOf X e) (hve : v ∉ e) : EdgeOf (X.erase v) e := by
  obtain ⟨t, ht, het, h2⟩ := he
  obtain ⟨t', ht', het', hvt'⟩ : ∃ t', IsFacet X t' ∧ e ⊆ t' ∧ v ∉ t' := by
    by_cases hvt : v ∈ t
    · obtain ⟨a1, a2, _, a4⟩ := across_spec hX h5 ht hvt
      exact ⟨_, a1, fun x hx => a2 (mem_erase.mpr ⟨fun h => hve (h ▸ hx), het hx⟩), a4⟩
    · exact ⟨t, ht, het, hvt⟩
  obtain ⟨b1, b2, y, b3, b4⟩ := ht'
  exact ⟨t', ⟨fun z hz => mem_erase.mpr ⟨fun h => hvt' (h ▸ hz), b1 hz⟩, b2, y, b3,
    fun z hz => b4 z (mem_erase.mp hz).2⟩, het', h2⟩

/-- The edges of `X ∖ v`: the edges of `X` without `v`, and the new edges. -/
lemma edges_erase : (surfE X hX h6 v hv).edges
    = ((surf X hX h5).edges.filter fun e => v ∉ e) ∪ newE X v := by
  classical
  ext e
  rw [mem_union, mem_filter, mem_newE, mem_edges_surf, mem_edges_surf]
  constructor
  · intro h
    by_cases hE : EdgeOf X e
    · obtain ⟨t, ht, het, _⟩ := h
      exact Or.inl ⟨hE, fun hh => (mem_erase.mp (ht.1 (het hh))).1 rfl⟩
    · exact Or.inr ⟨h, hE⟩
  · rintro (⟨h1, h2⟩ | h)
    · exact edge_keep hX h5 h1 h2
    · exact h.1

lemma edges_erase_disj : Disjoint ((surf X hX h5).edges.filter fun e => v ∉ e) (newE X v) := by
  rw [disjoint_left]
  intro e h1 h2
  exact (mem_newE.mp h2).2 (mem_edges_surf.mp (mem_filter.mp h1).1)

/-- The tetrahedra that stay are those without `v`. -/
lemma common_facets {t : Finset V5} :
    (t ∈ (surfE X hX h6 v hv).facets ∧ t ∈ (surf X hX h5).facets) ↔ (t ∈ (surf X hX h5).facets ∧ v ∉ t) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => (mem_erase.mp ((mem_facets.mp h1).1 h)).1 rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b1, b2, y, b3, b4⟩ := mem_facets.mp h1
    exact ⟨mem_facets.mpr ⟨fun z hz => mem_erase.mpr ⟨fun h => h2 (h ▸ hz), b1 hz⟩, b2, y, b3,
      fun x hx => b4 x (mem_erase.mp hx).2⟩, h1⟩

/-- `(tetrahedra at u) + 4 = 2 (edges at u)` -/
lemma corner_edges {Y : Finset V5} (hY : Config Y) (hY5 : 5 ≤ Y.card) {u : V5} (hu : u ∈ (surf Y hY hY5).verts) :
    ((surf Y hY hY5).facets.filter fun t => u ∈ t).card + 4 = 2 * ((surf Y hY hY5).edges.filter fun e => u ∈ e).card := by
  classical
  obtain ⟨t, ht, hut⟩ := Surface.mem_verts.mp hu
  have a := corner_count hY hY5 ⟨t, (mem_star hY hY5).mpr ⟨mem_facets.mp ht, singleton_subset_iff.mpr hut⟩⟩
  rw [nbrs_card, ← a]
  congr 2
  ext t; rw [mem_filter, mem_star, mem_facets, singleton_subset_iff]

open Classical in
/-- **(a)**: the hole has exactly `m - 3 + |newE|` tetrahedra. -/
lemma new_card (hall : (surf X hX h5).verts = X) :
    ((Surface.newFlags (surf X hX h5) (surfE X hX h6 v hv)).card : ℤ)
      = 24 * (((surf X hX h5).edges.filter fun e => v ∈ e).card + (newE X v).card - 3) := by
  set K := surf X hX h5 with hK
  set K' := surfE X hX h6 v hv with hK'
  have a1 : ((Surface.newFlags K K').card : ℤ) = 24 * (K'.facets.filter fun t => ¬ t ∈ K.facets).card := by
    rw [← card_flags_filter K' fun t => ¬ t ∈ K.facets]; unfold Surface.newFlags; congr!
  have a2 := card_filter_add_card_filter_not (s := K'.facets) (fun t => t ∈ K.facets)
  have a3 := card_filter_add_card_filter_not (s := K.facets) (fun t => v ∈ t)
  have a4 : K'.facets.filter (fun t => t ∈ K.facets) = K.facets.filter fun t => ¬ v ∈ t := by
    ext t; rw [mem_filter, mem_filter]; exact common_facets hX h5 h6 hv
  have a6 : (K.facets.filter fun t => v ∈ t).card + 4 = 2 * (K.edges.filter fun e => v ∈ e).card :=
    corner_edges hX h5 (u := v) (by rw [hall]; exact hv)
  have a8 := euler hX h5
  have a9 := euler (hX.mono (erase_subset v X)) (erase_card5 h6 hv)
  rw [verts_erase hX h6 hv hall, card_erase_of_mem hv] at a9
  rw [hall] at a8
  have b1 : K'.edges.card = (K.edges.filter fun e => ¬ v ∈ e).card + (newE X v).card := (congrArg card (edges_erase hX h5 h6 hv)).trans
    (card_union_of_disjoint (edges_erase_disj hX h5))
  have b2 := card_filter_add_card_filter_not (s := K.edges) (fun e => v ∈ e)
  rw [a4] at a2
  change K'.edges.card = K'.facets.card + _ at a9
  change K.edges.card = K.facets.card + _ at a8
  rw [a1]
  omega

open Classical in
/-- **(c)**: the hole tetrahedra at the corner `u`. -/
lemma fan_card (hall : (surf X hX h5).verts = X) {u : V5} (hu : u ∈ X) (huv : u ≠ v) :
    ∑ f ∈ Surface.newFlags (surf X hX h5) (surfE X hX h6 v hv), (if f 0 = u then (1 : ℤ) else 0)
      = 6 * (edgeDeg X {v, u} + 2 * ((newE X v).filter fun e => u ∈ e).card - (if EdgeOf X {v, u} then 2 else 0)) := by
  set K := surf X hX h5 with hK
  set K' := surfE X hX h6 v hv with hK'
  have hK'v : K'.verts = X.erase v := verts_erase hX h6 hv hall
  have a1 : ∑ f ∈ Surface.newFlags K K', (if f 0 = u then (1 : ℤ) else 0)
      = 6 * (K'.facets.filter fun t => ¬ t ∈ K.facets ∧ u ∈ t).card := by
    rw [← Surface.flags_at K' (fun t => ¬ t ∈ K.facets) u]; unfold Surface.newFlags; congr!
  have a2 := card_filter_add_card_filter_not (s := K'.facets.filter fun t => u ∈ t) (fun t => t ∈ K.facets)
  have a3 := card_filter_add_card_filter_not (s := K.facets.filter fun t => u ∈ t) (fun t => v ∈ t)
  have a4 : (K'.facets.filter fun t => u ∈ t).filter (fun t => t ∈ K.facets)
      = (K.facets.filter fun t => u ∈ t).filter fun t => ¬ v ∈ t := by
    ext t
    have := common_facets hX h5 h6 hv (t := t)
    simp only [mem_filter]
    tauto
  have a5 : (K'.facets.filter fun t => u ∈ t).filter (fun t => ¬ t ∈ K.facets)
      = K'.facets.filter fun t => ¬ t ∈ K.facets ∧ u ∈ t := by
    ext t; simp only [mem_filter]; tauto
  have a5' : (K.facets.filter fun t => u ∈ t).filter (fun t => v ∈ t) = K.facets.filter fun t => {v, u} ⊆ t := by
    ext t; simp only [mem_filter, insert_subset_iff, singleton_subset_iff]; tauto
  have a6 := corner_edges hX h5 (u := u) (by rw [hall]; exact hu)
  have a7 := corner_edges (hX.mono (erase_subset v X)) (erase_card5 h6 hv) (u := u)
    (by change u ∈ K'.verts; rw [hK'v]; exact mem_erase.mpr ⟨huv, hu⟩)
  -- edges at `u`
  have b1 : (K'.edges.filter fun e => u ∈ e).card = ((K.edges.filter fun e => u ∈ e).filter fun e => ¬ v ∈ e).card
      + ((newE X v).filter fun e => u ∈ e).card := by
    have : K'.edges = _ := edges_erase hX h5 h6 hv
    rw [this, filter_union, card_union_of_disjoint (disjoint_filter_filter (edges_erase_disj hX h5))]
    congr 2
    ext e; simp only [mem_filter]; tauto
  have b2 := card_filter_add_card_filter_not (s := K.edges.filter fun e => u ∈ e) (fun e => v ∈ e)
  have b3 : ((K.edges.filter fun e => u ∈ e).filter fun e => v ∈ e).card = if EdgeOf X {v, u} then 1 else 0 := by
    have : (K.edges.filter fun e => u ∈ e).filter (fun e => v ∈ e) = if EdgeOf X {v, u} then {{v, u}} else ∅ := by
      ext e
      have hs : ∀ e : Finset V5, e.card = 2 → u ∈ e → v ∈ e → e = {v, u} := fun e h2 h3 h4 =>
        (eq_of_subset_of_card_le (insert_subset h4 (singleton_subset_iff.mpr h3)) (by rw [h2, card_pair huv.symm])).symm
      split_ifs with h
      · simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact hs e (Surface.edges_card h1) h2 h3
        · rintro rfl; exact ⟨⟨mem_edges_surf.mpr h, by simp⟩, by simp⟩
      · simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, h3⟩
        have := hs e (Surface.edges_card h1) h2 h3
        exact h (this ▸ mem_edges_surf.mp h1)
    rw [this]; split_ifs <;> simp
  have c : edgeDeg X {v, u} = (K.facets.filter fun t => {v, u} ⊆ t).card := edgeDeg_eq hX h5 _
  rw [a4, a5] at a2
  rw [a5', ← c] at a3
  change (K'.facets.filter fun t => u ∈ t).card + 4 = 2 * (K'.edges.filter fun e => u ∈ e).card at a7
  change (K.facets.filter fun t => u ∈ t).card + 4 = 2 * (K.edges.filter fun e => u ∈ e).card at a6
  rw [a1]
  split_ifs at b3 ⊢ <;> omega

/-- the ordered tetrahedra of `X` that begin with `v` -/
lemma star_flags (hall : (surf X hX h5).verts = X) (hv : v ∈ X) :
    (((surf X hX h5).flags.filter fun f => f 0 = v).card : ℤ)
      = 6 * (2 * ((surf X hX h5).edges.filter fun e => v ∈ e).card - 4) := by
  classical
  have a := Surface.flags_at (surf X hX h5) (fun _ => True) v
  have b := corner_edges hX h5 (u := v) (by rw [hall]; exact hv)
  simp only [filter_true, true_and] at a
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at a
  rw [a]; omega

/-! ## A missing pair becomes an edge for at most three choices of the removed corner -/

/-- **At most 3** (for at least 7 corners): four functions, one for each removed corner, live in a 3-dimensional space; the
positive part of a relation between them shows that the pair is an edge. -/
lemma missing_le_three (hX : Config X) (h7 : 7 ≤ X.card) {e : Finset V5} (he : e ⊆ X) (h2 : e.card = 2)
    (hno : ¬ EdgeOf X e) [DecidablePred fun v => EdgeOf (X.erase v) e] :
    (X.filter fun v => EdgeOf (X.erase v) e).card ≤ 3 := by
  classical
  have out : ∀ v ∈ X.filter (fun v => EdgeOf (X.erase v) e), v ∈ X \ e := by
    intro v hv
    obtain ⟨hv, t, ht, het, _⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hv, fun h => (mem_erase.mp (ht.1 (het h))).1 rfl⟩
  by_contra! hbig
  obtain ⟨S, hS, hS4⟩ := exists_subset_card_eq (show 4 ≤ (X.filter fun v => EdgeOf (X.erase v) e).card by omega)
  have hSX : S ⊆ X \ e := fun v hv => out v (hS hv)
  have ex : ∀ v : S, ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ e, y x = 0) ∧ ∀ x ∈ X, x ∉ e → x ≠ v → 0 < y x := by
    intro v
    obtain ⟨_, t, ht, het, _⟩ := mem_filter.mp (hS v.2)
    obtain ⟨y, h1, h2⟩ := (hX.mono (erase_subset _ _)).sub_facet ht het
    exact ⟨y, h1, fun x hx hxe hxv => h2 x (mem_erase.mpr ⟨hxv, hx⟩) hxe⟩
  choose y y0 yp using ex
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (X \ e).card by rw [card_sdiff_of_subset he]; omega)
  obtain ⟨p, q, r, _, _, _, rfl⟩ := card_eq_three.mp hT3
  have hdis : Disjoint e {p, q, r} := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hT h2)).2 h1
  have hU5 : (e ∪ {p, q, r}).card = 5 := by rw [card_union_of_disjoint hdis, h2, hT3]
  have hUX : e ∪ {p, q, r} ⊆ X := union_subset he fun x hx => (mem_sdiff.mp (hT hx)).1
  let G : S → Fin 3 → ℝ := fun v => ![y v p, y v q, y v r]
  have hdep : ¬ LinearIndependent ℝ G := fun h => by
    have := h.fintype_card_le_finrank
    simp [hS4] at this
  obtain ⟨g, hg, v0, hv0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨g, hg, v0, hv0⟩ : ∃ g : S → ℝ, ∑ v, g v • G v = 0 ∧ ∃ v0, 0 < g v0 := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨fun v => - g v, by simp only [neg_smul, sum_neg_distrib, hg, neg_zero], v0, neg_pos.mpr h⟩
    · exact ⟨g, hg, v0, h⟩
  have rel : ∑ v, g v • y v = 0 := by
    refine hX.form_ext hUX hU5 fun x hx => ?_
    rw [LinearMap.sum_apply]; simp only [LinearMap.smul_apply, smul_eq_mul]
    rcases mem_union.mp hx with hx | hx
    · exact sum_eq_zero fun v _ => by rw [y0 v x hx, mul_zero]
    · have c0 := congrFun hg 0
      have c1 := congrFun hg 1
      have c2 := congrFun hg 2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G, Matrix.cons_val] at c0 c1 c2
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [c0, c1, c2]
  have relx : ∀ x, ∑ v, g v * y v x = 0 := fun x => by
    have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x) rel
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using this
  obtain ⟨v1, hv1⟩ : ∃ v1, g v1 < 0 := by
    by_contra! hh
    obtain ⟨x, hx⟩ : ((X \ e) \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hSX, card_sdiff_of_subset he]; omega
    obtain ⟨hx, hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hxX, hxe⟩ := mem_sdiff.mp hx
    have pp : ∀ v : S, 0 < y v x := fun v => yp v x hxX hxe fun h => hxS (h ▸ v.2)
    have : 0 < ∑ v, g v * y v x := sum_pos' (fun v _ => mul_nonneg (hh v) (pp v).le) ⟨v0, mem_univ _, mul_pos hv0 (pp v0)⟩
    rw [relx x] at this; exact lt_irrefl _ this
  apply hno
  refine edge_of_form hX (by omega) he h2 (y := ∑ v ∈ univ.filter (fun v => 0 < g v), g v • y v) (fun x hx => ?_)
    fun x hx hxe => ?_
  · rw [LinearMap.sum_apply]; exact sum_eq_zero fun v _ => by rw [LinearMap.smul_apply, y0 v x hx, smul_zero]
  · rw [LinearMap.sum_apply]; simp only [LinearMap.smul_apply, smul_eq_mul]
    by_cases hxS : ∃ v : S, 0 < g v ∧ x = v
    · obtain ⟨v2, h1, rfl⟩ := hxS
      have sp := sum_filter_add_sum_filter_not univ (fun v => 0 < g v) (fun v => g v * y v v2)
      rw [relx] at sp
      have : ∑ v ∈ univ.filter (fun v => ¬ 0 < g v), g v * y v v2 < 0 := by
        have pp : ∀ v ∈ univ.filter (fun v => ¬ 0 < g v), 0 < y v v2 := fun v hv =>
          yp v _ hx hxe fun h => (mem_filter.mp hv).2 (by rw [← Subtype.ext h]; exact h1)
        rw [← neg_pos, ← sum_neg_distrib]
        have m1 : v1 ∈ univ.filter (fun v => ¬ 0 < g v) := mem_filter.mpr ⟨mem_univ _, not_lt.mpr hv1.le⟩
        refine sum_pos' (fun v hv => ?_) ⟨v1, m1, ?_⟩
        · rw [← neg_mul]; exact mul_nonneg (neg_nonneg.mpr (not_lt.mp (mem_filter.mp hv).2)) (pp v hv).le
        · rw [← neg_mul]; exact mul_pos (neg_pos.mpr hv1) (pp v1 m1)
      linarith
    · push Not at hxS
      exact sum_pos (fun v hv => mul_pos (mem_filter.mp hv).2 (yp v x hx hxe (hxS v (mem_filter.mp hv).2)))
        ⟨v0, mem_filter.mpr ⟨mem_univ _, hv0⟩⟩

/-- **`I ≤ 3M`** for at least 7 corners: the sum of the numbers of new edges is at most 3 times the number of missing edges. -/
lemma sum_newE_le (hX : Config X) (h7 : 7 ≤ X.card) : ∑ v ∈ X, (newE X v).card ≤ 3 * missing X := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
    (t := (X.powersetCard 2).filter fun e => ¬ EdgeOf X e) (fun v e => EdgeOf (X.erase v) e)
  have a : ∀ v ∈ X, (newE X v).card
      = (bipartiteAbove (fun v e => EdgeOf (X.erase v) e) ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e) v).card := by
    intro v _
    congr 1; ext e; rw [mem_newE]; simp only [bipartiteAbove, mem_filter, mem_powersetCard]
    refine ⟨fun h => ⟨⟨?_, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    obtain ⟨t, ht, het, h2⟩ := h.1
    exact ⟨(het.trans ht.1).trans (erase_subset _ _), h2⟩
  rw [sum_congr rfl a, h, mul_comm]
  refine (sum_le_card_nsmul _ _ 3 fun e he => ?_).trans (by rw [smul_eq_mul]; unfold missing; exact le_of_eq (by congr!))
  obtain ⟨h1, h2⟩ := mem_filter.mp he
  obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
  exact missing_le_three hX h7 h3 h4 h2

end
end Shapes
