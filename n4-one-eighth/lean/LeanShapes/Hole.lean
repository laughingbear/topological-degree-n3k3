import LeanShapes.Final
import LeanShapes.Chain

/-!
# Second task, part 4: removing one corner of a convex shape (steps 5 and 6 of the plan)
-/
open Finset

namespace Shapes

/-- `e` is an edge of the surface of `Y` -/
def EdgeOf (Y e : Finset V5) : Prop := ∃ t, IsFacet Y t ∧ e ⊆ t ∧ e.card = 2

lemma mem_edges_surf {X : Finset V5} {hX : Config X} {h5 : 5 ≤ X.card} {e : Finset V5} :
    e ∈ (surf X hX h5).edges ↔ EdgeOf X e := by
  rw [Surface.mem_edges]; simp only [mem_facets, EdgeOf]

/-- A pair on which some linear function vanishes, while it is positive on all other vectors, is an edge of a facet. -/
lemma edge_of_form {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) {e : Finset V5} (he : e ⊆ X) (h2 : e.card = 2)
    {y : V5 →ₗ[ℝ] ℝ} (h0 : ∀ x ∈ e, y x = 0) (hp : ∀ x ∈ X, x ∉ e → 0 < y x) : EdgeOf X e := by
  classical
  have hR : 1 < (X \ e).card := by rw [card_sdiff_of_subset he]; omega
  obtain ⟨p, hpm, q, hqm, hpq⟩ := one_lt_card.mp hR
  have hp' := mem_sdiff.mp hpm
  have hq' := mem_sdiff.mp hqm
  obtain ⟨y1, hy1⟩ := hX.exists_form (S := insert p (insert q e))
    (insert_subset hp'.1 (insert_subset hq'.1 he))
    ((card_insert_le _ _).trans (by have := card_insert_le q e; omega)) (fun x => if x = q then 1 else 0)
  have y1e : ∀ x ∈ e, y1 x = 0 := fun x hx => by
    have := hy1 x (by simp [hx]); rwa [ite_eq_right (fun h : x = q => hq'.2 (h ▸ hx))] at this
  have y1p : y1 p = 0 := by have := hy1 p (by simp); rwa [ite_eq_right hpq] at this
  have y1q : y1 q = 1 := by have := hy1 q (by simp); rwa [ite_eq_left rfl] at this
  obtain ⟨m, hm, hmin⟩ := exists_min_image (X \ e) (fun x => y1 x / y x) ⟨p, hpm⟩
  set r := y1 m / y m with hr
  let w : V5 →ₗ[ℝ] ℝ := y1 - r • y
  have we : ∀ x, w x = y1 x - r * y x := fun x => rfl
  have w0 : ∀ x ∈ e, w x = 0 := fun x hx => by rw [we, y1e x hx, h0 x hx]; ring
  have wnn : ∀ x ∈ X \ e, 0 ≤ w x := fun x hx => by
    have hx' := mem_sdiff.mp hx
    have := hmin x hx
    rw [le_div_iff₀ (hp x hx'.1 hx'.2)] at this
    rw [we]; linarith
  have hm' := mem_sdiff.mp hm
  have wm : w m = 0 := by rw [we, hr, div_mul_cancel₀ _ (hp m hm'.1 hm'.2).ne', sub_self]
  have wne : w ≠ 0 := by
    intro h
    have a := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l p) h
    have b := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l q) h
    simp only [we, LinearMap.zero_apply, y1p, y1q] at a b
    have : r = 0 := by
      have : r * y p = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (hp p hp'.1 hp'.2).ne'
    rw [this] at b; norm_num at b
  -- the zero set of `w` in `X`
  set Z := X.filter fun x => w x = 0 with hZ
  have hZX : Z ⊆ X := filter_subset _ _
  have heZ : insert m e ⊆ Z := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hm'.1, wm⟩
    · exact mem_filter.mpr ⟨he hx, w0 x hx⟩
  have h3 : (insert m e).card = 3 := by rw [card_insert_of_notMem hm'.2, h2]
  have hZ3 : 3 ≤ Z.card := h3 ▸ card_le_card heZ
  have hZ4 : Z.card ≤ 4 := by
    by_contra! h
    obtain ⟨S, hS, hS5⟩ := exists_subset_card_eq (show 5 ≤ Z.card by omega)
    exact wne (hX.form_ext (hS.trans hZX) hS5 fun x hx => (mem_filter.mp (hS hx)).2)
  have pos : ∀ x ∈ X, x ∉ Z → 0 < w x := by
    intro x hx hxZ
    have hne : w x ≠ 0 := fun h => hxZ (mem_filter.mpr ⟨hx, h⟩)
    have hxe : x ∉ e := fun h => hne (w0 x h)
    exact lt_of_le_of_ne (wnn x (mem_sdiff.mpr ⟨hx, hxe⟩)) hne.symm
  have heZ' : e ⊆ Z := (subset_insert _ _).trans heZ
  rcases Nat.lt_or_ge Z.card 4 with h | h
  · obtain ⟨a, b, _, _, _, hab⟩ := facets_at_face hX h5 (s := Z)
      ⟨hZX, by omega, w, fun x hx => (mem_filter.mp hx).2, pos⟩
    have := (hab (insert a Z)).mpr (Or.inl rfl)
    exact ⟨_, this.1, heZ'.trans this.2, h2⟩
  · exact ⟨Z, ⟨hZX, by omega, w, fun x hx => (mem_filter.mp hx).2, pos⟩, heZ', h2⟩

/-- **Step 6**: a pair that is not an edge becomes an edge for at most four choices of the removed corner. -/
lemma missing_le_four {X : Finset V5} (hX : Config X) (h6 : 6 ≤ X.card) {e : Finset V5} (he : e ⊆ X) (h2 : e.card = 2)
    (hno : ¬ EdgeOf X e) [DecidablePred fun v => EdgeOf (X.erase v) e] :
    (X.filter fun v => EdgeOf (X.erase v) e).card ≤ 4 := by
  classical
  have out : ∀ v ∈ X.filter (fun v => EdgeOf (X.erase v) e), v ∈ X \ e := by
    intro v hv
    obtain ⟨hv, t, ht, het, _⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hv, fun h => (mem_erase.mp (ht.1 (het h))).1 rfl⟩
  rcases Nat.lt_or_ge X.card 7 with h7 | h7
  · refine (card_le_card out).trans ?_
    rw [card_sdiff_of_subset he]; omega
  by_contra! hbig
  obtain ⟨S, hS, hS4⟩ := exists_subset_card_eq (show 4 ≤ (X.filter fun v => EdgeOf (X.erase v) e).card by omega)
  have hSX : S ⊆ X \ e := fun v hv => out v (hS hv)
  -- for each `v` in `S` a function that is positive outside `e` and `v`
  have ex : ∀ v : S, ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ e, y x = 0) ∧ ∀ x ∈ X, x ∉ e → x ≠ v → 0 < y x := by
    intro v
    obtain ⟨_, t, ht, het, _⟩ := mem_filter.mp (hS v.2)
    obtain ⟨y, h1, h2⟩ := (hX.mono (erase_subset _ _)).sub_facet ht het
    exact ⟨y, h1, fun x hx hxe hxv => h2 x (mem_erase.mpr ⟨hxv, hx⟩) hxe⟩
  choose y y0 yp using ex
  -- three more vectors that together with `e` determine a linear function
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
  -- choose the sign of the relation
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
  -- some coefficient is negative
  obtain ⟨v1, hv1⟩ : ∃ v1, g v1 < 0 := by
    by_contra! hh
    obtain ⟨x, hx⟩ : ((X \ e) \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hSX, card_sdiff_of_subset he]; omega
    obtain ⟨hx, hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hxX, hxe⟩ := mem_sdiff.mp hx
    have pp : ∀ v : S, 0 < y v x := fun v => yp v x hxX hxe fun h => hxS (h ▸ v.2)
    have : 0 < ∑ v, g v * y v x := sum_pos' (fun v _ => mul_nonneg (hh v) (pp v).le) ⟨v0, mem_univ _, mul_pos hv0 (pp v0)⟩
    rw [relx x] at this; exact lt_irrefl _ this
  -- the positive part of the relation shows that `e` is an edge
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

lemma orient_val (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (a b c d : V5) :
    (orient X hX h5).sgn a b c d = (SignType.sign (D5 ![a, b, c, d, ∑ x ∈ X, x]) : ℤ) := rfl

lemma sign_transfer {X Y : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (hY : Config Y) (hY5 : 5 ≤ Y.card) (a b c d : V5)
    (h : SignType.sign (D5 ![a, b, c, d, ∑ x ∈ Y, x]) = SignType.sign (D5 ![a, b, c, d, ∑ x ∈ X, x])) :
    (orient Y hY hY5).sgn a b c d = (orient X hX h5).sgn a b c d := by
  rw [orient_val, orient_val, h]

/-! ## The numbers of the hole -/

section
variable {X : Finset V5} (hX : Config X) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

lemma erase_card5 (h6 : 6 ≤ X.card) (hv : v ∈ X) : 5 ≤ (X.erase v).card := by rw [card_erase_of_mem hv]; omega

include hX h6 hv

set_option maxRecDepth 20000 in
/-- A facet of `X` without `v` is a facet of `X ∖ v` with the same orientation. -/
lemma keep_flag {f : Fin 4 → V5} (hf : (surf X hX (by omega)).IsFlag f) (hfv : ∀ i, f i ≠ v) :
    (surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)).IsFlag f ∧
      Surface.sg (orient (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)) f
        = Surface.sg (orient X hX (by omega)) f := by
  have h5 := erase_card5 h6 hv
  have hX' := hX.mono (erase_subset v X)
  have ht : IsFacet X {f 0, f 1, f 2, f 3} := mem_facets.mp hf
  have hsub : ({f 0, f 1, f 2, f 3} : Finset V5) ⊆ X.erase v := by
    intro x hx
    refine mem_erase.mpr ⟨?_, ht.1 hx⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hfv _
  have ht' : IsFacet (X.erase v) {f 0, f 1, f 2, f 3} := by
    obtain ⟨_, h4, y, h1, h2⟩ := ht
    exact ⟨hsub, h4, y, h1, fun x hx => h2 x (mem_erase.mp hx).2⟩
  refine ⟨mem_facets.mpr ht', ?_⟩
  obtain ⟨p, hp⟩ : (X.erase v \ {f 0, f 1, f 2, f 3}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub, ht.2.1]; omega
  obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
  have e1 := D5_facet hX (by omega) ht p
  have e2 := D5_facet hX' h5 ht' p
  have p1 := (nf_spec hX (by omega) ht).2.1 p (mem_erase.mp hp1).2 hp2
  have p2 := (nf_spec hX' h5 ht').2.1 p hp1 hp2
  have aux : ∀ a b s t c : ℝ, 0 < s → 0 < t → c = a * s → c = b * t → SignType.sign b = SignType.sign a := by
    intro a b s t c hs ht h1 h2
    calc SignType.sign b = SignType.sign (b * t) := by rw [sign_mul, sign_pos ht, mul_one]
      _ = SignType.sign (a * s) := by rw [← h2, h1]
      _ = SignType.sign a := by rw [sign_mul, sign_pos hs, mul_one]
  generalize D5 ![f 0, f 1, f 2, f 3, p] = Z at e1 e2
  generalize hN1 : nf X {f 0, f 1, f 2, f 3} p = N1 at e1 p1
  generalize hN2 : nf (X.erase v) {f 0, f 1, f 2, f 3} p = N2 at e2 p2
  generalize hA : D5 ![f 0, f 1, f 2, f 3, ∑ x ∈ X, x] = A at e1
  generalize hB : D5 ![f 0, f 1, f 2, f 3, ∑ x ∈ X.erase v, x] = B at e2
  have key0 : SignType.sign B = SignType.sign A := aux _ _ _ _ _ p1 p2 e1 e2
  have h5a : 5 ≤ X.card := by omega
  have key' : SignType.sign (D5 ![f 0, f 1, f 2, f 3, ∑ x ∈ X.erase v, x])
      = SignType.sign (D5 ![f 0, f 1, f 2, f 3, ∑ x ∈ X, x]) := by
    rw [hA, hB]; exact key0
  have := sign_transfer hX h5a hX' h5 (f 0) (f 1) (f 2) (f 3) key'
  unfold Surface.sg; exact this

lemma new_flag_ne {f : Fin 4 → V5}
    (hf : (surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)).IsFlag f) (i : Fin 4) : f i ≠ v := by
  have ht : IsFacet (X.erase v) {f 0, f 1, f 2, f 3} := mem_facets.mp hf
  refine (mem_erase.mp (ht.1 ?_)).1
  fin_cases i <;> simp

/-- every corner of `X` other than `v` is still a corner after `v` is removed -/
lemma verts_erase (hall : (surf X hX (by omega)).verts = X) :
    (surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)).verts = X.erase v := by
  apply subset_antisymm verts_subset
  intro x hx
  obtain ⟨hxv, hxX⟩ := mem_erase.mp hx
  rw [← hall] at hxX
  obtain ⟨t, ht, hxt⟩ := Surface.mem_verts.mp hxX
  have ht := mem_facets.mp ht
  obtain ⟨t', ht', hxt', hvt'⟩ : ∃ t', IsFacet X t' ∧ x ∈ t' ∧ v ∉ t' := by
    by_cases hvt : v ∈ t
    · obtain ⟨a1, a2, _, a4⟩ := across_spec hX (by omega) ht hvt
      exact ⟨_, a1, a2 (mem_erase.mpr ⟨hxv, hxt⟩), a4⟩
    · exact ⟨t, ht, hxt, hvt⟩
  refine Surface.mem_verts.mpr ⟨t', mem_facets.mpr ⟨fun z hz => mem_erase.mpr ⟨fun h => hvt' (h ▸ hz), ht'.1 hz⟩, ht'.2.1, ?_⟩, hxt'⟩
  obtain ⟨_, _, y, h1, h2⟩ := ht'
  exact ⟨y, h1, fun z hz => h2 z (mem_erase.mp hz).2⟩

end

/-- the neighbours of `v` are as many as the edges at `v` -/
lemma nbrs_card {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (v : V5) :
    ((surf X hX h5).edges.filter fun e => v ∈ e).card = (nbrs hX h5 v).card := by
  classical
  symm
  refine card_bij (fun a _ => ({v, a} : Finset V5)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, h1, t, h2⟩ := mem_filter.mp ha
    obtain ⟨h2, h3⟩ := (mem_star hX h5).mp h2
    exact mem_filter.mpr ⟨mem_edges_surf.mpr ⟨t, h2, h3, card_pair h1.symm⟩, by simp⟩
  · intro a ha b _ e
    have hva := (mem_filter.mp ha).2.1
    have : a ∈ ({v, b} : Finset V5) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hva
  · intro e he
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨t, ht, het, h2⟩ := mem_edges_surf.mp he
    have : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, h2]
    obtain ⟨a, ha⟩ := card_eq_one.mp this
    have ha' : a ∈ e.erase v := by rw [ha]; simp
    have hee : e = {v, a} := by rw [← insert_erase hve, ha]
    exact ⟨a, mem_filter.mpr ⟨ht.1 (het (mem_erase.mp ha').2), (mem_erase.mp ha').1, t,
      (mem_star hX h5).mpr ⟨ht, hee ▸ het⟩⟩, hee.symm⟩

lemma sum_edges_at {α : Type*} [DecidableEq α] (K : Surface α) :
    ∑ v ∈ K.verts, (K.edges.filter fun e => v ∈ e).card = 2 * K.edges.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.verts) (t := K.edges) (fun v e => v ∈ e)
  have b : ∀ e ∈ K.edges, (bipartiteBelow (fun v e => v ∈ e) K.verts e).card = 2 := fun e he => by
    rw [← Surface.edges_card he]; congr 1; ext v
    simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
    intro hv
    obtain ⟨t, ht, het, _⟩ := Surface.mem_edges.mp he
    exact Surface.mem_verts.mpr ⟨t, ht, het hv⟩
  rw [sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- flags with a property of the set of corners: 24 for each tetrahedron -/
lemma card_flags_filter {α : Type*} [DecidableEq α] (K : Surface α) (p : Finset α → Prop) [DecidablePred p] :
    ((K.flags.filter fun f => p (Surface.cs f)).card : ℤ) = 24 * (K.facets.filter p).card := by
  classical
  have h := Surface.sum_fiber (K := K) (fun f => p (Surface.cs f)) fun _ => 1
  have h1 : ∀ t ∈ K.facets, ∑ f ∈ (K.flags.filter fun f => p (Surface.cs f)).filter (fun f => Surface.cs f = t), (1 : ℤ)
      = if p t then 24 else 0 := by
    intro t ht
    obtain ⟨v, hv, hvt⟩ := Surface.exists_enum ht
    by_cases hp : p t
    · have : (K.flags.filter fun f => p (Surface.cs f)).filter (fun f => Surface.cs f = t)
          = K.flags.filter fun f => Surface.cs f = t := by
        rw [filter_filter]; exact filter_congr fun f _ => ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
      rw [ite_eq_left hp, this, Surface.flags_fiber ht hv hvt, sum_const,
        card_image_of_injective _ (Surface.comp_inj hv), card_univ, Fintype.card_perm]
      simp [Nat.factorial]
    · rw [ite_eq_right hp, filter_eq_empty_iff.mpr, sum_empty]
      intro f hf e; exact hp (e ▸ (mem_filter.mp hf).2)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  have h := h.trans (sum_congr rfl fun t ht => by convert h1 t ht)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have e : ((K.flags.filter fun f => p (Surface.cs f)).card : ℤ) = ((K.facets.filter p).card : ℤ) * 24 := by convert h
  rw [e]; ring

open Classical in
/-- **Step 5**, the size of the hole, in flags:
`|new flags| ≤ 24 (m_v + i_v - 3)`, `m_v` = edges at `v`, `i_v` = edges of `X ∖ v` that are not edges of `X`. -/
lemma hole_count {X : Finset V5} (hX : Config X) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)
    (hall : (surf X hX (by omega)).verts = X) :
    ((Surface.newFlags (surf X hX (by omega)) (surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv))).card : ℤ)
      ≤ 24 * (((surf X hX (by omega)).edges.filter fun e => v ∈ e).card
        + ((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card - 3) := by
  have h5 : 5 ≤ X.card := by omega
  set K := surf X hX h5 with hK
  set K' := surf (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv) with hK'
  have a1 : ((Surface.newFlags K K').card : ℤ) = 24 * (K'.facets.filter fun t => ¬ t ∈ K.facets).card := by
    rw [← card_flags_filter K' fun t => ¬ t ∈ K.facets]; unfold Surface.newFlags; congr!
  have a2 := card_filter_add_card_filter_not (s := K'.facets) (fun t => t ∈ K.facets)
  have a3 := card_filter_add_card_filter_not (s := K.facets) (fun t => v ∈ t)
  -- common tetrahedra = tetrahedra of `K` without `v`
  have a4 : K'.facets.filter (fun t => t ∈ K.facets) = K.facets.filter fun t => ¬ v ∈ t := by
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => (mem_erase.mp ((mem_facets.mp h1).1 h)).1 rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨b1, b2, y, b3, b4⟩ := mem_facets.mp h1
      exact ⟨mem_facets.mpr ⟨fun z hz => mem_erase.mpr ⟨fun h => h2 (h ▸ hz), b1 hz⟩, b2, y, b3,
        fun x hx => b4 x (mem_erase.mp hx).2⟩, h1⟩
  have a5 : (K.facets.filter fun t => v ∈ t).card = (star hX h5 {v}).card := by
    unfold star; congr 1; ext t; simp only [mem_filter, singleton_subset_iff]; rfl
  have hv' : v ∈ K.verts := by rw [hall]; exact hv
  have a6 : (star hX h5 {v}).card + 4 = 2 * (nbrs hX h5 v).card := by
    obtain ⟨t, ht, hvt⟩ := Surface.mem_verts.mp hv'
    exact corner_count hX h5 ⟨t, (mem_star hX h5).mpr ⟨mem_facets.mp ht, singleton_subset_iff.mpr hvt⟩⟩
  have a7 := nbrs_card hX h5 v
  have a8 := euler hX h5
  have a9 := euler (hX.mono (erase_subset v X)) (erase_card5 h6 hv)
  rw [verts_erase hX h6 hv hall, card_erase_of_mem hv] at a9
  rw [hall] at a8
  -- edges of `K'`
  have b1 : K'.edges.card ≤ (K.edges.filter fun e => ¬ v ∈ e).card
      + ((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro e he
    have he' := mem_edges_surf.mp he
    obtain ⟨t, ht, het, h2⟩ := he'
    have hev : v ∉ e := fun h => (mem_erase.mp (ht.1 (het h))).1 rfl
    by_cases hE : EdgeOf X e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_edges_surf.mpr hE, hev⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(het.trans ht.1).trans (erase_subset _ _), h2⟩, ⟨t, ht, het, h2⟩, hE⟩)
  have b2 := card_filter_add_card_filter_not (s := K.edges) (fun e => v ∈ e)
  rw [a4] at a2
  change K'.edges.card = K'.facets.card + _ at a9
  change K.edges.card = K.facets.card + _ at a8
  change (K.edges.filter fun e => v ∈ e).card = _ at a7
  rw [a1]
  omega

open Classical in
/-- `Σ_v i_v ≤ 4 · (pairs that are not edges)` -/
lemma sum_missing {X : Finset V5} (hX : Config X) (h6 : 6 ≤ X.card) :
    ∑ v ∈ X, ((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card
      ≤ 4 * ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
    (t := (X.powersetCard 2).filter fun e => ¬ EdgeOf X e) (fun v e => EdgeOf (X.erase v) e)
  have a : ∀ v ∈ X, ((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card
      = (bipartiteAbove (fun v e => EdgeOf (X.erase v) e) ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e) v).card := by
    intro v _
    congr 1; ext e; simp only [bipartiteAbove, mem_filter]; tauto
  rw [sum_congr rfl a, h, mul_comm]
  refine (sum_le_card_nsmul _ _ 4 fun e he => ?_).trans (by rw [smul_eq_mul])
  obtain ⟨h1, h2⟩ := mem_filter.mp he
  obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
  exact missing_le_four hX h6 h3 h4 h2

end Shapes
