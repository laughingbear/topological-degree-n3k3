import LeanShapes.Reduction
import LeanShapes.Complex

/-!
# The surface of a convex shape is a closed triangulated surface
For a configuration `X` of at least five vectors in 5-space (= a convex 4-dimensional shape, given by the vectors
`(p, 1)`), the FACETS (tetrahedra) are the 4-element subsets on which some linear function vanishes while it is positive
on the rest of `X`.  Proved here: every triangle of a facet lies in exactly two facets.
-/
open Finset

namespace Shapes

/-- A FACET (tetrahedron) of `X`. -/
def IsFacet (X t : Finset V5) : Prop :=
  t ⊆ X ∧ t.card = 4 ∧ ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ t, y x = 0) ∧ ∀ x ∈ X, x ∉ t → 0 < y x

section
variable {X : Finset V5} (hX : Config X)
include hX

/-- A linear function that vanishes on five vectors of a configuration is zero. -/
lemma Config.form_ext {S : Finset V5} (hS : S ⊆ X) (h5 : S.card = 5) {y : V5 →ₗ[ℝ] ℝ} (h : ∀ x ∈ S, y x = 0) : y = 0 := by
  have hi : LinearIndependent ℝ (fun x : (S : Set V5) => (x : V5)) := hX.indep S hS h5.le
  have hs : Submodule.span ℝ (Set.range fun x : (S : Set V5) => (x : V5)) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank' (by simp [h5])
  rw [Subtype.range_coe] at hs
  exact LinearMap.ext_on hs fun x hx => by simpa using h x hx

/-- On at most five vectors of a configuration a linear function can take any prescribed values. -/
lemma Config.exists_form {S : Finset V5} (hS : S ⊆ X) (h5 : S.card ≤ 5) (c : V5 → ℝ) :
    ∃ y : V5 →ₗ[ℝ] ℝ, ∀ x ∈ S, y x = c x := by
  have hi := hX.indep S hS h5
  let b := Module.Basis.extend hi
  refine ⟨b.constr ℝ fun i => c i, fun x hx => ?_⟩
  have hx' : x ∈ hi.extend (Set.subset_univ _) := hi.subset_extend _ hx
  have h1 : b ⟨x, hx'⟩ = x := Module.Basis.extend_apply_self hi _
  have h2 := b.constr_basis ℝ (fun i => c i) ⟨x, hx'⟩
  rw [h1] at h2
  exact h2

/-- Every part of a facet is a face: some linear function vanishes exactly there. -/
lemma Config.sub_facet {t s : Finset V5} (ht : IsFacet X t) (hs : s ⊆ t) :
    ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ s, y x = 0) ∧ ∀ x ∈ X, x ∉ s → 0 < y x := by
  classical
  obtain ⟨h1, h2, y, h3, h4⟩ := ht
  obtain ⟨d, hd⟩ := hX.exists_form h1 (by omega) fun x => if x ∈ s then 0 else 1
  -- a small multiple of `d` is added
  obtain ⟨ε, hε, hs'⟩ : ∃ ε > 0, ∀ x ∈ X \ t, ε * |d x| < y x := by
    have : ∀ x ∈ X \ t, ∃ ε > 0, ε * |d x| < y x := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      have h5 := h4 x hx1 hx2
      refine ⟨y x / (|d x| + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [h5]
    choose! e he using this
    rcases (X \ t).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by rw [h0]; simp⟩
    · obtain ⟨x0, hx0, hmin⟩ := exists_min_image (X \ t) e h0
      exact ⟨e x0, (he x0 hx0).1, fun x hx =>
        (mul_le_mul_of_nonneg_right (hmin x hx) (abs_nonneg _)).trans_lt (he x hx).2⟩
  refine ⟨y + ε • d, fun x hx => ?_, fun x hx hxs => ?_⟩
  · have := hd x (hs hx)
    simp only [hx, ite_true] at this
    simp [h3 x (hs hx), this]
  · by_cases hxt : x ∈ t
    · have := hd x hxt
      simp only [hxs, ite_false] at this
      simp [h3 x hxt, this, hε]
    · have := hs' x (mem_sdiff.mpr ⟨hx, hxt⟩)
      have h6 := neg_abs_le (d x)
      have h7 : ε * -|d x| ≤ ε * d x := mul_le_mul_of_nonneg_left h6 hε.le
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith

/-- **Every triangle of the shape lies in exactly two tetrahedra**: the two ends of a pencil. -/
lemma Config.two_facets (h5 : 5 ≤ X.card) {s : Finset V5} (hs : IsFace X s) :
    ∃ p q, p ≠ q ∧ p ∈ X \ s ∧ q ∈ X \ s ∧ ∀ x ∈ X \ s, IsFacet X (insert x s) ↔ x = p ∨ x = q := by
  classical
  obtain ⟨h1, h2, y0, h3, h4⟩ := hs
  have hR : 2 ≤ (X \ s).card := by rw [card_sdiff_of_subset h1]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < (X \ s).card by omega)
  have hu' := mem_sdiff.mp hu
  have hv' := mem_sdiff.mp hv
  have c5 : ∀ {u v}, u ∈ X \ s → v ∈ X \ s → u ≠ v → (insert u (insert v s)) ⊆ X ∧ (insert u (insert v s)).card = 5 := by
    intro u v hu hv huv
    have hu' := mem_sdiff.mp hu
    have hv' := mem_sdiff.mp hv
    refine ⟨insert_subset hu'.1 (insert_subset hv'.1 h1), ?_⟩
    rw [card_insert_of_notMem (by simp [huv, hu'.2]), card_insert_of_notMem hv'.2, h2]
  -- a second function that vanishes on `s`
  obtain ⟨y1, hy1⟩ := hX.exists_form (c5 hu hv huv).1 (c5 hu hv huv).2.le fun x => if x = v then 1 else 0
  have y1s : ∀ x ∈ s, y1 x = 0 := fun x hx => by
    have := hy1 x (by simp [hx])
    rwa [ite_eq_right (fun e : x = v => hv'.2 (e ▸ hx))] at this
  have y1u : y1 u = 0 := by have := hy1 u (by simp); rwa [ite_eq_right huv] at this
  have y1v : y1 v = 1 := by have := hy1 v (by simp); rwa [ite_eq_left rfl] at this
  have p0 : ∀ x ∈ X \ s, 0 < y0 x := fun x hx => h4 x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  set r : V5 → ℝ := fun x => y1 x / y0 x with hr
  have ry : ∀ x ∈ X \ s, y1 x = r x * y0 x := fun x hx => (div_mul_cancel₀ _ (p0 x hx).ne').symm
  -- different vectors have different ratios
  have rinj : ∀ x ∈ X \ s, ∀ x' ∈ X \ s, x ≠ x' → r x ≠ r x' := by
    intro x hx x' hx' hne e
    have h0 := hX.form_ext (c5 hx hx' hne).1 (c5 hx hx' hne).2 (y := y1 - r x • y0) (by
      intro w hw
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hw with rfl | hw
      · rw [ry _ hx]; ring
      rcases mem_insert.mp hw with rfl | hw
      · rw [ry _ hx', e]; ring
      · rw [y1s w hw, h3 w hw]; ring)
    have hu0 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l u) h0
    have hv0 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l v) h0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, y1u, y1v] at hu0 hv0
    have : r x = 0 := by
      have : r x * y0 u = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (p0 u hu).ne'
    rw [this] at hv0; norm_num at hv0
  obtain ⟨p, hp, hpmin⟩ := exists_min_image (X \ s) r ⟨u, hu⟩
  obtain ⟨q, hq, hqmax⟩ := exists_max_image (X \ s) r ⟨u, hu⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact rinj u hu v hv huv (le_antisymm ((hqmax u hu).trans (hpmin v hv)) ((hqmax v hv).trans (hpmin u hu)))
  refine ⟨p, q, hpq, hp, hq, fun x hx => ?_⟩
  have hx' := mem_sdiff.mp hx
  constructor
  · -- a facet through `s` is an end of the pencil
    rintro ⟨_, _, y, g1, g2⟩
    -- `y = a y1 + b y0`
    set b := y u / y0 u with hb
    set a := y v - b * y0 v with ha
    have comb := hX.form_ext (c5 hu hv huv).1 (c5 hu hv huv).2 (y := y - a • y1 - b • y0) (by
      intro w hw
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hw with rfl | hw
      · rw [y1u, hb, div_mul_cancel₀ _ (p0 _ hu).ne']; ring
      rcases mem_insert.mp hw with rfl | hw
      · rw [y1v, ha]; ring
      · rw [y1s w hw, h3 w hw, g1 w (mem_insert_of_mem hw)]; ring)
    have val : ∀ w ∈ X \ s, y w = (a * r w + b) * y0 w := fun w hw => by
      have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l w) comb
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
      rw [ry w hw] at this; linarith
    have hx0 : a * r x + b = 0 := by
      have := g1 x (mem_insert_self _ _)
      rw [val x hx] at this
      exact (mul_eq_zero.mp this).resolve_right (p0 x hx).ne'
    have pos : ∀ w ∈ X \ s, w ≠ x → 0 < a * (r w - r x) := fun w hw hne => by
      have := g2 w (mem_sdiff.mp hw).1 (by simp [hne, (mem_sdiff.mp hw).2])
      rw [val w hw] at this
      have := (mul_pos_iff_of_pos_right (p0 w hw)).mp this
      linarith
    by_contra! hh
    have e1 := pos p hp hh.1.symm
    have e2 := pos q hq hh.2.symm
    have f1 := hpmin x hx
    have f2 := hqmax x hx
    rcases lt_trichotomy a 0 with h | h | h
    · nlinarith
    · rw [h] at e1; simp at e1
    · nlinarith
  · have mk : ∀ y : V5 →ₗ[ℝ] ℝ, (∀ w ∈ insert x s, y w = 0) → (∀ w ∈ X \ s, w ≠ x → 0 < y w) → IsFacet X (insert x s) := by
      intro y k1 k2
      refine ⟨insert_subset hx'.1 h1, by rw [card_insert_of_notMem hx'.2, h2], y, k1, fun w hw hw' => ?_⟩
      rw [mem_insert, not_or] at hw'
      exact k2 w (mem_sdiff.mpr ⟨hw, hw'.2⟩) hw'.1
    rintro (rfl | rfl)
    · refine mk (y1 - r x • y0) (fun w hw => ?_) fun w hw hne => ?_
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases mem_insert.mp hw with rfl | hw
        · rw [ry _ hx]; ring
        · rw [y1s w hw, h3 w hw]; ring
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [ry w hw, ← sub_mul]
        exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (hpmin w hw) (rinj _ hx w hw hne.symm))) (p0 w hw)
    · refine mk (r x • y0 - y1) (fun w hw => ?_) fun w hw hne => ?_
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases mem_insert.mp hw with rfl | hw
        · rw [ry _ hx]; ring
        · rw [y1s w hw, h3 w hw]; ring
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [ry w hw, ← sub_mul]
        exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (hqmax w hw) (rinj w hw _ hx hne))) (p0 w hw)

end

lemma IsFacet.face {X t s : Finset V5} (hX : Config X) (ht : IsFacet X t) (hs : s ⊆ t) (h3 : s.card = 3) : IsFace X s :=
  ⟨hs.trans ht.1, h3, hX.sub_facet ht hs⟩

lemma facets_at_face {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) {s : Finset V5} (hs : IsFace X s) :
    ∃ p q, p ≠ q ∧ p ∈ X \ s ∧ q ∈ X \ s ∧ ∀ t, (IsFacet X t ∧ s ⊆ t) ↔ t = insert p s ∨ t = insert q s := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := hX.two_facets h5 hs
  refine ⟨p, q, h1, h2, h3, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨ht, hst⟩
    have : (t \ s).card = 1 := by rw [card_sdiff_of_subset hst, ht.2.1, hs.2.1]
    obtain ⟨x, hx⟩ := card_eq_one.mp this
    have hx' : x ∈ t \ s := by rw [hx]; simp
    have e : t = insert x s := by rw [← sdiff_union_of_subset hst, hx]; rfl
    have := (h4 x (mem_sdiff.mpr ⟨ht.1 (mem_sdiff.mp hx').1, (mem_sdiff.mp hx').2⟩)).mp (e ▸ ht)
    rcases this with rfl | rfl
    exacts [Or.inl e, Or.inr e]
  · rintro (rfl | rfl)
    · exact ⟨(h4 _ h2).mpr (Or.inl rfl), subset_insert _ _⟩
    · exact ⟨(h4 _ h3).mpr (Or.inr rfl), subset_insert _ _⟩

open Classical in
/-- **The surface of the shape** `X`: all its facets. -/
noncomputable def surf (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) : Surface V5 where
  facets := (X.powersetCard 4).filter fun t => IsFacet X t
  card4 := fun t ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2
  two := fun t ht s hs h3 => by
    have ht' := (mem_filter.mp ht).2
    obtain ⟨p, q, h1, h2, h2', h4⟩ := facets_at_face hX h5 (ht'.face hX hs h3)
    have : (((X.powersetCard 4).filter fun t => IsFacet X t).filter fun u => s ⊆ u) = {insert p s, insert q s} := by
      ext u
      rw [mem_filter, mem_filter, mem_powersetCard, mem_insert, mem_singleton, ← h4 u]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1⟩, h.2⟩⟩
    rw [this, card_pair]
    intro e
    have : p ∈ insert q s := e ▸ mem_insert_self _ _
    exact (mem_insert.mp this).elim h1 (mem_sdiff.mp h2).2

section
variable {X : Finset V5} {hX : Config X} {h5 : 5 ≤ X.card}

lemma mem_facets {t : Finset V5} : t ∈ (surf X hX h5).facets ↔ IsFacet X t := by
  classical
  unfold surf
  simp only [mem_filter, mem_powersetCard, and_iff_right_iff_imp]
  exact fun h => ⟨h.1, h.2.1⟩

/-- The triangles of the surface are exactly the faces of the configuration. -/
lemma mem_tris_surf {s : Finset V5} : s ∈ (surf X hX h5).tris ↔ IsFace X s := by
  rw [Surface.mem_tris]
  constructor
  · rintro ⟨t, ht, hst, h3⟩; exact (mem_facets.mp ht).face hX hst h3
  · intro h
    obtain ⟨p, q, _, _, _, h4⟩ := facets_at_face hX h5 h
    exact ⟨insert p s, mem_facets.mpr ((h4 _).mpr (Or.inl rfl)).1, subset_insert _ _, h.2.1⟩

lemma verts_subset : (surf X hX h5).verts ⊆ X := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Surface.mem_verts.mp hx
  exact (mem_facets.mp ht).1 hxt

/-- **L19 for shapes**: `T_D ≤ (3D-5) L(n)`. -/
theorem lowTris_le {n : ℕ} (hn : X.card ≤ n) (D : ℕ) :
    ((surf X hX h5).lowTris D).card ≤ (3 * D - 5) * L n := by
  obtain ⟨𝓛, h1, h2, h3⟩ := (surf X hX h5).exists_edgeDisj D
  refine h3.trans (Nat.mul_le_mul_left _ ?_)
  exact LinFam.card_le_L ⟨fun t ht => mem_tris_surf.mp (mem_filter.mp (h1 ht)).1, h2⟩ hX hn
end

end Shapes
