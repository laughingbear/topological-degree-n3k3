import LeanShapes.Geom

/-!
# Counting around a corner: planar count and Euler's relation for convex shapes
No topology is used.  Every facet `t` gets a height (the value of its normalised supporting function at a generic
vector `g`).  A facet that is lower than its neighbours is the lowest (linear programming), also inside the set of
facets around a corner or around an edge.  Counting lowest and highest facets gives, for every corner `v`:
`(facets at v) + 4 = 2 (neighbours of v)`.  Consequences: `E = F + V`, and the planar count.
-/
open Finset

namespace Shapes

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

lemma exists_nf {t : Finset V5} (ht : IsFacet X t) : ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ t, y x = 0) ∧
    (∀ x ∈ X, x ∉ t → 0 < y x) ∧ y (∑ x ∈ X, x) = 1 := by
  obtain ⟨h1, h2, y, h3, h4⟩ := ht
  have hR : 0 < (X \ t).card := by rw [card_sdiff_of_subset h1]; omega
  obtain ⟨p, hp⟩ := card_pos.mp hR
  have hw : 0 < y (∑ x ∈ X, x) := by
    rw [map_sum]
    refine sum_pos' (fun x hx => ?_) ⟨p, (mem_sdiff.mp hp).1, h4 p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2⟩
    by_cases hxt : x ∈ t
    · exact (h3 x hxt).ge
    · exact (h4 x hx hxt).le
  refine ⟨(y (∑ x ∈ X, x))⁻¹ • y, fun x hx => by simp [h3 x hx], fun x hx hx' => ?_, ?_⟩
  · simpa using mul_pos (inv_pos.mpr hw) (h4 x hx hx')
  · rw [LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hw.ne'

end

open Classical in
/-- the normalised supporting function of a facet: value 1 at the sum of all vectors -/
noncomputable def nf (X t : Finset V5) : V5 →ₗ[ℝ] ℝ :=
  if h : ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ t, y x = 0) ∧ (∀ x ∈ X, x ∉ t → 0 < y x) ∧ y (∑ x ∈ X, x) = 1 then h.choose else 0

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

lemma nf_spec {t : Finset V5} (ht : IsFacet X t) : (∀ x ∈ t, nf X t x = 0) ∧
    (∀ x ∈ X, x ∉ t → 0 < nf X t x) ∧ nf X t (∑ x ∈ X, x) = 1 := by
  have h := exists_nf hX h5 ht
  rw [nf, dif_pos h]; exact h.choose_spec

lemma nf_nonneg {t : Finset V5} (ht : IsFacet X t) {x : V5} (hx : x ∈ X) : 0 ≤ nf X t x := by
  by_cases h : x ∈ t
  · exact ((nf_spec hX h5 ht).1 x h).ge
  · exact ((nf_spec hX h5 ht).2.1 x hx h).le

/-- A linear function that vanishes on a facet is a multiple of the supporting function. -/
lemma eq_smul_nf {t : Finset V5} (ht : IsFacet X t) {y : V5 →ₗ[ℝ] ℝ} (hy : ∀ x ∈ t, y x = 0) :
    y = y (∑ x ∈ X, x) • nf X t := by
  obtain ⟨n1, n2, n3⟩ := nf_spec hX h5 ht
  have hR : 0 < (X \ t).card := by rw [card_sdiff_of_subset ht.1, ht.2.1]; omega
  obtain ⟨p, hp⟩ := card_pos.mp hR
  obtain ⟨hpX, hpt⟩ := mem_sdiff.mp hp
  have hpos := n2 p hpX hpt
  have h0 := hX.form_ext (S := insert p t) (insert_subset hpX ht.1) (by rw [card_insert_of_notMem hpt, ht.2.1])
    (y := y - (y p / nf X t p) • nf X t) (by
      intro x hx
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hx with rfl | hx
      · rw [div_mul_cancel₀ _ hpos.ne', sub_self]
      · rw [hy x hx, n1 x hx]; ring)
  have h1 := sub_eq_zero.mp h0
  have h2 : y (∑ x ∈ X, x) = y p / nf X t p := by
    have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l (∑ x ∈ X, x)) h1
    simpa only [LinearMap.smul_apply, smul_eq_mul, n3, mul_one] using this
  rw [h2]; exact h1

/-- the facet on the other side of the triangle `t \ {x}` -/
lemma exists_across {t : Finset V5} (ht : IsFacet X t) {x : V5} (hx : x ∈ t) :
    ∃ t', IsFacet X t' ∧ t.erase x ⊆ t' ∧ t' ≠ t ∧ x ∉ t' := by
  have hs : IsFace X (t.erase x) := ht.face hX (erase_subset _ _) (by rw [card_erase_of_mem hx, ht.2.1])
  obtain ⟨p, q, hpq, hp, hq, h⟩ := facets_at_face hX h5 hs
  have key : ∃ t', IsFacet X t' ∧ t.erase x ⊆ t' ∧ t' ≠ t := by
    have hne : insert p (t.erase x) ≠ insert q (t.erase x) := fun e => by
      have : p ∈ insert q (t.erase x) := e ▸ mem_insert_self _ _
      exact (mem_insert.mp this).elim hpq (mem_sdiff.mp hp).2
    by_cases h1 : insert p (t.erase x) = t
    · exact ⟨_, ((h _).mpr (Or.inr rfl)).1, ((h _).mpr (Or.inr rfl)).2, fun e => hne (h1.trans e.symm)⟩
    · exact ⟨_, ((h _).mpr (Or.inl rfl)).1, ((h _).mpr (Or.inl rfl)).2, h1⟩
  obtain ⟨t', h1, h2, h3⟩ := key
  refine ⟨t', h1, h2, h3, fun h4 => h3 ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    by_cases hzx : z = x
    · rw [hzx]; exact h4
    · exact h2 (mem_erase.mpr ⟨hzx, hz⟩)
  · rw [h1.2.1, ht.2.1]

end

open Classical in
noncomputable def across (X t : Finset V5) (x : V5) : Finset V5 :=
  if h : ∃ t', IsFacet X t' ∧ t.erase x ⊆ t' ∧ t' ≠ t ∧ x ∉ t' then h.choose else t

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

lemma across_spec {t : Finset V5} (ht : IsFacet X t) {x : V5} (hx : x ∈ t) :
    IsFacet X (across X t x) ∧ t.erase x ⊆ across X t x ∧ across X t x ≠ t ∧ x ∉ across X t x := by
  have h := exists_across hX h5 ht hx
  rw [across, dif_pos h]; exact h.choose_spec

/-- **Linear programming step.**  Let `s` be a part of the facet `t`.  If crossing each triangle of `t` that contains `s`
leads to a higher facet, then `t` is the lowest of all facets that contain `s`. -/
lemma lowest {t s : Finset V5} (ht : IsFacet X t) (hs : s ⊆ t) {g : V5}
    (hup : ∀ x ∈ t \ s, nf X t g < nf X (across X t x) g) {t' : Finset V5} (ht' : IsFacet X t') (hs' : s ⊆ t')
    (hne : t' ≠ t) : nf X t g < nf X t' g := by
  classical
  set w := ∑ x ∈ X, x with hw
  let N : V5 → V5 →ₗ[ℝ] ℝ := fun x => nf X (across X t x)
  have hN : ∀ x ∈ t \ s, 0 < N x x ∧ (∀ z ∈ t, z ≠ x → N x z = 0) ∧ N x w = 1 := by
    intro x hx
    obtain ⟨hx1, _⟩ := mem_sdiff.mp hx
    obtain ⟨a1, a2, _, a4⟩ := across_spec hX h5 ht hx1
    obtain ⟨n1, n2, n3⟩ := nf_spec hX h5 a1
    exact ⟨n2 x (ht.1 hx1) a4, fun z hz hzx => n1 z (a2 (mem_erase.mpr ⟨hzx, hz⟩)), n3⟩
  obtain ⟨m1, m2, m3⟩ := nf_spec hX h5 ht'
  obtain ⟨n1, n2, n3⟩ := nf_spec hX h5 ht
  have h0 := eq_smul_nf hX h5 ht (y := nf X t' - ∑ x ∈ t \ s, (nf X t' x / N x x) • N x) (by
    intro z hz
    rw [LinearMap.sub_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    by_cases hzs : z ∈ s
    · rw [m1 z (hs' hzs), sum_eq_zero, sub_zero]
      intro x hx
      rw [(hN x hx).2.1 z hz (fun e => (mem_sdiff.mp hx).2 (e ▸ hzs)), mul_zero]
    · have hz' : z ∈ t \ s := mem_sdiff.mpr ⟨hz, hzs⟩
      rw [sum_eq_single_of_mem z hz' fun x hx hxz => by rw [(hN x hx).2.1 z hz hxz.symm, mul_zero]]
      rw [div_mul_cancel₀ _ (hN z hz').1.ne', sub_self])
  -- evaluate at `g` and at `w`
  set c := (nf X t' - ∑ x ∈ t \ s, (nf X t' x / N x x) • N x) w with hc
  have eg := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l g) h0
  rw [LinearMap.sub_apply, LinearMap.sum_apply] at hc
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at eg hc
  rw [m3] at hc
  have hc' : c = 1 - ∑ x ∈ t \ s, nf X t' x / N x x := by
    rw [hc]; congr 1
    exact sum_congr rfl fun x hx => by rw [(hN x hx).2.2, mul_one]
  have key : nf X t' g - nf X t g = ∑ x ∈ t \ s, nf X t' x / N x x * (N x g - nf X t g) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hc'] at eg
    linarith
  obtain ⟨x, hxt, hxt'⟩ : ∃ x ∈ t, x ∉ t' := by
    by_contra! hh
    exact hne (eq_of_subset_of_card_le hh (by rw [ht'.2.1, ht.2.1])).symm
  have : 0 < ∑ x ∈ t \ s, nf X t' x / N x x * (N x g - nf X t g) := by
    refine sum_pos' (fun z hz => ?_) ⟨x, mem_sdiff.mpr ⟨hxt, fun h => hxt' (hs' h)⟩, ?_⟩
    · exact mul_nonneg (div_nonneg (nf_nonneg hX h5 ht' (ht.1 (mem_sdiff.mp hz).1)) (hN z hz).1.le)
        (sub_nonneg.mpr (hup z hz).le)
    · have hz : x ∈ t \ s := mem_sdiff.mpr ⟨hxt, fun h => hxt' (hs' h)⟩
      exact mul_pos (div_pos (m2 x (ht.1 hxt) hxt') (hN x hz).1) (sub_pos.mpr (hup x hz))
  linarith

/-- A vector at which different facets have different heights. -/
lemma exists_height : ∃ g : V5, ∀ t t', IsFacet X t → IsFacet X t' → t ≠ t' → nf X t g ≠ nf X t' g := by
  classical
  let F := (surf X hX h5).facets
  obtain ⟨g, hg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ)
    (fun p : F.offDiag => nf X p.1.1 - nf X p.1.2) (by
      rintro ⟨⟨t, t'⟩, hp⟩
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
      have h1 := mem_facets.mp h1
      have h2 := mem_facets.mp h2
      simp only at h1 h2 h3 ⊢
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ t, x ∉ t' := by
        by_contra! hh
        exact h3 (eq_of_subset_of_card_le hh (by rw [h2.2.1, h1.2.1]))
      refine ⟨x, ?_⟩
      rw [LinearMap.sub_apply, (nf_spec hX h5 h1).1 x hx, zero_sub]
      exact neg_ne_zero.mpr ((nf_spec hX h5 h2).2.1 x (h1.1 hx) hx').ne')
  refine ⟨g, fun t t' h1 h2 h3 e => hg ⟨(t, t'), mem_offDiag.mpr ⟨mem_facets.mpr h1, mem_facets.mpr h2, h3⟩⟩ ?_⟩
  simp only [LinearMap.sub_apply, e, sub_self]

end

/-- The case count at one facet: three triangles, each leads up or down. -/
lemma three_count (R : Finset V5) (hR : R.card = 3) (u : V5 → Prop) [DecidablePred u] :
    (R.filter fun a => ∀ x ∈ R, x ≠ a → u x).card + (R.filter fun a => ∀ x ∈ R, x ≠ a → ¬ u x).card
      = 1 + 2 * (if ∀ x ∈ R, u x then 1 else 0) + 2 * (if ∀ x ∈ R, ¬ u x then 1 else 0) := by
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := card_eq_three.mp hR
  have e : ∀ P : V5 → Prop, [DecidablePred P] → (({a, b, c} : Finset V5).filter P).card
      = (if P a then 1 else 0) + ((if P b then 1 else 0) + (if P c then 1 else 0)) := by
    intro P _
    rw [card_filter, sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]
  rw [e, e]
  simp only [forall_mem_insert, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ne_eq,
    not_true, false_imp_iff, true_and, and_true, h1, h2, h3, h1.symm, h2.symm, h3.symm, not_false_eq_true, true_imp_iff]
  by_cases p : u a <;> by_cases q : u b <;> by_cases r : u c <;> simp [p, q, r]

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)

open Classical in
/-- the facets that contain `s` -/
noncomputable def star (s : Finset V5) : Finset (Finset V5) := (surf X hX h5).facets.filter fun t => s ⊆ t

open Classical in
/-- the neighbours of a corner -/
noncomputable def nbrs (v : V5) : Finset V5 := X.filter fun a => a ≠ v ∧ (star hX h5 {v, a}).Nonempty

lemma mem_star {s t : Finset V5} : t ∈ star hX h5 s ↔ IsFacet X t ∧ s ⊆ t := by
  classical
  rw [star, mem_filter, mem_facets]

open Classical in
/-- **Around a corner**: `(facets at v) + 4 = 2 (neighbours of v)`. -/
theorem corner_count {v : V5} (hv : (star hX h5 {v}).Nonempty) :
    (star hX h5 {v}).card + 4 = 2 * (nbrs hX h5 v).card := by
  obtain ⟨g, hg⟩ := exists_height hX h5
  let ht : Finset V5 → ℝ := fun t => nf X t g
  let up : Finset V5 → V5 → Prop := fun t x => ht t < ht (across X t x)
  -- lowest and highest facet over a set `s`
  have low : ∀ s t, IsFacet X t → s ⊆ t → ((∀ x ∈ t \ s, up t x) ↔ ∀ t' ∈ star hX h5 s, t' ≠ t → ht t < ht t') := by
    intro s t h1 h2
    constructor
    · intro hu t' h3 h4
      obtain ⟨h3, h3'⟩ := (mem_star hX h5).mp h3
      exact lowest hX h5 h1 h2 hu h3 h3' h4
    · intro h x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      obtain ⟨a1, a2, a3, _⟩ := across_spec hX h5 h1 hx1
      exact h _ ((mem_star hX h5).mpr ⟨a1, fun z hz => a2 (mem_erase.mpr ⟨fun e => hx2 (e ▸ hz), h2 hz⟩)⟩) a3
  have high : ∀ s t, IsFacet X t → s ⊆ t → ((∀ x ∈ t \ s, ¬ up t x) ↔ ∀ t' ∈ star hX h5 s, t' ≠ t → ht t' < ht t) := by
    intro s t h1 h2
    constructor
    · intro hu t' h3 h4
      obtain ⟨h3, h3'⟩ := (mem_star hX h5).mp h3
      have := lowest hX h5 h1 h2 (g := -g) (fun x hx => by
        obtain ⟨a1, _, a3, _⟩ := across_spec hX h5 h1 (mem_sdiff.mp hx).1
        rw [map_neg, map_neg, neg_lt_neg_iff]
        exact lt_of_le_of_ne (not_lt.mp (hu x hx)) (hg _ _ a1 h1 a3)) h3 h3' h4
      rwa [map_neg, map_neg, neg_lt_neg_iff] at this
    · intro h x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      obtain ⟨a1, a2, a3, _⟩ := across_spec hX h5 h1 hx1
      exact not_lt.mpr (h _ ((mem_star hX h5).mpr
        ⟨a1, fun z hz => a2 (mem_erase.mpr ⟨fun e => hx2 (e ▸ hz), h2 hz⟩)⟩) a3).le
  -- there is exactly one of each
  have one_low : ∀ s, (star hX h5 s).Nonempty →
      ((star hX h5 s).filter fun t => ∀ x ∈ t \ s, up t x).card = 1 := by
    intro s hs
    obtain ⟨t, h1, h2⟩ := exists_min_image _ ht hs
    rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext t'
    rw [mem_filter, mem_singleton]
    have h1' := (mem_star hX h5).mp h1
    have ht0 : ∀ x ∈ t \ s, up t x := (low s t h1'.1 h1'.2).mpr fun t' h3 h4 =>
      lt_of_le_of_ne (h2 t' h3) (hg _ _ h1'.1 ((mem_star hX h5).mp h3).1 h4.symm)
    constructor
    · rintro ⟨h3, h4⟩
      by_contra hne
      have h3' := (mem_star hX h5).mp h3
      have a1 := (low s t' h3'.1 h3'.2).mp h4 t h1 (Ne.symm hne)
      have a2 := h2 t' h3
      linarith
    · rintro rfl; exact ⟨h1, ht0⟩
  have one_high : ∀ s, (star hX h5 s).Nonempty →
      ((star hX h5 s).filter fun t => ∀ x ∈ t \ s, ¬ up t x).card = 1 := by
    intro s hs
    obtain ⟨t, h1, h2⟩ := exists_max_image _ ht hs
    rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext t'
    rw [mem_filter, mem_singleton]
    have h1' := (mem_star hX h5).mp h1
    have ht0 : ∀ x ∈ t \ s, ¬ up t x := (high s t h1'.1 h1'.2).mpr fun t' h3 h4 =>
      lt_of_le_of_ne (h2 t' h3) (hg _ _ ((mem_star hX h5).mp h3).1 h1'.1 h4)
    constructor
    · rintro ⟨h3, h4⟩
      by_contra hne
      have h3' := (mem_star hX h5).mp h3
      have a1 := (high s t' h3'.1 h3'.2).mp h4 t h1 (Ne.symm hne)
      have a2 := h2 t' h3
      linarith
    · rintro rfl; exact ⟨h1, ht0⟩
  -- double count of (neighbour, facet)
  have dbl : ∀ W : Finset V5 → V5 → Prop,
      (∀ a ∈ nbrs hX h5 v, ((star hX h5 {v, a}).filter fun t => ∀ x ∈ t \ {v, a}, W t x).card = 1) →
      (nbrs hX h5 v).card = ∑ t ∈ star hX h5 {v}, ((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → W t x).card := by
    intro W h1
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := nbrs hX h5 v) (t := star hX h5 {v})
      (fun a t => a ∈ t ∧ ∀ x ∈ t \ {v, a}, W t x)
    have e1 : ∀ a ∈ nbrs hX h5 v, (bipartiteAbove (fun a t => a ∈ t ∧ ∀ x ∈ t \ {v, a}, W t x) (star hX h5 {v}) a).card = 1 := by
      intro a ha
      rw [← h1 a ha]
      congr 1
      ext t
      simp only [bipartiteAbove, mem_filter, mem_star, insert_subset_iff, singleton_subset_iff]
      tauto
    have e2 : ∀ t ∈ star hX h5 {v}, (bipartiteBelow (fun a t => a ∈ t ∧ ∀ x ∈ t \ {v, a}, W t x) (nbrs hX h5 v) t).card
        = ((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → W t x).card := by
      intro t ht
      obtain ⟨ht, hvt⟩ := (mem_star hX h5).mp ht
      rw [singleton_subset_iff] at hvt
      congr 1
      ext a
      simp only [bipartiteBelow, nbrs, mem_filter, mem_sdiff, mem_singleton, mem_insert, not_or]
      constructor
      · rintro ⟨⟨_, h2, _⟩, h3, h4⟩
        exact ⟨⟨h3, h2⟩, fun x hx hxa => h4 x ⟨hx.1, hx.2, hxa⟩⟩
      · rintro ⟨⟨h3, h2⟩, h4⟩
        refine ⟨⟨ht.1 h3, h2, t, (mem_star hX h5).mpr ⟨ht, ?_⟩⟩, h3, fun x hx => h4 x ⟨hx.1, hx.2.1⟩ hx.2.2⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hvt
        · rw [mem_singleton.mp hz]; exact h3
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, smul_eq_mul, mul_one] at h
    exact h
  have ne : ∀ a ∈ nbrs hX h5 v, (star hX h5 {v, a}).Nonempty := fun a ha => (mem_filter.mp ha).2.2
  have d1 := dbl up fun a ha => one_low _ (ne a ha)
  have d2 : (nbrs hX h5 v).card = ∑ t ∈ star hX h5 {v},
      ((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → ¬ up t x).card := by
    have := dbl (fun t x => ¬ up t x) fun a ha => by convert one_high _ (ne a ha)
    convert this
  have s1 : ∑ t ∈ star hX h5 {v}, (if ∀ x ∈ t \ {v}, up t x then 1 else 0) = 1 := by
    rw [← card_filter]; exact one_low {v} hv
  have s2 : ∑ t ∈ star hX h5 {v}, (if ∀ x ∈ t \ {v}, ¬ up t x then 1 else 0) = 1 := by
    rw [← card_filter]; exact one_high {v} hv
  have tot : ∑ t ∈ star hX h5 {v}, (((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → up t x).card
      + ((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → ¬ up t x).card)
      = (star hX h5 {v}).card + 2 * 1 + 2 * 1 := by
    have : ∀ t ∈ star hX h5 {v}, (((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → up t x).card
        + ((t \ {v}).filter fun a => ∀ x ∈ t \ {v}, x ≠ a → ¬ up t x).card)
        = 1 + 2 * (if ∀ x ∈ t \ {v}, up t x then 1 else 0) + 2 * (if ∀ x ∈ t \ {v}, ¬ up t x then 1 else 0) := by
      intro t ht
      obtain ⟨ht, hvt⟩ := (mem_star hX h5).mp ht
      exact three_count _ (by rw [card_sdiff_of_subset hvt, ht.2.1]; rfl) _
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2, card_eq_sum_ones]
  rw [sum_add_distrib, ← d1, ← d2] at tot
  omega

/-- **Euler's relation** `E = F + V` for the surface of a convex shape. -/
theorem euler : (surf X hX h5).edges.card = (surf X hX h5).facets.card + (surf X hX h5).verts.card := by
  classical
  set K := surf X hX h5
  have h1 : ∀ v ∈ K.verts, (star hX h5 {v}).card + 4 = 2 * (nbrs hX h5 v).card := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := Surface.mem_verts.mp hv
    exact corner_count hX h5 ⟨t, (mem_star hX h5).mpr ⟨mem_facets.mp ht, singleton_subset_iff.mpr hvt⟩⟩
  have h2 : ∑ v ∈ K.verts, (star hX h5 {v}).card = 4 * K.facets.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.verts) (t := K.facets) (fun v t => v ∈ t)
    have a : ∀ v ∈ K.verts, (bipartiteAbove (fun v t => v ∈ t) K.facets v).card = (star hX h5 {v}).card := fun v _ => by
      congr 1; ext t
      simp only [bipartiteAbove, mem_filter, mem_star, singleton_subset_iff]
      rw [mem_facets]
    have b : ∀ t ∈ K.facets, (bipartiteBelow (fun v t => v ∈ t) K.verts t).card = 4 := fun t ht => by
      rw [← K.card4 t ht]; congr 1; ext v
      simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
      exact fun h => Surface.mem_verts.mpr ⟨t, ht, h⟩
    rw [sum_congr rfl a, sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
    exact h
  have h3 : ∑ v ∈ K.verts, (nbrs hX h5 v).card = 2 * K.edges.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.verts) (t := K.edges) (fun v e => v ∈ e)
    have pr : ∀ {v a : V5}, v ≠ a → (({v, a} : Finset V5) ∈ K.edges ↔ (star hX h5 {v, a}).Nonempty) := by
      intro v a hva
      rw [Surface.mem_edges]
      constructor
      · rintro ⟨t, ht, h, _⟩; exact ⟨t, (mem_star hX h5).mpr ⟨mem_facets.mp ht, h⟩⟩
      · rintro ⟨t, ht⟩
        obtain ⟨ht, h⟩ := (mem_star hX h5).mp ht
        exact ⟨t, mem_facets.mpr ht, h, card_pair hva⟩
    have a : ∀ v ∈ K.verts, (bipartiteAbove (fun v e => v ∈ e) K.edges v).card = (nbrs hX h5 v).card := by
      intro v _
      symm
      refine card_bij (fun a _ => ({v, a} : Finset V5)) ?_ ?_ ?_
      · intro a ha
        obtain ⟨_, h1, h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨(pr h1.symm).mpr h2, by simp⟩
      · intro a ha b _ e
        have hva := (mem_filter.mp ha).2.1
        have : a ∈ ({v, b} : Finset V5) := e ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left hva
      · intro e he
        obtain ⟨he, hve⟩ := mem_filter.mp he
        have : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, Surface.edges_card he]
        obtain ⟨a, ha⟩ := card_eq_one.mp this
        have ha' : a ∈ e.erase v := by rw [ha]; simp
        have hee : e = {v, a} := by rw [← insert_erase hve, ha]
        have hav := (mem_erase.mp ha').1
        obtain ⟨t, ht, het, _⟩ := Surface.mem_edges.mp he
        exact ⟨a, mem_filter.mpr ⟨(mem_facets.mp ht).1 (het (mem_erase.mp ha').2), hav,
          (pr hav.symm).mp (hee ▸ he)⟩, hee.symm⟩
    have b : ∀ e ∈ K.edges, (bipartiteBelow (fun v e => v ∈ e) K.verts e).card = 2 := fun e he => by
      rw [← Surface.edges_card he]; congr 1; ext v
      simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
      intro hv
      obtain ⟨t, ht, het, _⟩ := Surface.mem_edges.mp he
      exact Surface.mem_verts.mpr ⟨t, ht, het hv⟩
    rw [sum_congr rfl a, sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
    exact h
  have h4 := sum_congr (rfl : K.verts = K.verts) h1
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, h2, h3] at h4
  omega

/-- The triangles at one corner of a shape number at most `3 (|X| - 1)`. -/
lemma tris_at_corner (v : V5) (hv : v ∈ X) :
    ((surf X hX h5).tris.filter fun s => v ∈ s).card ≤ 3 * (X.card - 1) := by
  classical
  set K := surf X hX h5
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.tris.filter fun s => v ∈ s)
    (t := star hX h5 {v}) (fun s t => s ⊆ t)
  have a : ∀ s ∈ K.tris.filter fun s => v ∈ s, (bipartiteAbove (fun s t => s ⊆ t) (star hX h5 {v}) s).card = 2 := by
    intro s hs
    obtain ⟨hs, hvs⟩ := mem_filter.mp hs
    rw [← Surface.two' hs]; congr 1; ext t
    simp only [bipartiteAbove, mem_filter, mem_star, singleton_subset_iff]
    rw [mem_facets]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hvs⟩, h.2⟩⟩
  have b : ∀ t ∈ star hX h5 {v}, (bipartiteBelow (fun s t => s ⊆ t) (K.tris.filter fun s => v ∈ s) t).card = 3 := by
    intro t ht
    obtain ⟨ht, hvt⟩ := (mem_star hX h5).mp ht
    rw [singleton_subset_iff] at hvt
    have : bipartiteBelow (fun s t => s ⊆ t) (K.tris.filter fun s => v ∈ s) t
        = ((t.erase v).powersetCard 2).image fun p => insert v p := by
      ext s
      simp only [bipartiteBelow, mem_filter, mem_image, mem_powersetCard]
      constructor
      · rintro ⟨⟨hs, hvs⟩, hst⟩
        exact ⟨s.erase v, ⟨erase_subset_erase _ hst, by rw [card_erase_of_mem hvs, Surface.tris_card hs]⟩, insert_erase hvs⟩
      · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
        have hvp : v ∉ p := fun h => (mem_erase.mp (hp h)).1 rfl
        have hsub : insert v p ⊆ t := insert_subset hvt (hp.trans (erase_subset _ _))
        exact ⟨⟨Surface.mem_tris.mpr ⟨t, mem_facets.mpr ht, hsub, by rw [card_insert_of_notMem hvp, hp2]⟩,
          mem_insert_self _ _⟩, hsub⟩
    rw [this, card_image_of_injOn, card_powersetCard, card_erase_of_mem hvt, ht.2.1]
    · rfl
    · intro p hp q hq e
      have f : ∀ p ∈ (t.erase v).powersetCard 2, v ∉ p := fun p hp h =>
        (mem_erase.mp ((mem_powersetCard.mp hp).1 h)).1 rfl
      simp only at e
      rw [← erase_insert (f p hp), e, erase_insert (f q hq)]
  rw [sum_congr rfl a, sum_congr rfl b, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have hn : (nbrs hX h5 v).card ≤ X.card - 1 := by
    rw [← card_erase_of_mem hv]
    exact card_le_card fun a ha => mem_erase.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp ha).1⟩
  rcases (star hX h5 {v}).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty] at h; omega
  · have := corner_count hX h5 h0
    omega

/-- **The planar count** holds for the surface of every convex shape. -/
theorem planar : (surf X hX h5).PlanarLinks := by
  classical
  intro v H hvH
  set K := surf X hX h5
  set S := (H.powersetCard 2).filter fun p => insert v p ∈ K.tris
  rcases S.eq_empty_or_nonempty with h0 | ⟨p0, hp0⟩
  · rw [h0]; simp
  have hvX : v ∈ X := (mem_tris_surf.mp (mem_filter.mp hp0).2).1 (mem_insert_self _ _)
  set H' := H ∩ X
  have hvH' : v ∉ H' := fun h => hvH (mem_inter.mp h).1
  have hH' : H'.card ≤ H.card := card_le_card inter_subset_left
  have hS : S ⊆ H'.powersetCard 2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hp1, hc⟩ := mem_powersetCard.mp hp1
    exact mem_powersetCard.mpr ⟨subset_inter hp1 ((subset_insert _ _).trans (mem_tris_surf.mp hp2).1), hc⟩
  have hYX : insert v H' ⊆ X := insert_subset hvX inter_subset_right
  have hYc : (insert v H').card = H'.card + 1 := card_insert_of_notMem hvH'
  rcases Nat.lt_or_ge H'.card 4 with h4 | h4
  · have h1 := card_le_card hS
    rw [card_powersetCard] at h1
    have : H'.card.choose 2 ≤ 3 * H'.card := by
      interval_cases H'.card <;> decide
    omega
  · have hY := hX.mono hYX
    have hY5 : 5 ≤ (insert v H').card := by omega
    have h1 : S.card ≤ ((surf (insert v H') hY hY5).tris.filter fun s => v ∈ s).card := by
      refine card_le_card_of_injOn (fun p => insert v p) (fun p hp => ?_) fun p hp q hq e => ?_
      · refine mem_filter.mpr ⟨mem_tris_surf.mpr ((mem_tris_surf.mp (mem_filter.mp hp).2).mono hYX
          (insert_subset_insert _ (mem_powersetCard.mp (hS hp)).1)), mem_insert_self _ _⟩
      · have f : ∀ p ∈ S, v ∉ p := fun p hp h => hvH' ((mem_powersetCard.mp (hS hp)).1 h)
        simp only at e
        rw [← erase_insert (f p hp), e, erase_insert (f q hq)]
    have h2 := tris_at_corner hY hY5 v (mem_insert_self _ _)
    omega

end

end Shapes
