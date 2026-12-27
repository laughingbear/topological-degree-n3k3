import BelowSixth.Levels

/-!
# P707, step 2, part 7: connected links
A set of facets that contain `s` and that is closed under crossing the triangles through `s` is empty or contains all
facets through `s`.  The same inside the part that is visible from a point.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card)
include hX h5

/-- `lowest` of `Link.lean` with `≤` -/
lemma lowest_weak {t s : Finset V5} (ht : IsFacet X t) (hs : s ⊆ t) {g : V5}
    (hup : ∀ x ∈ t \ s, nf X t g ≤ nf X (across X t x) g) {t' : Finset V5} (ht' : IsFacet X t') (hs' : s ⊆ t') :
    nf X t g ≤ nf X t' g := by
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
      rw [sum_eq_single_of_mem z hz' fun x hx hne => by rw [(hN x hx).2.1 z hz hne.symm, mul_zero],
        div_mul_cancel₀ _ (hN z hz').1.ne', sub_self])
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
  have : 0 ≤ ∑ x ∈ t \ s, nf X t' x / N x x * (N x g - nf X t g) :=
    sum_nonneg fun z hz => mul_nonneg
      (div_nonneg (nf_nonneg hX h5 ht' (ht.1 (mem_sdiff.mp hz).1)) (hN z hz).1.le) (sub_nonneg.mpr (hup z hz))
  linarith

/-- **The facets through `s` are connected.** -/
lemma star_conn {s : Finset V5} {A : Finset (Finset V5)} (hne : A.Nonempty) (hA : ∀ t ∈ A, IsFacet X t ∧ s ⊆ t)
    (hcl : ∀ t ∈ A, ∀ x ∈ t \ s, across X t x ∈ A) {t' : Finset V5} (ht' : IsFacet X t') (hs' : s ⊆ t') : t' ∈ A := by
  classical
  by_contra hn
  obtain ⟨t, ht, hmin⟩ := exists_min_image A (fun t => nf X t (∑ x ∈ t', x)) hne
  have h := lowest_weak hX h5 (hA t ht).1 (hA t ht).2 (g := ∑ x ∈ t', x) (fun x hx => hmin _ (hcl t ht x hx)) ht' hs'
  have h0 : nf X t' (∑ x ∈ t', x) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun x hx => (nf_spec hX h5 ht').1 x hx
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ t', x ∉ t := by
    by_contra! hh
    exact hn (eq_of_subset_of_card_le hh (by rw [(hA t ht).1.2.1, ht'.2.1]) ▸ ht)
  have : 0 < nf X t (∑ x ∈ t', x) := by
    rw [map_sum]
    exact sum_pos' (fun z hz => nf_nonneg hX h5 (hA t ht).1 (ht'.1 hz)) ⟨x, hx, (nf_spec hX h5 (hA t ht).1).2.1 x (ht'.1 hx) hxt⟩
  linarith

lemma across_symm {t : Finset V5} (ht : IsFacet X t) {x : V5} (hx : x ∈ t) :
    ∃ y ∈ across X t x, y ∉ t ∧ (across X t x).erase y = t.erase x ∧ across X (across X t x) y = t := by
  classical
  obtain ⟨a1, a2, a3, a4⟩ := across_spec hX h5 ht hx
  have c : (across X t x \ t.erase x).card = 1 := by
    rw [card_sdiff_of_subset a2, a1.2.1, card_erase_of_mem hx, ht.2.1]
  obtain ⟨y, hy⟩ := card_eq_one.mp c
  have hy' : y ∈ across X t x \ t.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨y1, y2⟩ := mem_sdiff.mp hy'
  have yx : y ≠ x := fun e => a4 (e ▸ y1)
  have yt : y ∉ t := fun h => y2 (mem_erase.mpr ⟨yx, h⟩)
  have e : (across X t x).erase y = t.erase x := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; exact mem_erase.mpr ⟨fun e => y2 (e ▸ hz), a2 hz⟩
    · rw [card_erase_of_mem y1, a1.2.1, card_erase_of_mem hx, ht.2.1]
  refine ⟨y, y1, yt, e, ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := across_spec hX h5 a1 y1
  rw [e] at b2
  obtain ⟨p, q, _, _, _, h⟩ := facets_at_face hX h5 (ht.face hX (erase_subset x t) (by rw [card_erase_of_mem hx, ht.2.1]))
  have m1 := (h t).mp ⟨ht, erase_subset _ _⟩
  have m2 := (h _).mp ⟨a1, a2⟩
  have m3 := (h _).mp ⟨b1, b2⟩
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
  · exact m3.trans m1.symm
  · exact absurd (m2.trans m1.symm) a3
  · exact m3.trans m1.symm
  · exact absurd (m3.trans m2.symm) b3
  · exact absurd (m3.trans m2.symm) b3
  · exact m3.trans m1.symm
  · exact absurd (m2.trans m1.symm) a3
  · exact m3.trans m1.symm

/-- **The facets through `s` that are visible from `g` are connected.** -/
lemma vis_conn {s : Finset V5} {g : V5} {A : Finset (Finset V5)} (hne : A.Nonempty)
    (hA : ∀ t ∈ A, IsFacet X t ∧ s ⊆ t ∧ nf X t g < 0)
    (hcl : ∀ t ∈ A, ∀ x ∈ t \ s, nf X (across X t x) g < 0 → across X t x ∈ A) {t' : Finset V5} (ht' : IsFacet X t')
    (hs' : s ⊆ t') (hv : nf X t' g < 0) : t' ∈ A := by
  classical
  by_contra hn
  let F := (tets X).filter fun t => s ⊆ t
  let B := F.filter fun t => nf X t g < 0 ∧ t ∉ A
  have mF : ∀ {t}, t ∈ F ↔ IsFacet X t ∧ s ⊆ t := by intro t; rw [mem_filter, mem_tets]
  have hB : B.Nonempty := ⟨t', mem_filter.mpr ⟨mF.mpr ⟨ht', hs'⟩, hv, hn⟩⟩
  -- a small generic change of `g`
  obtain ⟨g0, hg0⟩ := exists_height hX h5
  obtain ⟨g', h1, h2⟩ : ∃ g' : V5, (∀ t ∈ F, ∀ r ∈ F, nf X t g < 0 → 0 ≤ nf X r g → nf X t g' < nf X r g') ∧
      ∀ t ∈ F, ∀ r ∈ F, t ≠ r → nf X t g' ≠ nf X r g' := by
    have ev : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), (∀ t ∈ F, ∀ r ∈ F, nf X t g < 0 → 0 ≤ nf X r g →
        nf X t (g + e • g0) < nf X r (g + e • g0)) ∧ ∀ t ∈ F, ∀ r ∈ F, t ≠ r →
          nf X t (g + e • g0) ≠ nf X r (g + e • g0) := by
      refine Filter.Eventually.and ?_ ?_
      · rw [Filter.eventually_all_finset]; intro t ht
        rw [Filter.eventually_all_finset]; intro r hr
        by_cases c : nf X t g < 0 ∧ 0 ≤ nf X r g
        · have : Filter.Tendsto (fun e : ℝ => nf X r (g + e • g0) - nf X t (g + e • g0)) (nhds 0)
              (nhds (nf X r g - nf X t g)) := by
            have : Continuous fun e : ℝ => nf X r (g + e • g0) - nf X t (g + e • g0) := by
              simp only [map_add, map_smul, smul_eq_mul]; fun_prop
            have := this.tendsto 0
            simpa using this
          have := (this.eventually (lt_mem_nhds (show (0 : ℝ) < nf X r g - nf X t g by linarith [c.1, c.2]))).filter_mono
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
          filter_upwards [this] with e he _ _; linarith
        · exact Filter.Eventually.of_forall fun e a b => absurd ⟨a, b⟩ c
      · rw [Filter.eventually_all_finset]; intro t ht
        rw [Filter.eventually_all_finset]; intro r hr
        by_cases c : t = r
        · exact Filter.Eventually.of_forall fun e a => absurd c a
        · have ne := hg0 t r (mF.mp ht).1 (mF.mp hr).1 c
          -- at most one value of `e` gives equality
          set e0 := (nf X r g - nf X t g) / (nf X t g0 - nf X r g0) with he0
          have fin : ∀ e : ℝ, nf X t (g + e • g0) = nf X r (g + e • g0) → e = e0 := by
            intro e he
            simp only [map_add, map_smul, smul_eq_mul] at he
            rw [he0, eq_div_iff (sub_ne_zero.mpr ne)]; linarith
          by_cases z : 0 < e0
          · have := (gt_mem_nhds z).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
            have : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), e < e0 := this
            filter_upwards [this] with e he _ h; rw [fin e h] at he; exact lt_irrefl _ he
          · filter_upwards [self_mem_nhdsWithin] with e he _ h
            rw [fin e h] at he; exact z he
    obtain ⟨e, h1, h2⟩ := ev.exists
    exact ⟨_, h1, h2⟩
  -- the lowest facet of `A` and the lowest facet of `B` are both the lowest of all
  have low : ∀ D : Finset (Finset V5), D ⊆ F → (∀ t ∈ D, nf X t g < 0) →
      (∀ t ∈ D, ∀ x ∈ t \ s, nf X (across X t x) g < 0 → across X t x ∈ D) → D.Nonempty →
      ∃ t ∈ D, ∀ r ∈ F, r ≠ t → nf X t g' < nf X r g' := by
    intro D hD hneg hcl hne
    obtain ⟨t, ht, hmin⟩ := exists_min_image D (fun t => nf X t g') hne
    have hf := mF.mp (hD ht)
    refine ⟨t, ht, fun r hr hrt => ?_⟩
    refine lowest hX h5 hf.1 hf.2 (fun x hx => ?_) (mF.mp hr).1 (mF.mp hr).2 hrt
    obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
    obtain ⟨a1, a2, a3, a4⟩ := across_spec hX h5 hf.1 x1
    have hs2 : s ⊆ across X t x := fun z hz => a2 (mem_erase.mpr ⟨fun e => x2 (e ▸ hz), hf.2 hz⟩)
    have aF : across X t x ∈ F := mF.mpr ⟨a1, hs2⟩
    by_cases c : nf X (across X t x) g < 0
    · exact lt_of_le_of_ne (hmin _ (hcl t ht x hx c)) (h2 t (hD ht) _ aF a3.symm)
    · exact h1 t (hD ht) _ aF (hneg t ht) (not_lt.mp c)
  obtain ⟨t, ht, l1⟩ := low A (fun t ht => mF.mpr ⟨(hA t ht).1, (hA t ht).2.1⟩) (fun t ht => (hA t ht).2.2) hcl hne
  obtain ⟨r, hr, l2⟩ := low B (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2.1) (by
    intro t ht x hx hneg
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp ht
    obtain ⟨c1, c2⟩ := mF.mp b1
    obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
    obtain ⟨a1, a2, a3, a4⟩ := across_spec hX h5 c1 x1
    have hs2 : s ⊆ across X t x := fun z hz => a2 (mem_erase.mpr ⟨fun e => x2 (e ▸ hz), c2 hz⟩)
    refine mem_filter.mpr ⟨mF.mpr ⟨a1, hs2⟩, hneg, fun hh => b3 ?_⟩
    obtain ⟨y, y1, y2, _, y4⟩ := across_symm hX h5 c1 x1
    have := hcl _ hh y (mem_sdiff.mpr ⟨y1, fun h => y2 (c2 h)⟩)
    rw [y4] at this; exact this b2) hB
  have rA : r ∉ A := (mem_filter.mp hr).2.2
  have tr : t ≠ r := fun e => rA (e ▸ ht)
  have := l1 r (mem_filter.mp hr).1 tr.symm
  have := l2 t (mF.mpr ⟨(hA t ht).1, (hA t ht).2.1⟩) tr
  linarith

end

end Shapes.P707
