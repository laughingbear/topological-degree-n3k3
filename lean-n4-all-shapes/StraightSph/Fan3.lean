import StraightSph.Fan2

/-!
# Lemma 5 of Addendum 52: a closed positive family that covers one vector once is a straight sphere
-/
open Finset TwoPolygons Filter Topology

namespace Straight

/-- `u` lies in no hyperplane through three corners of a tetrahedron -/
def Gn (K : Multiset T4) (u : V4) : Prop := ∀ t ∈ K, G1 t u

variable {K : Multiset T4}

lemma OD_Gn (pos : ∀ t ∈ K, 0 < t.dt) : OD {u | Gn K u} := by
  classical
  have := OD.ball K.toFinset (fun t u => G1 t u) fun t ht => OD_G1 (pos t (Multiset.mem_toFinset.mp ht)).ne'
  simpa [Gn] using this

lemma OD_G2s {x : V4} (hx : Gn K x) : OD {u | ∀ t ∈ K, G2 t x u} := by
  classical
  have := OD.ball K.toFinset (fun t u => G2 t x u) fun t ht => OD_G2 (hx t (Multiset.mem_toFinset.mp ht))
  simpa using this

/-- `G2` is symmetric in the two vectors -/
lemma G2.symm {t : T4} {x u : V4} (h : G2 t x u) : G2 t u x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [D_swap12] <;> exact neg_ne_zero.mpr (by assumption)

/-- the number of covering tetrahedra is the same at all general vectors -/
lemma cnt_const (hK : Closed K) (pos : ∀ t ∈ K, 0 < t.dt) {u u' : V4} (hu : Gn K u) (hu' : Gn K u') : cnt K ∅ u = cnt K ∅ u' := by
  classical
  obtain ⟨x, ⟨hx, h1⟩, h2⟩ := ((OD_Gn pos).inter (OD_G2s hu)).inter (OD_G2s hu') |>.2.nonempty
  have d := cnt_diff pos ∅ hx hu hu' (fun t ht => (h1 t ht).symm) fun t ht => (h2 t ht).symm
  rw [star_sum hK ∅ (alt_cov x u u') fun t _ _ => ⟨fun h => absurd (empty_subset _) h, fun h => absurd (empty_subset _) h, fun h => absurd (empty_subset _) h,
    fun h => absurd (empty_subset _) h⟩] at d
  omega

/-- near a vector outside a triangle's cone the indicator with a general vector is constant -/
lemma cov_loc {x a b c v : V4} (h : D x a b c ≠ 0) (hv : v ∉ cone {a, b, c}) (h1 : x ∉ Submodule.span ℝ ({v, a, b} : Set V4))
    (h2 : x ∉ Submodule.span ℝ ({v, a, c} : Set V4)) (h3 : x ∉ Submodule.span ℝ ({v, b, c} : Set V4)) : ∃ k : ℤ, ∀ᶠ u in 𝓝 v, cov x a b c u = k := by
  classical
  let t : T4 := (x, a, b, c)
  have ht : t.dt ≠ 0 := h
  have ne := ne_of_D h
  by_cases hn : ∃ y ∈ t.cs, co t y v < 0
  · obtain ⟨y, hy, hlt⟩ := hn
    refine ⟨0, ?_⟩
    filter_upwards [(co_cont (t := t) y).continuousAt.eventually_lt continuousAt_const hlt] with u hu
    unfold cov
    rw [ite_eq_right]
    intro hc
    exact absurd ((cov_iff ht).mp hc y hy) (not_lt.mpr hu.le)
  · push Not at hn
    have hall : t.Cov v := by
      rw [cov_iff ht]
      intro y hy
      refine lt_of_le_of_ne (hn y hy) fun e => ?_
      have s := co_sum ht v
      rw [T4.sum ht] at s
      change v = co t x v • x + co t a v • a + co t b v • b + co t c v • c at s
      have hx0 : co t x v ≠ 0 := by
        intro e0
        rw [e0, zero_smul, zero_add] at s
        apply hv
        refine ⟨fun y => if y ∈ t.cs then co t y v else 0, fun y => by dsimp only; split_ifs with q; exacts [hn y q, le_rfl], ?_⟩
        rw [sum_insert (by simp [ne.2.2.2.1, ne.2.2.2.2.1]), sum_insert (by simp [ne.2.2.2.2.2]), sum_singleton]
        have m1 : a ∈ t.cs := by simp [T4.cs, t]
        have m2 : b ∈ t.cs := by simp [T4.cs, t]
        have m3 : c ∈ t.cs := by simp [T4.cs, t]
        simp only [m1, m2, m3, ite_true]
        rw [← add_assoc]; exact s
      have sol : ∀ r : V4, v = co t x v • x + r → x = (co t x v)⁻¹ • v - (co t x v)⁻¹ • r := by
        intro r hr
        rw [← smul_sub]
        conv_rhs => rw [show v - r = co t x v • x by rw [sub_eq_iff_eq_add]; exact hr]
        rw [smul_smul, inv_mul_cancel₀ hx0, one_smul]
      simp only [T4.cs, t, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx0 e.symm
      · apply h3
        rw [← e, zero_smul, add_zero] at s
        rw [sol (co t b v • b + co t c v • c) (by rw [← add_assoc]; exact s)]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)) <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · apply h2
        rw [← e, zero_smul, add_zero] at s
        rw [sol (co t a v • a + co t c v • c) (by rw [← add_assoc]; exact s)]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)) <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · apply h1
        rw [← e, zero_smul, add_zero] at s
        rw [sol (co t a v • a + co t b v • b) (by rw [← add_assoc]; exact s)]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)) <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    refine ⟨SignType.sign (D x a b c), ?_⟩
    filter_upwards [(cov_open ht).mem_nhds hall] with u hu
    unfold cov
    rw [ite_eq_left (show Covers x a b c u from hu)]

/-- `x` lies in no hyperplane through `v` and two corners -/
def G3 (t : T4) (v x : V4) : Prop := ∀ a ∈ t.cs, ∀ b ∈ t.cs, x ∉ Submodule.span ℝ ({v, a, b} : Set V4)

lemma OD_G3 (K : Multiset T4) (v : V4) : OD {x | ∀ t ∈ K, G3 t v x} := by
  classical
  have := OD.ball (K.toFinset.biUnion fun t => t.cs ×ˢ t.cs) (fun p x => x ∉ Submodule.span ℝ ({v, p.1, p.2} : Set V4)) fun p _ => OD_span3 v p.1 p.2
  have e : {x | ∀ t ∈ K, G3 t v x} = {x | ∀ p ∈ K.toFinset.biUnion fun t => t.cs ×ˢ t.cs, x ∉ Submodule.span ℝ ({v, p.1, p.2} : Set V4)} := by
    ext x
    constructor
    · intro h p hp
      obtain ⟨t, ht, hp⟩ := mem_biUnion.mp hp
      exact h t (Multiset.mem_toFinset.mp ht) p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
    · intro h t ht a ha b hb
      exact h (a, b) (mem_biUnion.mpr ⟨t, Multiset.mem_toFinset.mpr ht, mem_product.mpr ⟨ha, hb⟩⟩)
  rw [e]; exact this

/-- **the star of a face is covered evenly near each of its inner points** -/
lemma star_const (hK : Closed K) (pos : ∀ t ∈ K, 0 < t.dt) {F : Finset V4} {v : V4} (hF : ∀ t ∈ K, F ⊆ t.cs → ∀ f ∈ F, 0 < co t f v) :
    ∃ G : Set V4, OD G ∧ ∃ N ∈ 𝓝 v, ∀ u ∈ N ∩ G, ∀ u' ∈ N ∩ G, cnt K F u = cnt K F u' := by
  classical
  obtain ⟨x, hx, hx3⟩ := ((OD_Gn pos).inter (OD_G3 K v)).2.nonempty
  -- a triangle of the star that misses a corner of `F`
  have loc : ∀ t ∈ K, F ⊆ t.cs → ∀ a b c, ({a, b, c} : Finset V4) ⊆ t.cs → D x a b c ≠ 0 → ¬ F ⊆ {a, b, c} → ∃ k : ℤ, ∀ᶠ u in 𝓝 v, cov x a b c u = k := by
    intro t ht hFt a b c hs hD hn
    obtain ⟨f, hf, hfn⟩ := not_subset.mp hn
    have ma := hs (by simp : a ∈ ({a, b, c} : Finset V4))
    have mb := hs (by simp : b ∈ ({a, b, c} : Finset V4))
    have mc := hs (by simp : c ∈ ({a, b, c} : Finset V4))
    refine cov_loc hD ?_ (hx3 t ht a ma b mb) (hx3 t ht a ma c mc) (hx3 t ht b mb c mc)
    rintro ⟨y, _, e⟩
    have e' : v = ∑ z ∈ t.cs, (if z ∈ ({a, b, c} : Finset V4) then y z else 0) • z := by
      rw [e, ← sum_subset hs fun z _ hz => by rw [ite_eq_right hz, zero_smul]]
      exact sum_congr rfl fun z hz => by rw [ite_eq_left hz]
    have := co_eq (pos t ht).ne' e' f (hFt hf)
    rw [ite_eq_right hfn] at this
    exact absurd (hF t ht hFt f hf) (by rw [this]; exact lt_irrefl _)
  let P : T4 → V4 → Prop := fun t u => ∀ a b c, ({a, b, c} : Finset V4) ⊆ t.cs → D x a b c ≠ 0 → ¬ F ⊆ {a, b, c} → ∀ k : ℤ, (∀ᶠ u in 𝓝 v, cov x a b c u = k) → cov x a b c u = k
  have hP : ∀ t ∈ K, F ⊆ t.cs → ∀ᶠ u in 𝓝 v, P t u := by
    intro t ht hFt
    have : ∀ p ∈ t.cs ×ˢ t.cs ×ˢ t.cs, ∀ᶠ u in 𝓝 v, D x p.1 p.2.1 p.2.2 ≠ 0 → ¬ F ⊆ {p.1, p.2.1, p.2.2} → ∀ k : ℤ, (∀ᶠ u in 𝓝 v, cov x p.1 p.2.1 p.2.2 u = k) → cov x p.1 p.2.1 p.2.2 u = k := by
      rintro ⟨a, b, c⟩ hp
      simp only [mem_product] at hp
      by_cases q : D x a b c ≠ 0 ∧ ¬ F ⊆ {a, b, c}
      · obtain ⟨k, hk⟩ := loc t ht hFt a b c (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exacts [hp.1, hp.2.1, hp.2.2]) q.1 q.2
        filter_upwards [hk] with u hu _ _ k' hk'
        obtain ⟨w, w1, w2⟩ := (hk.and hk').exists
        rw [hu, ← w1, w2]
      · exact Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ q
    filter_upwards [(Filter.eventually_all_finset _).mpr this] with u hu a b c hs hD hn k hk
    exact hu (a, b, c) (by simp only [mem_product]; exact ⟨hs (by simp), hs (by simp), hs (by simp)⟩) hD hn k hk
  have hN : ∀ᶠ u in 𝓝 v, ∀ t ∈ K.toFinset, F ⊆ t.cs → P t u := by
    rw [Filter.eventually_all_finset]
    intro t ht
    by_cases q : F ⊆ t.cs
    · filter_upwards [hP t (Multiset.mem_toFinset.mp ht) q] with u hu _ using hu
    · exact Eventually.of_forall fun u h => absurd h q
  refine ⟨_, (OD_Gn pos).inter (OD_G2s hx), _, hN, ?_⟩
  rintro u ⟨n1, g1, g2⟩ u' ⟨n1', g1', g2'⟩
  have d := cnt_diff pos F hx g1 g1' g2 g2'
  have same : ∀ t ∈ K, F ⊆ t.cs → ∀ a b c, ({a, b, c} : Finset V4) ⊆ t.cs → D x a b c ≠ 0 → ¬ F ⊆ {a, b, c} → cov x a b c u - cov x a b c u' = 0 := by
    intro t ht hFt a b c hs hD hn
    obtain ⟨k, hk⟩ := loc t ht hFt a b c hs hD hn
    rw [n1 t (Multiset.mem_toFinset.mpr ht) hFt a b c hs hD hn k hk, n1' t (Multiset.mem_toFinset.mpr ht) hFt a b c hs hD hn k hk, sub_self]
  rw [star_sum hK F (alt_cov x u u') fun t ht hFt => ?_] at d
  · omega
  · have g := hx t ht
    refine ⟨same t ht hFt _ _ _ ?_ g.1, same t ht hFt _ _ _ ?_ g.2.1, same t ht hFt _ _ _ ?_ g.2.2.1, same t ht hFt _ _ _ ?_ g.2.2.2⟩ <;>
      · intro z hz; simp only [T4.cs, mem_insert, mem_singleton] at hz ⊢; tauto

lemma cnt_ge {F : Finset V4} {u : V4} {t : T4} (ht : t ∈ K) (hF : F ⊆ t.cs) (hu : t.Cov u) : 1 ≤ cnt K F u := by
  classical
  obtain ⟨K', rfl⟩ := Multiset.exists_cons_of_mem ht
  unfold cnt
  rw [Multiset.map_cons, Multiset.sum_cons, ite_eq_left hF, ite_eq_left hu]
  have : 0 ≤ (K'.map fun t => if F ⊆ t.cs then (if t.Cov u then (1 : ℤ) else 0) else 0).sum := by
    refine Multiset.sum_nonneg fun y hy => ?_
    obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hy
    split_ifs <;> norm_num
  linarith

lemma cnt_ex {F : Finset V4} {u : V4} (h : 1 ≤ cnt K F u) : ∃ t ∈ K, F ⊆ t.cs ∧ t.Cov u := by
  classical
  by_contra hn
  push Not at hn
  have : cnt K F u = 0 := by
    unfold cnt
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
    split_ifs with h1 h2
    · exact absurd h2 (hn s hs h1)
    · rfl
    · rfl
  omega

/-- two different entries that cover `u` count twice -/
lemma cnt_two {u : V4} {t t' : T4} (ht : t ∈ K) (ht' : t' ∈ K) (hne : t ≠ t') (hu : t.Cov u) (hu' : t'.Cov u) : 2 ≤ cnt K ∅ u := by
  classical
  obtain ⟨K', rfl⟩ := Multiset.exists_cons_of_mem ht
  have m : t' ∈ K' := (Multiset.mem_cons.mp ht').resolve_left hne.symm
  have := cnt_ge (F := ∅) m (empty_subset _) hu'
  unfold cnt at this ⊢
  rw [Multiset.map_cons, Multiset.sum_cons, ite_eq_left (empty_subset _), ite_eq_left hu]
  linarith

/-- **Lemma 5 of Addendum 52.** -/
theorem fan_of_closed (hK : Closed K) (pos : ∀ t ∈ K, 0 < t.dt) {t0 : T4} {K' : Multiset T4} (h0 : K = t0 ::ₘ K') {z : V4} (hz : t0.Cov z) (hn : ∀ t ∈ K', z ∉ cone t.cs) :
    StraightSphere (K.toFinset.image T4.cs) := by
  classical
  have m0 : t0 ∈ K := h0 ▸ Multiset.mem_cons_self _ _
  -- every general vector is covered exactly once
  have one : ∀ u, Gn K u → cnt K ∅ u = 1 := by
    have hop : ∀ᶠ u in 𝓝 z, t0.Cov u ∧ ∀ t ∈ K'.toFinset, u ∉ cone t.cs := by
      refine (show ∀ᶠ u in 𝓝 z, t0.Cov u from (cov_open (pos t0 m0).ne').mem_nhds hz).and ?_
      rw [Filter.eventually_all_finset]
      intro t ht
      have mt := Multiset.mem_toFinset.mp ht
      exact (cone_closed (pos t (h0 ▸ Multiset.mem_cons_of_mem mt)).ne').isOpen_compl.mem_nhds (hn t mt)
    obtain ⟨w, hw, hg⟩ := mem_closure_iff_nhds.mp ((OD_Gn pos).2 z) _ hop
    have hw1 : cnt K ∅ w = 1 := by
      unfold cnt
      rw [h0, Multiset.map_cons, Multiset.sum_cons, ite_eq_left (empty_subset _), ite_eq_left hw.1, Multiset.sum_eq_zero, add_zero]
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
      rw [ite_eq_left (empty_subset _), ite_eq_right]
      intro hc
      refine hw.2 s (Multiset.mem_toFinset.mpr hs) ?_
      have ps := (pos s (h0 ▸ Multiset.mem_cons_of_mem hs)).ne'
      exact (mem_cone_iff ps).mpr fun x hx => ((cov_iff ps).mp hc x hx).le
    intro u hu
    rw [cnt_const hK pos hu hg, hw1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hT
    exact T4.card (pos t (Multiset.mem_toFinset.mp ht)).ne'
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hT
    exact T4.indep (pos t (Multiset.mem_toFinset.mp ht)).ne'
  · -- covering: the union of the cones is closed and holds a dense set
    have cl : IsClosed (⋃ t ∈ K.toFinset, cone t.cs) := by
      refine isClosed_biUnion_finset fun t ht => cone_closed (pos t (Multiset.mem_toFinset.mp ht)).ne'
    have sub : {u | Gn K u} ⊆ ⋃ t ∈ K.toFinset, cone t.cs := by
      intro u hu
      obtain ⟨t, ht, _, hc⟩ := cnt_ex (F := ∅) (one u hu).ge
      have ps := (pos t ht).ne'
      exact Set.mem_biUnion (Multiset.mem_toFinset.mpr ht) ((mem_cone_iff ps).mpr fun x hx => ((cov_iff ps).mp hc x hx).le)
    intro v
    have hv : v ∈ ⋃ t ∈ K.toFinset, cone t.cs := closure_minimal sub cl ((OD_Gn pos).2 v)
    obtain ⟨t, ht, hv⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨_, mem_image_of_mem _ ht, hv⟩
  · intro T hT T' hT'
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hT
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hT'
    rw [Multiset.mem_toFinset] at ht ht'
    refine Set.Subset.antisymm ?_ (Set.subset_inter (cone_mono inter_subset_left) (cone_mono inter_subset_right))
    rintro v ⟨hv, hv'⟩
    -- the star of the face of `t` that holds `v` covers everything near `v`
    have key : ∀ t ∈ K, v ∈ cone t.cs → ∃ G : Set V4, OD G ∧ ∃ N ∈ 𝓝 v, ∀ u ∈ N ∩ G, ∃ s ∈ K, (t.cs.filter fun x => 0 < co t x v) ⊆ s.cs ∧ s.Cov u := by
      intro t ht hv
      have pt := (pos t ht).ne'
      set F := t.cs.filter fun x => 0 < co t x v with hF
      have ev : v = ∑ x ∈ F, co t x v • x := by
        conv_lhs => rw [co_sum pt v]
        symm
        refine sum_subset (filter_subset _ _) fun x hx hxn => ?_
        have := (mem_cone_iff pt).mp hv x hx
        have : co t x v = 0 := le_antisymm (not_lt.mp fun q => hxn (mem_filter.mpr ⟨hx, q⟩)) this
        rw [this, zero_smul]
      obtain ⟨G, hG, N, hN, hc⟩ := star_const (F := F) (v := v) hK pos fun s hs hFs f hf => by
        have e' : v = ∑ x ∈ s.cs, (if x ∈ F then co t x v else 0) • x := by
          conv_lhs => rw [ev]
          rw [← sum_subset hFs fun z _ hz => by rw [ite_eq_right hz, zero_smul]]
          exact sum_congr rfl fun z hz => by rw [ite_eq_left hz]
        rw [co_eq (pos s hs).ne' e' f (hFs hf), ite_eq_left hf]
        exact (mem_filter.mp hf).2
      refine ⟨G, hG, N, hN, fun u hu => cnt_ex ?_⟩
      obtain ⟨u', hu1, hu2⟩ := mem_closure_iff_nhds.mp (cov_dense pt hv) _ (interior_mem_nhds.mpr hN)
      obtain ⟨w, ⟨w1, w2⟩, w3⟩ := hG.2.inter_open_nonempty _ (isOpen_interior.inter (cov_open pt)) ⟨u', hu1, hu2⟩
      rw [hc u hu w ⟨interior_subset w1, w3⟩]
      exact cnt_ge ht (filter_subset _ _) w2
    obtain ⟨G, hG, N, hN, hc⟩ := key t ht hv
    obtain ⟨G', hG', N', hN', hc'⟩ := key t' ht' hv'
    obtain ⟨w, ⟨w1, w4⟩, w2, w3⟩ := ((hG.inter hG').inter (OD_Gn pos)).2.inter_nhds_nonempty (inter_mem hN hN')
    obtain ⟨s, hs, s1, s2⟩ := hc w ⟨w2, w1.1⟩
    obtain ⟨s', hs', s1', s2'⟩ := hc' w ⟨w3, w1.2⟩
    have es : s = s' := by
      by_contra hne
      have := cnt_two hs hs' hne s2 s2'
      rw [one w w4] at this; omega
    subst es
    -- both faces are the support of `v` in `s`
    have sup : ∀ t ∈ K, v ∈ cone t.cs → (t.cs.filter fun x => 0 < co t x v) ⊆ s.cs → ∀ x ∈ s.cs, co s x v = if x ∈ t.cs.filter (fun x => 0 < co t x v) then co t x v else 0 := by
      intro t ht hv hsub
      have pt := (pos t ht).ne'
      refine co_eq (pos s hs).ne' ?_
      conv_lhs => rw [co_sum pt v]
      rw [← sum_subset hsub fun z _ hz => by rw [ite_eq_right hz, zero_smul]]
      symm
      rw [sum_congr rfl fun z hz => by rw [ite_eq_left hz]]
      refine sum_subset (filter_subset _ _) fun x hx hxn => ?_
      have := (mem_cone_iff pt).mp hv x hx
      have : co t x v = 0 := le_antisymm (not_lt.mp fun q => hxn (mem_filter.mpr ⟨hx, q⟩)) this
      rw [this, zero_smul]
    have p1 := sup t ht hv s1
    have p2 := sup t' ht' hv' s1'
    have pt := (pos t ht).ne'
    refine ⟨fun x => if x ∈ t.cs then co t x v else 0, fun x => by dsimp only; split_ifs with q; exacts [(mem_cone_iff pt).mp hv x q, le_rfl], ?_⟩
    conv_lhs => rw [co_sum pt v]
    symm
    rw [sum_congr rfl fun x hx => show _ = co t x v • x by dsimp only; rw [ite_eq_left (mem_inter.mp hx).1]]
    refine sum_subset inter_subset_left fun x hx hxn => ?_
    have hx' : x ∉ t'.cs := fun q => hxn (mem_inter.mpr ⟨hx, q⟩)
    by_cases q : 0 < co t x v
    · exfalso
      have m : x ∈ t.cs.filter fun x => 0 < co t x v := mem_filter.mpr ⟨hx, q⟩
      have a := p1 x (s1 m)
      have b := p2 x (s1 m)
      rw [ite_eq_left m] at a
      rw [ite_eq_right fun r => hx' (mem_filter.mp r).1] at b
      linarith
    · have := (mem_cone_iff pt).mp hv x hx
      rw [le_antisymm (not_lt.mp q) this, zero_smul]

end Straight
#print axioms Straight.fan_of_closed
