import BelowSixth.Ball

/-!
# P707, step 2, part 10: the two fans of an edge
They share no inner side and (degree > 3) no triangle; every fan triangle lies on a tetrahedron of the ball; numbers.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

lemma sgn3 {a b c : ℝ} (h1 : a * b < 0) (h2 : 0 < b * c) : a * c < 0 := by
  rcases mul_neg_iff.mp h1 with ⟨x, y⟩ | ⟨x, y⟩
  · exact mul_neg_of_pos_of_neg x ((mposn y).mp h2)
  · exact mul_neg_of_neg_of_pos x ((mpos y).mp h2)

lemma hole_sub {v : V5} {T : Finset V5} (h : T ∈ hole X v) : T ⊆ X := (mem_hole.mp h).1

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
include hX h8 hp hq hpq

/-- a triangle `q e` of a fan triangle whose tetrahedron `p q e` is not in the surface is no face of `X` -/
lemma not_face {e : Finset V5} (h2 : e.card = 2) (hpe : p ∉ e) (hqe : q ∉ e) (heX : e ⊆ X)
    (hA : insert p (insert q e) ∉ tets X) (hT : ∃ T ∈ hole X p, insert q e ⊆ T) :
    IsFace (X.erase p) (insert q e) ∧ ¬ IsFace X (insert q e) := by
  classical
  obtain ⟨T, hT, heT⟩ := hT
  have hX' := hX.mono (erase_subset p X)
  have c3 : (insert q e).card = 3 := by rw [card_insert_of_notMem hqe, h2]
  have hpτ : p ∉ insert q e := by rw [mem_insert, not_or]; exact ⟨hpq, hpe⟩
  have hτ : insert q e ⊆ X.erase p := subset_erase.mpr ⟨insert_subset hq heX, hpτ⟩
  have f1 : IsFace (X.erase p) (insert q e) :=
    (mem_tets.mp ((tets_erase hX hp (by omega)).mpr (Or.inr hT))).face hX' heT c3
  refine ⟨f1, fun f2 => ?_⟩
  have cs := caps_spec hX hp (by omega) hτ c3
  rw [ite_eq_right hA] at cs
  -- the two facets of `X` on this triangle
  obtain ⟨a, b, hab, ha, hb, hf⟩ := facets_at_face hX (by omega) f2
  obtain ⟨a', b', _, _, _, hf'⟩ := facets_at_face hX' (erase_card5 (by omega) hp) f1
  have g : ∀ c, c ∈ X \ insert q e → IsFacet X (insert c (insert q e)) →
      insert c (insert q e) ∈ tets (X.erase p) ∧ insert c (insert q e) ∉ hole X p := by
    intro c hc h
    have : p ∉ insert c (insert q e) := by
      rw [mem_insert, not_or]; exact ⟨fun e' => hA (e' ▸ mem_tets.mpr h), hpτ⟩
    exact ⟨(tets_erase hX hp (by omega)).mpr (Or.inl ⟨mem_tets.mpr h, this⟩),
      fun h' => beyond_not_facet (by omega) hX (mem_hole.mp h') h⟩
  obtain ⟨g1, g2⟩ := g a ha ((hf _).mpr (Or.inl rfl)).1
  obtain ⟨g3, g4⟩ := g b hb ((hf _).mpr (Or.inr rfl)).1
  have ne : insert a (insert q e) ≠ insert b (insert q e) := fun h => by
    have : a ∈ insert b (insert q e) := h ▸ mem_insert_self _ _
    exact (mem_insert.mp this).elim hab (mem_sdiff.mp ha).2
  have m1 := (hf' _).mp ⟨mem_tets.mp g1, subset_insert _ _⟩
  have m2 := (hf' _).mp ⟨mem_tets.mp g3, subset_insert _ _⟩
  have m3 := (hf' _).mp ⟨mem_tets.mp ((tets_erase hX hp (by omega)).mpr (Or.inr hT)), heT⟩
  have t1 : T ≠ insert a (insert q e) := fun h => g2 (h ▸ hT)
  have t2 : T ≠ insert b (insert q e) := fun h => g4 (h ▸ hT)
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
  · exact ne (m1.trans m2.symm)
  · exact ne (m1.trans m2.symm)
  · exact t1 (m3.trans m1.symm)
  · exact t2 (m3.trans m2.symm)
  · exact t2 (m3.trans m2.symm)
  · exact t1 (m3.trans m1.symm)
  · exact ne (m1.trans m2.symm)
  · exact ne (m1.trans m2.symm)

/-- **The two fans share no inner side.** -/
lemma no_shared_side (hall : AllEdges X) {e : Finset V5} (h2 : e.card = 2) (hpe : p ∉ e) (hqe : q ∉ e) (heX : e ⊆ X)
    (hA : insert p (insert q e) ∉ tets X) (hT : ∃ T ∈ hole X p, insert q e ⊆ T) (hT' : ∃ T ∈ hole X q, insert p e ⊆ T) :
    False := by
  classical
  obtain ⟨f1, f2⟩ := not_face hX h8 hp hq hpq h2 hpe hqe heX hA hT
  obtain ⟨g1, g2⟩ := not_face hX h8 hq hp hpq.symm h2 hqe hpe heX (by rwa [insert_comm]) hT'
  have c3 : (insert q e).card = 3 := by rw [card_insert_of_notMem hqe, h2]
  have c3' : (insert p e).card = 3 := by rw [card_insert_of_notMem hpe, h2]
  have c4 : (insert p (insert q e)).card = 4 := by
    rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨hpq, hpe⟩), c3]
  obtain ⟨_, _, f, f0, fp⟩ := f1
  obtain ⟨_, _, g, g0, gp⟩ := g1
  obtain ⟨T, hT, h4, _⟩ : EdgeOf X e := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    exact hall a (heX (by simp)) b (heX (by simp)) hab
  obtain ⟨l, l0, lp⟩ := hX.sub_facet hT h4
  -- a function that is zero on `e`, `p` and not negative at `q` cannot exist, and the same with `p, q` exchanged
  have nq : ∀ k : V5 →ₗ[ℝ] ℝ, (∀ x ∈ e, k x = 0) → (∀ x ∈ X, x ∉ e → x ≠ p → x ≠ q → 0 < k x) → k q = 0 → 0 ≤ k p → False := by
    intro k k0 k1 kq kp
    rcases kp.eq_or_lt with h | h
    · refine hA (mem_tets.mpr ⟨insert_subset hp (insert_subset hq heX), c4, k, fun x hx => ?_, fun x hx hx' => ?_⟩)
      · rcases mem_insert.mp hx with rfl | hx
        · exact h.symm
        rcases mem_insert.mp hx with rfl | hx
        exacts [kq, k0 x hx]
      · rw [mem_insert, mem_insert, not_or, not_or] at hx'
        exact k1 x hx hx'.2.2 hx'.1 hx'.2.1
    · refine f2 ⟨insert_subset hq heX, c3, k, fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        exacts [kq, k0 x hx]
      · rw [mem_insert, not_or] at hx'
        by_cases e1 : x = p
        · rw [e1]; exact h
        · exact k1 x hx hx'.2 e1 hx'.1
  have np : ∀ k : V5 →ₗ[ℝ] ℝ, (∀ x ∈ e, k x = 0) → (∀ x ∈ X, x ∉ e → x ≠ p → x ≠ q → 0 < k x) → k p = 0 → 0 ≤ k q → False := by
    intro k k0 k1 kp kq
    rcases kq.eq_or_lt with h | h
    · exact nq k k0 k1 h.symm kp.ge
    · refine g2 ⟨insert_subset hp heX, c3', k, fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        exacts [kp, k0 x hx]
      · rw [mem_insert, not_or] at hx'
        by_cases e1 : x = q
        · rw [e1]; exact h
        · exact k1 x hx hx'.2 hx'.1 e1
  have f1' : ∀ x ∈ X, x ∉ e → x ≠ p → x ≠ q → 0 < f x := fun x hx a b c =>
    fp x (mem_erase.mpr ⟨b, hx⟩) (by rw [mem_insert, not_or]; exact ⟨c, a⟩)
  have g1' : ∀ x ∈ X, x ∉ e → x ≠ p → x ≠ q → 0 < g x := fun x hx a b c =>
    gp x (mem_erase.mpr ⟨c, hx⟩) (by rw [mem_insert, not_or]; exact ⟨b, a⟩)
  have fe : ∀ x ∈ e, f x = 0 := fun x hx => f0 x (mem_insert_of_mem hx)
  have ge : ∀ x ∈ e, g x = 0 := fun x hx => g0 x (mem_insert_of_mem hx)
  have fq : f q = 0 := f0 q (mem_insert_self _ _)
  have gpp : g p = 0 := g0 p (mem_insert_self _ _)
  have fpn : f p < 0 := by by_contra h; exact nq f fe f1' fq (not_lt.mp h)
  have gqn : g q < 0 := by by_contra h; exact np g ge g1' gpp (not_lt.mp h)
  have lpp := lp p hp hpe
  have lqq := lp q hq hqe
  have l1 : ∀ x ∈ X, x ∉ e → 0 < l x := fun x hx h => lp x hx h
  rcases le_total (- g q * l p) (- f p * l q) with h | h
  · refine np (f + g + (- f p / l p) • l) (fun x hx => by simp [fe x hx, ge x hx, l0 x hx]) (fun x hx a b c => ?_) ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have := f1' x hx a b c
      have := g1' x hx a b c
      have := mul_pos (div_pos (neg_pos.mpr fpn) lpp) (l1 x hx a)
      linarith
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, gpp]; field_simp; ring
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, fq]
      have : 0 ≤ (g q * l p + - f p * l q) / l p := div_nonneg (by linarith) lpp.le
      have e : (g q * l p + - f p * l q) / l p = 0 + g q + - f p / l p * l q := by field_simp; ring
      linarith
  · refine nq (f + g + (- g q / l q) • l) (fun x hx => by simp [fe x hx, ge x hx, l0 x hx]) (fun x hx a b c => ?_) ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have := f1' x hx a b c
      have := g1' x hx a b c
      have := mul_pos (div_pos (neg_pos.mpr gqn) lqq) (l1 x hx a)
      linarith
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, fq]; field_simp; ring
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, gpp]
      have : 0 ≤ (f p * l q + - g q * l p) / l q := div_nonneg (by linarith) lqq.le
      have e : (f p * l q + - g q * l p) / l q = f p + 0 + - g q / l q * l p := by field_simp; ring
      linarith

/-- three surface tetrahedra around `pq` on the sides of one triangle: these are all, the degree is 3 -/
lemma deg_three {τ : Finset V5} (h3 : τ.card = 3) (hpτ : p ∉ τ) (hqτ : q ∉ τ)
    (hs : ∀ a ∈ τ, insert p (insert q (τ.erase a)) ∈ tets X) : edgeDeg X p q = 3 := by
  classical
  let A : Finset (Finset V5) := τ.image fun a => insert p (insert q (τ.erase a))
  have ne : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → insert p (insert q (τ.erase a)) ≠ insert p (insert q (τ.erase b)) := by
    intro a ha b hb hab e
    have : b ∈ insert p (insert q (τ.erase b)) := by
      rw [← e]; exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩))
    simp only [mem_insert, mem_erase, ne_eq, not_true, false_and, or_false] at this
    rcases this with h | h
    · exact hpτ (h ▸ hb)
    · exact hqτ (h ▸ hb)
  have all : ∀ t, IsFacet X t → {p, q} ⊆ t → t ∈ A := by
    intro t ht hpqt
    refine star_conn hX (by omega) (s := {p, q}) (A := A) ?_ ?_ ?_ ht hpqt
    · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < τ.card by omega)
      exact ⟨_, mem_image_of_mem _ ha⟩
    · intro t ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      exact ⟨mem_tets.mp (hs a ha), by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩
    · intro t ht x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
      have hxa : x ∈ τ.erase a := by
        simp only [mem_insert, mem_singleton, not_or] at x1 x2
        rcases x1 with h | h | h
        exacts [absurd h x2.1, absurd h x2.2, h]
      obtain ⟨hxa', hxτ⟩ := mem_erase.mp hxa
      have ft := mem_tets.mp (hs a ha)
      obtain ⟨b1, b2, b3, b4⟩ := across_spec hX (by omega) ft x1
      have hsub : (insert p (insert q (τ.erase a))).erase x ⊆ insert p (insert q (τ.erase x)) := by
        intro z hz
        simp only [mem_erase, mem_insert] at hz ⊢; tauto
      obtain ⟨u, v, _, _, _, hf⟩ := facets_at_face hX (by omega)
        (ft.face hX (erase_subset x _) (by rw [card_erase_of_mem x1, ft.2.1]))
      have m1 := (hf _).mp ⟨ft, erase_subset _ _⟩
      have m2 := (hf _).mp ⟨b1, b2⟩
      have m3 := (hf _).mp ⟨mem_tets.mp (hs x hxτ), hsub⟩
      have n := ne x hxτ a ha hxa'
      refine mem_image.mpr ⟨x, hxτ, ?_⟩
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
      · exact absurd (m2.trans m1.symm) b3
      · exact absurd (m2.trans m1.symm) b3
      · exact absurd (m3.trans m1.symm) n
      · exact m3.trans m2.symm
      · exact m3.trans m2.symm
      · exact absurd (m3.trans m1.symm) n
      · exact absurd (m2.trans m1.symm) b3
      · exact absurd (m2.trans m1.symm) b3
  have : (X.powersetCard 4).filter (fun T => IsFacet X T ∧ p ∈ T ∧ q ∈ T) = A := by
    ext t; rw [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      exact all t h1 (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have := mem_tets.mp (hs a ha)
      exact ⟨⟨this.1, this.2.1⟩, this, by simp, by simp⟩
  unfold edgeDeg
  rw [filter_congr_decidable] at *
  rw [this, card_image_of_injOn, h3]
  intro a ha b hb e
  by_contra h; exact ne a ha b hb h e

/-- **The two fans share no triangle** if the degree is not 3. -/
lemma no_shared_tri (hall : AllEdges X) (hk : edgeDeg X p q ≠ 3) {τ : Finset V5} (h3 : τ.card = 3) (hpτ : p ∉ τ) (hqτ : q ∉ τ)
    (h1 : insert q τ ∈ hole X p) (h2 : insert p τ ∈ hole X q) : False := by
  apply hk
  have hτ : τ ⊆ X := (subset_insert _ _).trans (hole_sub h1)
  refine deg_three hX h8 hp hq hpq h3 hpτ hqτ fun a ha => ?_
  by_contra hA
  exact no_shared_side hX h8 hp hq hpq hall (e := τ.erase a) (by rw [card_erase_of_mem ha, h3])
    (fun h => hpτ (mem_erase.mp h).2) (fun h => hqτ (mem_erase.mp h).2) ((erase_subset _ _).trans hτ) hA
    ⟨_, h1, insert_subset_insert _ (erase_subset _ _)⟩ ⟨_, h2, insert_subset_insert _ (erase_subset _ _)⟩

/-- **Every fan triangle lies on a tetrahedron of the ball.** -/
lemma fan_cover (hall : AllEdges X) (hk : edgeDeg X p q ≠ 3) {τ : Finset V5} (h3 : τ.card = 3) (hqτ : q ∉ τ)
    (h1 : insert q τ ∈ hole X p) : ∃ a ∉ τ, insert a τ ∈ ball X p q := by
  classical
  have hτ : τ ⊆ X := (subset_insert _ _).trans (hole_sub h1)
  obtain ⟨D, P⟩ := exists_plane hX hτ h3
  obtain ⟨_, hpτ, _, v⟩ := (hole_pl hX hτ h3 P hq hqτ).mp h1
  have hX' := hX.mono (erase_subset p X)
  have h6' : 6 ≤ (X.erase p).card := by rw [card_erase_of_mem hp]; omega
  have hq' := mem_erase.mpr ⟨hpq.symm, hq⟩
  have cs := caps_spec hX' hq' h6' (τ := τ)
    (fun x hx => mem_erase.mpr ⟨fun e => hqτ (e ▸ hx), mem_erase.mpr ⟨fun e => hpτ (e ▸ hx), hτ hx⟩⟩) h3
  rw [ite_eq_left ((tets_erase hX hp (by omega)).mpr (Or.inr h1))] at cs
  obtain ⟨a, a1, a2, a3⟩ := cs
  have ha : a ∈ caps (X.erase p) q τ := by rw [a3]; exact mem_singleton_self a
  have ha := (mem_filter.mp ha).2
  rw [mem_insert, not_or] at a2
  obtain ⟨a4, a5⟩ := mem_erase.mp a1
  refine ⟨a, a2.2, ?_⟩
  rcases (hole_erase hX hp hpq).mp ha with ⟨h, _⟩ | h
  swap
  · exact h
  exfalso
  obtain ⟨_, _, _, w⟩ := (hole_pl hX hτ h3 P a5 a2.2).mp h
  -- then the triangle is shared
  refine no_shared_tri hX h8 hp hq hpq hall hk h3 hpτ hqτ h1 ?_
  rw [hole_pl hX hτ h3 P hp hpτ]
  refine ⟨hq, hqτ, hpq.symm, fun x hx x1 x2 x3 => ?_⟩
  have i1 := v a a5 a2.2 a2.1 a4
  have i2 := w p hp hpτ a4.symm hpq
  have e1 := P.anti q p
  have e2 := P.anti a q
  have e3 := P.anti a p
  by_cases xa : x = a
  · rw [xa, e3, e1]
    have := sgn3 i2 (show 0 < D a q * D q p by rw [e2] at i1; linarith)
    linarith
  have i3 := v x hx x1 x3 x2
  have i4 := w x hx x1 xa x3
  have g := P.gp q a a5 a2.2 p hp hpτ a4 x
  -- signs relative to `D q p`
  have n := P.ne q hq hqτ p hp hpτ hpq.symm
  rw [e1]
  rcases lt_or_gt_of_ne n with s | s
  · have j1 : 0 < D q a := by nlinarith [(mposn s).mpr s]
    have j2 : D a q < 0 := by rw [P.anti]; linarith
    have j3 : 0 < D a p := by by_contra hh; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) (neg_nonneg.mpr j2.le)]
    have j4 : 0 < D q x := by by_contra hh; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) (neg_nonneg.mpr s.le)]
    have j5 : 0 < D a x := by by_contra hh; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) (neg_nonneg.mpr j2.le)]
    have : D p x < 0 := by
      by_contra hh
      nlinarith [mul_nonneg j1.le (not_lt.mp hh), mul_pos (neg_pos.mpr s) j5, mul_pos j4 j3]
    nlinarith
  · have j1 : D q a < 0 := by by_contra hh; nlinarith [mul_nonneg (not_lt.mp hh) s.le]
    have j2 : 0 < D a q := by rw [P.anti]; linarith
    have j3 : D a p < 0 := by by_contra hh; nlinarith [mul_nonneg (not_lt.mp hh) j2.le]
    have j4 : D q x < 0 := by by_contra hh; nlinarith [mul_nonneg (not_lt.mp hh) s.le]
    have j5 : D a x < 0 := by by_contra hh; nlinarith [mul_nonneg (not_lt.mp hh) j2.le]
    have : 0 < D p x := by
      by_contra hh
      nlinarith [mul_nonneg (neg_nonneg.mpr j1.le) (neg_nonneg.mpr (not_lt.mp hh)), mul_pos s (neg_pos.mpr j5),
        mul_pos (neg_pos.mpr j4) (neg_pos.mpr j3)]
    nlinarith

/-! ## Numbers -/

open Classical in
lemma edgeDeg_eq : edgeDeg X p q = ((tets X).filter fun T => p ∈ T ∧ q ∈ T).card := by
  unfold edgeDeg; congr 1; ext T
  rw [mem_filter, mem_filter, mem_powersetCard, mem_tets]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- `k - 2` triangles in a fan -/
lemma card_fan (hall : AllEdges X) : (fan X p q).card + 2 = edgeDeg X p q := by
  classical
  have a := card_star hall hX (by omega) hq
  have b := card_star (hall.erase hX (by omega) hp) (hX.mono (erase_subset _ _)) (erase_card5 (by omega) hp)
    (mem_erase.mpr ⟨hpq.symm, hq⟩)
  rw [card_erase_of_mem hp] at b
  have c : (tets (X.erase p)).filter (fun T => q ∈ T) = ((tets X).filter fun T => q ∈ T).filter (fun T => ¬ p ∈ T) ∪ fan X p q := by
    ext T; rw [mem_filter, tets_erase hX hp (by omega), mem_union, mem_filter, mem_filter, mem_fan]; tauto
  have d : Disjoint (((tets X).filter fun T => q ∈ T).filter fun T => ¬ p ∈ T) (fan X p q) := by
    rw [disjoint_left]; intro T h1 h2
    exact beyond_not_facet (by omega) hX (mem_hole.mp (mem_fan.mp h2).1) (mem_tets.mp (mem_filter.mp (mem_filter.mp h1).1).1)
  rw [c, card_union_of_disjoint d] at b
  have f := card_filter_add_card_filter_not (s := (tets X).filter fun T => q ∈ T) (fun T => p ∈ T)
  have g : ((tets X).filter fun T => q ∈ T).filter (fun T => p ∈ T) = (tets X).filter fun T => p ∈ T ∧ q ∈ T := by
    ext T; simp only [mem_filter]; tauto
  rw [g] at f
  rw [edgeDeg_eq hX h8 hp hq hpq]
  omega

lemma edgeDeg_comm : edgeDeg X p q = edgeDeg X q p := by
  unfold edgeDeg; congr 1; ext T; simp only [mem_filter]; tauto

/-- `k - 3` tetrahedra in the ball -/
lemma card_ball (hall : AllEdges X) : (ball X p q).card + 3 = edgeDeg X p q := by
  classical
  have a := card_hole hX hq (by omega) hall
  have b := card_hole (hX.mono (erase_subset p X)) (mem_erase.mpr ⟨hpq.symm, hq⟩) (by rw [card_erase_of_mem hp]; omega)
    (hall.erase hX (by omega) hp)
  rw [card_erase_of_mem hp] at b
  have c : hole (X.erase p) q = (hole X q).filter (fun T => ¬ p ∈ T) ∪ ball X p q := by
    ext T; rw [hole_erase hX hp hpq, mem_union, mem_filter]
  have d : Disjoint ((hole X q).filter fun T => ¬ p ∈ T) (ball X p q) := by
    rw [disjoint_left]; intro T h1 h2
    obtain ⟨_, _, _, h3, _, _, h4, _⟩ := (mem_ball_iff hX).mp h2
    have := ((mem_hole_iff hX).mp (mem_filter.mp h1).1).2.2.2.2 p hp h3 hpq
    linarith
  rw [c, card_union_of_disjoint d] at b
  have f := card_filter_add_card_filter_not (s := hole X q) (fun T => p ∈ T)
  have g : (hole X q).filter (fun T => p ∈ T) = fan X q p := by ext T; rw [mem_filter, mem_fan]
  rw [g] at f
  have h := card_fan hX h8 hq hp hpq.symm hall
  rw [edgeDeg_comm hX h8 hq hp hpq.symm] at h
  omega

end

end Shapes.P707
