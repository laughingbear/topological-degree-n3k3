import BelowSixth.Links

/-!
# P707, step 2, part 8: the plane picture around a triangle
Modulo the three corners of a triangle `τ` all other corners become vectors of a plane; `D y x` is their determinant.
Membership in the surface, in a hole and in the ball between two fans is written with signs.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

/-! ## Signs -/

lemma mem_tets_iff (hX : Config X) (h5 : 5 ≤ X.card) {T : Finset V5} : T ∈ tets X ↔ T ⊆ X ∧ T.card = 4 ∧
    ∀ x ∈ X, x ∉ T → ∀ y ∈ X, y ∉ T → 0 < dL T x * dL T y := by
  rw [mem_tets]
  constructor
  · exact fun h => ⟨h.1, h.2.1, fun x hx hxT y hy hyT => facet_side hX h hx hxT hy hyT⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v, hv⟩ : (X \ T).Nonempty := by rw [← card_pos, card_sdiff_of_subset h1]; omega
    obtain ⟨v1, v2⟩ := mem_sdiff.mp hv
    refine ⟨h1, h2, dL T v • dL T, fun x hx => by simp [dL_zero h2 hx], fun x hx hxT => ?_⟩
    simpa using h3 v v1 v2 x hx hxT

lemma mem_beyond_iff (hX : Config X) {T B : Finset V5} {v : V5} (hv : v ∈ B) : Beyond X T B ↔ T ⊆ X ∧ T.card = 4 ∧
    B ⊆ X \ T ∧ (∀ x ∈ B, 0 < dL T x * dL T v) ∧ ∀ x ∈ X, x ∉ T → x ∉ B → dL T x * dL T v < 0 := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, fun x hx hxT hxB => ?_⟩
    · rw [beyond_eq_side hX h hv] at hx; exact (mem_side.mp hx).2.2
    · rw [mul_comm]; exact beyond_side hX h hv hx hxT hxB
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, - dL T v • dL T, fun x hx => by simp [dL_zero h2 hx], fun x hx => ?_, fun x hx hxT hxB => ?_⟩
    · have := h4 x hx; simp only [LinearMap.smul_apply, smul_eq_mul]; linarith
    · have := h5 x hx hxT hxB; simp only [LinearMap.smul_apply, smul_eq_mul]; linarith

lemma mem_hole_iff (hX : Config X) {T : Finset V5} {v : V5} : T ∈ hole X v ↔ T ⊆ X ∧ T.card = 4 ∧ v ∈ X ∧ v ∉ T ∧
    ∀ x ∈ X, x ∉ T → x ≠ v → dL T x * dL T v < 0 := by
  rw [mem_hole, mem_beyond_iff hX (mem_singleton_self v), singleton_subset_iff, mem_sdiff]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, _, h5⟩
    exact ⟨h1, h2, h3, h4, fun x hx hxT hxv => h5 x hx hxT (by simpa using hxv)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ⟨h3, h4⟩, fun x hx => ?_, fun x hx hxT hxv => h5 x hx hxT (by simpa using hxv)⟩
    rw [mem_singleton.mp hx]; exact mul_self_pos.mpr (dL_ne hX h1 h2 h3 h4)

lemma mem_ball {T : Finset V5} : T ∈ ball X p q ↔ Beyond X T {p, q} := by
  classical
  unfold ball; rw [mem_filter, mem_powersetCard, and_iff_right_iff_imp]; exact fun h => ⟨h.1, h.2.1⟩

lemma ball_comm : ball X p q = ball X q p := by
  ext T; rw [mem_ball, mem_ball, pair_comm]

lemma mem_ball_iff (hX : Config X) {T : Finset V5} : T ∈ ball X p q ↔ T ⊆ X ∧ T.card = 4 ∧ p ∈ X ∧ p ∉ T ∧ q ∈ X ∧ q ∉ T ∧
    0 < dL T q * dL T p ∧ ∀ x ∈ X, x ∉ T → x ≠ p → x ≠ q → dL T x * dL T p < 0 := by
  rw [mem_ball, mem_beyond_iff hX (mem_insert_self p {q})]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have a := mem_sdiff.mp (h3 (mem_insert_self p {q}))
    have b := mem_sdiff.mp (h3 (mem_insert_of_mem (mem_singleton_self q)))
    exact ⟨h1, h2, a.1, a.2, b.1, b.2, h4 q (by simp), fun x hx hxT h6 h7 => h5 x hx hxT (by simp [h6, h7])⟩
  · rintro ⟨h1, h2, a1, a2, b1, b2, h4, h5⟩
    refine ⟨h1, h2, ?_, ?_, fun x hx hxT hxB => ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨a1, a2⟩
      · rw [mem_singleton.mp hx]; exact mem_sdiff.mpr ⟨b1, b2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mul_self_pos.mpr (dL_ne hX h1 h2 a1 a2)
      · rw [mem_singleton.mp hx]; exact h4
    · simp only [mem_insert, mem_singleton, not_or] at hxB
      exact h5 x hx hxT hxB.1 hxB.2

lemma mem_fan {T : Finset V5} : T ∈ fan X p q ↔ T ∈ hole X p ∧ q ∈ T := by
  classical
  unfold fan; rw [mem_hole, mem_filter, mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- hole tetrahedra after one more corner has been removed -/
lemma hole_erase (hX : Config X) (hp : p ∈ X) (hpq : p ≠ q) {T : Finset V5} :
    T ∈ hole (X.erase p) q ↔ (T ∈ hole X q ∧ p ∉ T) ∨ T ∈ ball X p q := by
  have hX' := hX.mono (erase_subset p X)
  rw [mem_hole_iff hX', mem_hole_iff hX, mem_ball_iff hX]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hT := h1.trans (erase_subset _ _)
    have hpT : p ∉ T := fun h => (mem_erase.mp (h1 h)).1 rfl
    have hq := (mem_erase.mp h3).2
    have ne := mul_ne_zero (dL_ne hX hT h2 hp hpT) (dL_ne hX hT h2 hq h4)
    rcases lt_or_gt_of_ne ne with h | h
    · refine Or.inl ⟨⟨hT, h2, hq, h4, fun x hx hxT hxq => ?_⟩, hpT⟩
      by_cases e : x = p
      · rw [e]; exact h
      · exact h5 x (mem_erase.mpr ⟨e, hx⟩) hxT hxq
    · refine Or.inr ⟨hT, h2, hp, hpT, hq, h4, by linarith, fun x hx hxT hxp hxq => ?_⟩
      have a := h5 x (mem_erase.mpr ⟨hxp, hx⟩) hxT hxq
      have b : 0 < dL T q ^ 2 := by have := dL_ne hX hT h2 hq h4; positivity
      by_contra hh
      nlinarith [mul_neg_of_neg_of_pos a h, mul_nonneg (not_lt.mp hh) b.le]
  · rintro (⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)
    · exact ⟨subset_erase.mpr ⟨h1, h6⟩, h2, mem_erase.mpr ⟨hpq.symm, h3⟩, h4, fun x hx => h5 x (mem_erase.mp hx).2⟩
    · refine ⟨subset_erase.mpr ⟨h1, h4⟩, h2, mem_erase.mpr ⟨hpq.symm, h5⟩, h6, fun x hx hxT hxq => ?_⟩
      obtain ⟨x1, x2⟩ := mem_erase.mp hx
      have a := h8 x x2 hxT x1 hxq
      have b : 0 < dL T p ^ 2 := by have := dL_ne hX h1 h2 h3 h4; positivity
      by_contra hh
      nlinarith [mul_neg_of_neg_of_pos a h7, mul_nonneg (not_lt.mp hh) b.le]

/-! ## The plane modulo a triangle -/

/-- plane determinants modulo the triangle `τ` -/
structure Pl (X τ : Finset V5) (D : V5 → V5 → ℝ) : Prop where
  anti : ∀ x y, D y x = - D x y
  ne : ∀ x ∈ X, x ∉ τ → ∀ y ∈ X, y ∉ τ → x ≠ y → D x y ≠ 0
  gp : ∀ a, ∀ b ∈ X, b ∉ τ → ∀ c ∈ X, c ∉ τ → b ≠ c → ∀ d, D a b * D c d - D a c * D b d + D a d * D b c = 0
  sg : ∀ y ∈ X, y ∉ τ → ∀ x ∈ X, x ∉ τ → x ≠ y → ∀ x', 0 < dL (insert y τ) x * dL (insert y τ) x' ↔ 0 < D y x * D y x'
  sgn : ∀ y ∈ X, y ∉ τ → ∀ x ∈ X, x ∉ τ → x ≠ y → ∀ x', dL (insert y τ) x * dL (insert y τ) x' < 0 ↔ D y x * D y x' < 0

lemma exists_plane (hX : Config X) {τ : Finset V5} (hτ : τ ⊆ X) (h3 : τ.card = 3) : ∃ D, Pl X τ D := by
  obtain ⟨a, b, c, h1, h2, h3', rfl⟩ := card_eq_three.mp h3
  -- `d5 a b c y x`, linear in `x`
  have z : ∀ y x, x ∈ insert y ({a, b, c} : Finset V5) → d5 a b c y x = 0 := by
    intro y x hx
    simp only [mem_insert, mem_singleton] at hx
    unfold d5
    rcases hx with rfl | rfl | rfl | rfl
    · exact D5.map_eq_zero_of_eq _ (i := 3) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 0) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 1) (j := 4) rfl (by decide)
    · exact D5.map_eq_zero_of_eq _ (i := 2) (j := 4) rfl (by decide)
  have lin : ∀ y, ∃ l : V5 →ₗ[ℝ] ℝ, ∀ x, l x = d5 a b c y x := fun y => ⟨D5lin a b c y, fun x => by
    unfold d5; exact D5lin_apply _ _ _ _ _⟩
  have ne : ∀ x ∈ X, x ∉ ({a, b, c} : Finset V5) → ∀ y ∈ X, y ∉ ({a, b, c} : Finset V5) → x ≠ y → d5 a b c x y ≠ 0 := by
    intro x hx hx' y hy hy' hxy
    simp only [mem_insert, mem_singleton, not_or] at hx' hy'
    obtain ⟨p1, p2, p3⟩ := hx'
    obtain ⟨q1, q2, q3⟩ := hy'
    unfold d5
    refine D5_ne_zero hX (v := ![a, b, c, x, y]) ?_ ?_
    · intro i j e
      fin_cases i <;> fin_cases j <;> simp at e <;>
        first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)
    · intro i
      fin_cases i
      exacts [hτ (by simp), hτ (by simp), hτ (by simp), hx, hy]
  have prop : ∀ y ∈ X, y ∉ ({a, b, c} : Finset V5) → ∀ x ∈ X, x ∉ ({a, b, c} : Finset V5) → x ≠ y → ∀ x',
      d5 a b c y x' * dL (insert y {a, b, c}) x = d5 a b c y x * dL (insert y {a, b, c}) x' := by
    intro y hy hy' x hx hx' hxy x'
    obtain ⟨l, hl⟩ := lin y
    have := dL_prop hX (insert_subset hy hτ) (by rw [card_insert_of_notMem hy', h3]) hx
      (by rw [mem_insert, not_or]; exact ⟨hxy, hx'⟩) (y := l) (fun t ht => by rw [hl]; exact z y t ht) x'
    rwa [hl, hl] at this
  have key : ∀ y ∈ X, y ∉ ({a, b, c} : Finset V5) → ∀ x ∈ X, x ∉ ({a, b, c} : Finset V5) → x ≠ y → ∀ x',
      ∃ s > 0, dL (insert y {a, b, c}) x * dL (insert y {a, b, c}) x' = s * (d5 a b c y x * d5 a b c y x') := by
    intro y hy hy' x hx hx' hxy x'
    have e := prop y hy hy' x hx hx' hxy x'
    have n1 := ne y hy hy' x hx hx' hxy.symm
    have n2 := dL_ne hX (insert_subset hy hτ) (by rw [card_insert_of_notMem hy', h3]) hx
      (by rw [mem_insert, not_or]; exact ⟨hxy, hx'⟩)
    refine ⟨dL (insert y {a, b, c}) x ^ 2 / d5 a b c y x ^ 2, by positivity, ?_⟩
    field_simp
    linear_combination -e
  refine ⟨fun y x => d5 a b c y x, fun x y => d5_sw4 _ _ _ _ _, ne, ?_, ?_, ?_⟩
  · intro x b' hb hb' c' hc hc' hbc d
    obtain ⟨l1, e1⟩ := lin c'
    obtain ⟨l2, e2⟩ := lin b'
    obtain ⟨l3, e3⟩ := lin x
    have := hX.form_ext (S := insert b' (insert c' {a, b, c})) (insert_subset hb (insert_subset hc hτ))
      (by rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨hbc, hb'⟩), card_insert_of_notMem hc', h3])
      (y := d5 a b c x b' • l1 - d5 a b c x c' • l2 + d5 a b c b' c' • l3) (by
        intro w hw
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3]
        rcases mem_insert.mp hw with rfl | hw
        · rw [d5_sw4 a b c w c', z w w (mem_insert_self _ _)]; ring
        rcases mem_insert.mp hw with rfl | hw
        · rw [z w w (mem_insert_self _ _)]; ring
        · rw [z _ w (mem_insert_of_mem hw), z _ w (mem_insert_of_mem hw), z _ w (mem_insert_of_mem hw)]; ring)
    have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l d) this
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3,
      LinearMap.zero_apply] at this
    linarith
  · intro y hy hy' x hx hx' hxy x'
    obtain ⟨s, hs, e⟩ := key y hy hy' x hx hx' hxy x'
    rw [e]; exact mpos hs
  · intro y hy hy' x hx hx' hxy x'
    obtain ⟨s, hs, e⟩ := key y hy hy' x hx hx' hxy x'
    rw [e]; exact mneg hs

lemma Pl.neg {τ : Finset V5} {D : V5 → V5 → ℝ} (P : Pl X τ D) : Pl X τ (fun x y => - D x y) :=
  ⟨fun x y => by rw [P.anti x y], fun x hx hx' y hy hy' h => neg_ne_zero.mpr (P.ne x hx hx' y hy hy' h),
    fun a b hb hb' c hc hc' h d => by have := P.gp a b hb hb' c hc hc' h d; linarith,
    fun y hy hy' x hx hx' h x' => by rw [neg_mul_neg]; exact P.sg y hy hy' x hx hx' h x',
    fun y hy hy' x hx hx' h x' => by rw [neg_mul_neg]; exact P.sgn y hy hy' x hx hx' h x'⟩

end Shapes.P707
