import BelowSixth.Occ

/-!
# P707, section 5, second half: a tetrahedron of the ball with its two diagonals and its neighbours
`Fm ω p q a b c d`: the tetrahedron `abcd` of the ball with its corners in circular order (sense `ω`), diagonal `ac`
belonging to the fan at `q`, `bd` to the fan at `p`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q a b c d : V5} {ω : ℝ}

lemma set_acb (a b c d : V5) : ({a, c, b, d} : Finset V5) = {a, b, c, d} := by ext x; simp only [mem_insert, mem_singleton]; tauto
lemma set_cab (a b c d : V5) : ({c, a, b, d} : Finset V5) = {a, b, c, d} := by ext x; simp only [mem_insert, mem_singleton]; tauto

structure Fm (ω : ℝ) (X : Finset V5) (p q a b c d : V5) : Prop where
  ball : ({a, b, c, d} : Finset V5) ∈ ball X p q
  card : ({a, b, c, d} : Finset V5).card = 4
  abc : 0 < ω * d5 p q a b c
  abd : 0 < ω * d5 p q a b d
  acd : 0 < ω * d5 p q a c d
  bcd : 0 < ω * d5 p q b c d
  pp : 0 < ω * d5 p a b c d
  qq : 0 < ω * d5 q a b c d

lemma Fm.ac (h : Fm ω X p q a b c d) : Fm (-ω) X p q c b a d := by
  have e : ({c, b, a, d} : Finset V5) = {a, b, c, d} := by ext x; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by rwa [e], by rwa [e], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d5_sw3, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw3]; linarith
  · rw [d5_sw3]; linarith
  · rw [d5_sw3]; linarith
  · rw [d5_sw2, d5_sw3, d5_sw2]; linarith
  · rw [d5_sw2, d5_sw3, d5_sw2]; linarith

lemma Fm.bd (h : Fm ω X p q a b c d) : Fm (-ω) X p q a d c b := by
  have e : ({a, d, c, b} : Finset V5) = {a, b, c, d} := by ext x; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by rwa [e], by rwa [e], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d5_sw4]; linarith
  · rw [d5_sw4]; linarith
  · rw [d5_sw4]; linarith
  · rw [d5_sw3, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw3, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw3, d5_sw4, d5_sw3]; linarith

lemma Fm.rot (h : Fm ω X p q a b c d) : Fm (-ω) X q p b c d a := by
  have e : ({b, c, d, a} : Finset V5) = {a, b, c, d} := by ext x; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by rwa [e, ball_comm], by rwa [e], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d5_sw1]; linarith
  · rw [d5_sw1, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw1, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw1, d5_sw4, d5_sw3]; linarith
  · rw [d5_sw4, d5_sw3, d5_sw2]; linarith
  · rw [d5_sw4, d5_sw3, d5_sw2]; linarith

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hpq : p ≠ q)

lemma four_ne (h : ({a, b, c, d} : Finset V5).card = 4) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
  · have : ∀ x y z : V5, ({x, y, z} : Finset V5).card ≤ 3 := fun x y z => card_le_three
    revert h
    first
      | (rw [show ({a, a, c, d} : Finset V5) = {a, c, d} by simp]; have := this a c d; omega)
      | (rw [show ({a, b, a, d} : Finset V5) = {a, b, d} by ext x; simp; tauto]; have := this a b d; omega)
      | (rw [show ({a, b, c, a} : Finset V5) = {a, b, c} by ext x; simp; tauto]; have := this a b c; omega)
      | (rw [show ({a, b, b, d} : Finset V5) = {a, b, d} by ext x; simp]; have := this a b d; omega)
      | (rw [show ({a, b, c, b} : Finset V5) = {a, b, c} by ext x; simp; tauto]; have := this a b c; omega)
      | (rw [show ({a, b, c, c} : Finset V5) = {a, b, c} by ext x; simp]; have := this a b c; omega)

include hX in
/-- the values of a set of four corners, in the given order -/
lemma ball_vals (hS : ({a, b, c, d} : Finset V5) ∈ Shapes.P707.ball X p q) (h4 : ({a, b, c, d} : Finset V5).card = 4) :
    p ∈ X ∧ q ∈ X ∧ p ∉ ({a, b, c, d} : Finset V5) ∧ q ∉ ({a, b, c, d} : Finset V5) ∧ {a, b, c, d} ⊆ X ∧
    0 < d5 a b c d p * d5 a b c d q ∧ ∀ x ∈ X, x ∉ ({a, b, c, d} : Finset V5) → x ≠ p → x ≠ q → d5 a b c d x * d5 a b c d p < 0 := by
  obtain ⟨h1, h2, hp, hpS, hq, hqS, hs, ho⟩ := (mem_ball_iff hX).mp hS
  -- `dL` and `d5 a b c d` are proportional
  obtain ⟨l, hl⟩ := d5_lin a b c d
  have l0 : ∀ t ∈ ({a, b, c, d} : Finset V5), l t = 0 := by
    intro t ht
    rw [hl]; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact d5_zero (v := ![t, b, c, d, t]) (i := 0) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![a, t, c, d, t]) (i := 1) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![a, b, t, d, t]) (i := 2) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![a, b, c, t, t]) (i := 3) (j := 4) rfl (by decide)
  have np := dL_ne hX h1 h2 hp hpS
  have pr : ∀ z, l z * dL {a, b, c, d} p = l p * dL {a, b, c, d} z := dL_prop hX h1 h2 hp hpS l0
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h2
  have lp : l p ≠ 0 := by
    rw [hl]
    refine d5_ne hX (h1 (by simp)) (h1 (by simp)) (h1 (by simp)) (h1 (by simp)) hp ?_
    simp only [mem_insert, mem_singleton, not_or] at hpS
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    obtain ⟨m1, m2, m3, m4⟩ := hpS
    exact ⟨⟨n1, n2, n3, Ne.symm m1⟩, ⟨n4, n5, Ne.symm m2⟩, ⟨n6, Ne.symm m3⟩, Ne.symm m4, by simp⟩
  have key : ∀ z, l z * l p * dL {a, b, c, d} p ^ 2 = l p ^ 2 * (dL {a, b, c, d} z * dL {a, b, c, d} p) := fun z => by
    linear_combination (l p * dL {a, b, c, d} p) * pr z
  have p1 : 0 < dL {a, b, c, d} p ^ 2 := by positivity
  have p2 : 0 < l p ^ 2 := by positivity
  refine ⟨hp, hq, hpS, hqS, h1, ?_, fun x hx hxS hxp hxq => ?_⟩
  · rw [← hl, ← hl, mul_comm]
    have := key q
    have h3 : 0 < l p ^ 2 * (dL {a, b, c, d} q * dL {a, b, c, d} p) := mul_pos p2 hs
    rw [← this] at h3; by_contra k; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp k)) p1.le]
  · rw [← hl, ← hl]
    have h3 : l p ^ 2 * (dL {a, b, c, d} x * dL {a, b, c, d} p) < 0 := mul_neg_of_pos_of_neg p2 (ho x hx hxS hxp hxq)
    rw [← key x] at h3; by_contra k; nlinarith [mul_nonneg (not_lt.mp k) p1.le]

/-- a relation between the six corners, in the given order -/
lemma six_apply {μ : V5 → ℝ} (h4 : ({a, b, c, d} : Finset V5).card = 4) (hpS : p ∉ ({a, b, c, d} : Finset V5)) (hqS : q ∉ ({a, b, c, d} : Finset V5)) (hpq : p ≠ q)
    (r : ∑ x ∈ insert p (insert q ({a, b, c, d} : Finset V5)), μ x • x = 0) (l : V5 →ₗ[ℝ] ℝ) :
    μ p * l p + μ q * l q + μ a * l a + μ b * l b + μ c * l c + μ d * l d = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h4
  have := congrArg l r
  rw [sum_insert (by rw [mem_insert, not_or]; exact ⟨hpq, hpS⟩), sum_insert hqS,
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1, n2, n3⟩),
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨n4, n5⟩), sum_insert (by simpa using n6), sum_singleton] at this
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
  linarith

lemma d5_front (a b c d x : V5) : d5 a b c d x = d5 x a b c d := by
  rw [d5_sw4, d5_sw3, d5_sw2, d5_sw1]; ring

include hX h8 hall hpq in
/-- **every tetrahedron of the ball has a circular order** -/
theorem exists_frame {S : Finset V5} (hS : S ∈ ball X p q) : ∃ ω a b c d, ω * ω = 1 ∧ S = {a, b, c, d} ∧ Fm ω X p q a b c d := by
  classical
  obtain ⟨μ, r, m1, m2, _, c1, c2⟩ := two_diagonals hX h8 hall hpq hS
  obtain ⟨a, c, hac, e1⟩ := card_eq_two.mp c1
  obtain ⟨b, d, hbd, e2⟩ := card_eq_two.mp c2
  have ha := mem_filter.mp (show a ∈ S.filter fun x => 0 < μ x by rw [e1]; simp)
  have hc := mem_filter.mp (show c ∈ S.filter fun x => 0 < μ x by rw [e1]; simp)
  have hb := mem_filter.mp (show b ∈ S.filter fun x => μ x < 0 by rw [e2]; simp)
  have hd := mem_filter.mp (show d ∈ S.filter fun x => μ x < 0 by rw [e2]; simp)
  have ne : ∀ {x y : V5}, 0 < μ x → μ y < 0 → x ≠ y := fun h k e => by rw [e] at h; linarith
  have h4 := ((mem_ball_iff hX).mp hS).2.1
  have c4 : ({a, b, c, d} : Finset V5).card = 4 := by
    have a1 := ne ha.2 hb.2; have a2 := ne ha.2 hd.2; have a3 := ne hc.2 hb.2; have a4 := ne hc.2 hd.2
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or] <;> tauto
  have e : {a, b, c, d} = S := eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [ha.1, hb.1, hc.1, hd.1]) (by rw [c4, h4])
  rw [← e] at hS r
  obtain ⟨hp, hq, hpS, hqS, sX, v1, _⟩ := ball_vals hX hS c4
  have ap := six_apply c4 hpS hqS hpq r
  rw [d5_front a b c d p, d5_front a b c d q] at v1
  have z : ∀ (v : Fin 5 → V5) (i j : Fin 5), v i = v j → i ≠ j → d5 (v 0) (v 1) (v 2) (v 3) (v 4) = 0 := fun v i j => d5_zero
  obtain ⟨la, ea⟩ := d5_lin q b c d
  obtain ⟨lb, eb⟩ := d5_lin q a c d
  obtain ⟨lc, ec⟩ := d5_lin q a b d
  obtain ⟨ld, ed⟩ := d5_lin q a b c
  have ra := ap la; have rb := ap lb; have rc := ap lc; have rd := ap ld
  rw [ea, ea, ea, ea, ea, ea, show d5 q b c d q = 0 from z ![q, b, c, d, q] 0 4 rfl (by decide), show d5 q b c d b = 0 from z ![q, b, c, d, b] 1 4 rfl (by decide),
    show d5 q b c d c = 0 from z ![q, b, c, d, c] 2 4 rfl (by decide), show d5 q b c d d = 0 from z ![q, b, c, d, d] 3 4 rfl (by decide),
    d5_front q b c d p, show d5 q b c d a = - d5 q a b c d by rw [d5_sw4, d5_sw3, d5_sw2]; ring] at ra
  rw [eb, eb, eb, eb, eb, eb, show d5 q a c d q = 0 from z ![q, a, c, d, q] 0 4 rfl (by decide), show d5 q a c d a = 0 from z ![q, a, c, d, a] 1 4 rfl (by decide),
    show d5 q a c d c = 0 from z ![q, a, c, d, c] 2 4 rfl (by decide), show d5 q a c d d = 0 from z ![q, a, c, d, d] 3 4 rfl (by decide),
    d5_front q a c d p, show d5 q a c d b = d5 q a b c d by rw [d5_sw4, d5_sw3]; ring] at rb
  rw [ec, ec, ec, ec, ec, ec, show d5 q a b d q = 0 from z ![q, a, b, d, q] 0 4 rfl (by decide), show d5 q a b d a = 0 from z ![q, a, b, d, a] 1 4 rfl (by decide),
    show d5 q a b d b = 0 from z ![q, a, b, d, b] 2 4 rfl (by decide), show d5 q a b d d = 0 from z ![q, a, b, d, d] 3 4 rfl (by decide),
    d5_front q a b d p, show d5 q a b d c = - d5 q a b c d by rw [d5_sw4]] at rc
  rw [ed, ed, ed, ed, ed, ed, show d5 q a b c q = 0 from z ![q, a, b, c, q] 0 4 rfl (by decide), show d5 q a b c a = 0 from z ![q, a, b, c, a] 1 4 rfl (by decide),
    show d5 q a b c b = 0 from z ![q, a, b, c, b] 2 4 rfl (by decide), show d5 q a b c c = 0 from z ![q, a, b, c, c] 3 4 rfl (by decide),
    d5_front q a b c p] at rd
  have q0 : d5 q a b c d ≠ 0 := fun h => by rw [h, mul_zero] at v1; exact lt_irrefl _ v1
  -- the signs
  obtain ⟨ω, w1, w2⟩ : ∃ ω : ℝ, ω * ω = 1 ∧ 0 < ω * d5 q a b c d := by
    rcases lt_or_gt_of_ne q0 with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have pos : ∀ {x m : ℝ}, 0 < m → μ p * x = m * d5 q a b c d → 0 < ω * x := by
    intro x m hm h
    have : μ p * (ω * x) = m * (ω * d5 q a b c d) := by linear_combination ω * h
    have k := mul_pos hm w2
    rw [← this] at k; exact (mul_pos_iff_of_pos_left m1).mp k
  refine ⟨ω, a, b, c, d, w1, e.symm, hS, c4, pos (neg_pos.mpr hd.2) (by linarith), pos hc.2 (by linarith), pos (neg_pos.mpr hb.2) (by linarith),
    pos ha.2 (by linarith), ?_, w2⟩
  have : 0 < (ω * d5 p a b c d) * (ω * d5 q a b c d) := by
    have : (ω * d5 p a b c d) * (ω * d5 q a b c d) = (ω * ω) * (d5 p a b c d * d5 q a b c d) := by ring
    rw [this, w1, one_mul]; exact v1
  exact (mul_pos_iff_of_pos_right w2).mp this

/-! ## The relation of a frame, with positive coefficients -/

lemma of_count {m : Fin 6 → ℝ} (h : 3 ≤ (univ.filter fun i => 0 < m i).card) (i j k l : Fin 6) (hc : ({i, j, k, l} : Finset (Fin 6)).card = 4) :
    0 < m i ∨ 0 < m j ∨ 0 < m k ∨ 0 < m l := by
  by_contra hn
  simp only [not_or] at hn
  have d : Disjoint ({i, j, k, l} : Finset (Fin 6)) (univ.filter fun i => 0 < m i) := by
    rw [disjoint_left]; intro x hx hx'
    have hx' := (mem_filter.mp hx').2
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hn.1 hx', hn.2.1 hx', hn.2.2.1 hx', hn.2.2.2 hx']
  have := card_le_univ (({i, j, k, l} : Finset (Fin 6)) ∪ univ.filter fun i => 0 < m i)
  rw [card_union_of_disjoint d, Fintype.card_fin, hc] at this; omega

include hX h8 hall in
/-- three against three, for six listed corners -/
lemma six_count {s : Fin 6 → V5} (hs : Function.Injective s) (sX : ∀ i, s i ∈ X) {m : Fin 6 → ℝ} (r : ∑ i, m i • s i = 0) (h0 : ∃ i, m i ≠ 0) :
    3 ≤ (univ.filter fun i => 0 < m i).card := by
  classical
  let μ : V5 → ℝ := fun v => m (Function.invFun s v)
  have μs : ∀ i, μ (s i) = m i := fun i => by simp only [μ]; rw [Function.leftInverse_invFun hs i]
  have := three_pos hX (by omega) hall (S := univ.image s) (by intro v hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact sX i) (μ := μ) (by
    rw [sum_image fun i _ j _ h => hs h]; simp only [μs]; exact r) (by
      obtain ⟨i, hi⟩ := h0; exact ⟨s i, mem_image_of_mem _ (mem_univ _), by rw [μs]; exact hi⟩)
  refine this.trans (le_of_eq ?_)
  rw [filter_image, card_image_of_injective _ hs]
  simp only [μs]

include hX hpq in
/-- three corners on each side: `p, a, c` against `q, b, d` -/
lemma Fm.rel (h : Fm ω X p q a b c d) (l : V5 →ₗ[ℝ] ℝ) :
    (ω * d5 q a b c d) * l p + (ω * d5 p q b c d) * l a + (ω * d5 p q a b d) * l c =
      (ω * d5 p a b c d) * l q + (ω * d5 p q a c d) * l b + (ω * d5 p q a b c) * l d := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX h.ball h.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h.card
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  have := rel_six hX hp hq (sX (show a ∈ _ by simp)) (sX (show b ∈ _ by simp)) (sX (show c ∈ _ by simp)) (by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    exact ⟨⟨hpq, hpS.1, hpS.2.1, hpS.2.2.1⟩, ⟨hqS.1, hqS.2.1, hqS.2.2.1⟩, ⟨n1, n2⟩, n4, by simp⟩) d
  have := congrArg l this
  simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero] at this
  linear_combination ω * this

include hX hpq hall in
/-- **the diagonal `ac` belongs to the fan at `q`**: `p q a c` is no surface tetrahedron, and no hole tetrahedron at `p` contains `q a c` -/
lemma Fm.diag (h : Fm ω X p q a b c d) : ¬ IsFacet X {p, q, a, c} ∧ ∀ T ∈ hole X p, ¬ ({q, a, c} ⊆ T) := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX h.ball h.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h.card
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  constructor
  · intro hF
    obtain ⟨f, f0, fp⟩ := hX.sub_facet hF (subset_refl _)
    have r := h.rel hX hpq f
    rw [f0 p (by simp), f0 q (by simp), f0 a (by simp), f0 c (by simp)] at r
    have k1 := fp b (sX (by simp)) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hpS.2.1, Ne.symm hqS.2.1, Ne.symm n1, n4⟩)
    have k2 := mul_pos h.acd k1
    have k3 := fp d (sX (by simp)) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hpS.2.2.2, Ne.symm hqS.2.2.2, Ne.symm n3, Ne.symm n6⟩)
    have k4 := mul_pos h.abc k3
    linarith
  · intro T hT hs
    obtain ⟨_, _, _, y, y0, y1, y2⟩ := mem_hole.mp hT
    have r := h.rel hX hpq y
    rw [y0 q (hs (by simp)), y0 a (hs (by simp)), y0 c (hs (by simp))] at r
    have k0 := mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.qq) (y1 p (by simp))
    have nn : ∀ x ∈ X, x ≠ p → 0 ≤ y x := fun x hx hxp => by
      by_cases hxT : x ∈ T
      · rw [y0 x hxT]
      · exact (y2 x hx hxT (by simpa using hxp)).le
    have k1 := mul_nonneg h.acd.le (nn b (sX (by simp)) (Ne.symm hpS.2.1))
    have k2 := mul_nonneg h.abc.le (nn d (sX (by simp)) (Ne.symm hpS.2.2.2))
    linarith

set_option maxHeartbeats 4000000 in
include hX h8 hpq hall in
/-- **the neighbour across `abc`**: its diagonal inside `abc` is `ab` or `bc`, and belongs to the other fan -/
theorem Fm.glue (hw : ω * ω = 1) (h : Fm ω X p q a b c d) {d' : V5} (hd : d' ≠ d) (h' : ({a, b, c, d'} : Finset V5) ∈ Shapes.P707.ball X p q)
    (h4' : ({a, b, c, d'} : Finset V5).card = 4) : Fm ω X q p a c b d' ∨ Fm (-ω) X q p c a b d' := by
  obtain ⟨hp, hq, hpS, hqS, sX, _, v2⟩ := ball_vals hX h.ball h.card
  obtain ⟨_, _, hpS', hqS', sX', v1', v2'⟩ := ball_vals hX h' h4'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h.card
  obtain ⟨_, _, n3', _, n5', n6'⟩ := four_ne h4'
  have hpS0 := hpS; have hqS0 := hqS; have hpS1 := hpS'; have hqS1 := hqS'
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS hpS' hqS'
  have nd5 : [a, b, c, p, q].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    exact ⟨⟨n1, n2, Ne.symm hpS.1, Ne.symm hqS.1⟩, ⟨n4, Ne.symm hpS.2.1, Ne.symm hqS.2.1⟩, ⟨Ne.symm hpS.2.2.1, Ne.symm hqS.2.2.1⟩, hpq, by simp⟩
  have Xa := sX (show a ∈ _ by simp); have Xb := sX (show b ∈ _ by simp); have Xc := sX (show c ∈ _ by simp); have Xd := sX (show d ∈ _ by simp)
  have Xd' := sX' (show d' ∈ _ by simp)
  -- signs of `d'`
  have g := rel_G1 hX Xa Xb Xc hp hq nd5 d d'
  have e1 : d5 a b c p q = d5 p q a b c := by rw [d5_front a b c p q, d5_front q a b c p]
  have e2 : d5 a b c p d = - d5 p a b c d := by rw [d5_sw4, d5_front a b c d p]
  have e3 : d5 a b c q d = - d5 q a b c d := by rw [d5_sw4, d5_front a b c d q]
  have e4 : d5 a b c p d' = - d5 p a b c d' := by rw [d5_sw4, d5_front a b c d' p]
  have e5 : d5 a b c q d' = - d5 q a b c d' := by rw [d5_sw4, d5_front a b c d' q]
  rw [e1, e2, e3, e4, e5] at g
  have s1 := v2 d' Xd' (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n3', Ne.symm n5', Ne.symm n6', hd⟩) (Ne.symm hpS'.2.2.2) (Ne.symm hqS'.2.2.2)
  have s2 := v2' d Xd (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n3, Ne.symm n5, Ne.symm n6, hd.symm⟩) (Ne.symm hpS.2.2.2) (Ne.symm hqS.2.2.2)
  rw [d5_front a b c d p] at s1
  rw [d5_front a b c d' p, d5_sw4 a b c d d'] at s2
  rw [d5_front a b c d' p, d5_front a b c d' q] at v1'
  -- everything times ω
  have w0 : 0 < ω ^ 2 := by rw [pow_two, hw]; norm_num
  have t1 : (ω * d5 a b c d d') * (ω * d5 p a b c d) < 0 := by
    have : (ω * d5 a b c d d') * (ω * d5 p a b c d) = ω ^ 2 * (d5 a b c d d' * d5 p a b c d) := by ring
    rw [this]; exact mul_neg_of_pos_of_neg w0 s1
  have t2 : ω * d5 a b c d d' < 0 := by by_contra k; have := mul_nonneg (not_lt.mp k) h.pp.le; linarith
  have t3 : (- (ω * d5 a b c d d')) * (ω * d5 p a b c d') < 0 := by
    have : (- (ω * d5 a b c d d')) * (ω * d5 p a b c d') = ω ^ 2 * (- d5 a b c d d' * d5 p a b c d') := by ring
    rw [this]; exact mul_neg_of_pos_of_neg w0 s2
  have t4 : ω * d5 p a b c d' < 0 := by by_contra k; have := mul_nonneg (neg_nonneg.mpr t2.le) (not_lt.mp k); linarith
  have t5 : ω * d5 q a b c d' < 0 := by
    have : 0 < (ω * d5 p a b c d') * (ω * d5 q a b c d') := by
      have : (ω * d5 p a b c d') * (ω * d5 q a b c d') = ω ^ 2 * (d5 p a b c d' * d5 q a b c d') := by ring
      rw [this]; exact mul_pos w0 v1'
    by_contra k; have := mul_nonneg (neg_nonneg.mpr t4.le) (not_lt.mp k); linarith
  have g' : (ω * d5 p q a b c) * (ω * d5 a b c d d') - (ω * d5 p a b c d) * (ω * d5 q a b c d') + (ω * d5 p a b c d') * (ω * d5 q a b c d) = 0 := by
    linear_combination ω ^ 2 * g
  have t6 := mul_neg_of_pos_of_neg h.abc t2
  -- the relation with `d'`
  have r6 := rel_six hX hp hq Xa Xb Xc (by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    exact ⟨⟨hpq, hpS.1, hpS.2.1, hpS.2.2.1⟩, ⟨hqS.1, hqS.2.1, hqS.2.2.1⟩, ⟨n1, n2⟩, n4, by simp⟩) d'
  have R : ∀ l : V5 →ₗ[ℝ] ℝ, (ω * d5 q a b c d') * l p - (ω * d5 p a b c d') * l q + (ω * d5 p q b c d') * l a - (ω * d5 p q a c d') * l b +
      (ω * d5 p q a b d') * l c - (ω * d5 p q a b c) * l d' = 0 := fun l => by
    have := congrArg l r6
    simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero] at this
    linear_combination ω * this
  -- three against three
  have nd6 : [p, q, a, b, c, d'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false]
    exact ⟨⟨hpq, hpS'.1, hpS'.2.1, hpS'.2.2.1, hpS'.2.2.2⟩, ⟨hqS'.1, hqS'.2.1, hqS'.2.2.1, hqS'.2.2.2⟩, ⟨n1, n2, n3'⟩, ⟨n4, n5'⟩, n6', by simp⟩
  let s : Fin 6 → V5 := ![p, q, a, b, c, d']
  have hs : Function.Injective s := by
    have := List.nodup_iff_injective_get.mp nd6
    intro i j hij
    refine this (a₁ := i) (a₂ := j) ?_
    fin_cases i <;> fin_cases j <;> exact hij
  have sX6 : ∀ i, s i ∈ X := by intro i; fin_cases i <;> assumption
  have three : ∀ t : ℝ, t ≠ 0 → 3 ≤ (univ.filter fun i : Fin 6 => 0 < (![t * d5 q a b c d', - (t * d5 p a b c d'), t * d5 p q b c d',
      - (t * d5 p q a c d'), t * d5 p q a b d', - (t * d5 p q a b c)] : Fin 6 → ℝ) i).card := by
    intro t ht
    refine six_count hX h8 hall hs sX6 ?_ ⟨0, ?_⟩
    · have r7 := congrArg (fun v : V5 => t • v) r6
      simp only [smul_add, smul_sub, smul_zero, smul_smul] at r7
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, s]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, neg_smul, add_zero]
      rw [← r7]; abel
    · exact mul_ne_zero ht fun h => by rw [h, mul_zero] at t5; exact lt_irrefl _ t5
  have w1 : ω ≠ 0 := fun h => by rw [h] at w0; norm_num at w0
  have c1 := three ω w1
  have c2 := three (-ω) (neg_ne_zero.mpr w1)
  have nz : ∀ {x y z : V5}, [p, q, x, y, z].Nodup → x ∈ X → y ∈ X → z ∈ X → ω * d5 p q x y z ≠ 0 := fun h hx hy hz =>
    mul_ne_zero w1 (d5_ne hX hp hq hx hy hz h)
  have z1 := lt_or_gt_of_ne (nz (nd6.sublist (by simp)) Xb Xc Xd')
  have z2 := lt_or_gt_of_ne (nz (nd6.sublist (by simp)) Xa Xc Xd')
  have z3 := lt_or_gt_of_ne (nz (nd6.sublist (by simp)) Xa Xb Xd')
  have abc := h.abc
  have e := set_acb a b c d'
  have e' := set_cab a b c d'
  have k1 := of_count c1 0 5 2 3 (by decide)
  have k2 := of_count c1 0 5 2 4 (by decide)
  have k3 := of_count c1 0 5 3 4 (by decide)
  have k4 := of_count c2 1 2 3 4 (by decide)
  change 0 < ω * _ ∨ 0 < -(ω * _) ∨ 0 < ω * _ ∨ 0 < -(ω * _) at k1
  change 0 < ω * _ ∨ 0 < -(ω * _) ∨ 0 < ω * _ ∨ 0 < ω * _ at k2
  change 0 < ω * _ ∨ 0 < -(ω * _) ∨ 0 < -(ω * _) ∨ 0 < ω * _ at k3
  change 0 < -(-ω * _) ∨ 0 < -ω * _ ∨ 0 < -(-ω * _) ∨ 0 < -ω * _ at k4
  have key : (ω * d5 p q b c d' < 0 ∧ ω * d5 p q a c d' < 0 ∧ 0 < ω * d5 p q a b d') ∨
      (0 < ω * d5 p q b c d' ∧ 0 < ω * d5 p q a c d' ∧ 0 < ω * d5 p q a b d') ∨
      (0 < ω * d5 p q b c d' ∧ ω * d5 p q a c d' < 0 ∧ ω * d5 p q a b d' < 0) := by
    rcases z1 with z1 | z1 <;> rcases z2 with z2 | z2 <;> rcases z3 with z3 | z3
    · exfalso; rcases k2 with h | h | h | h <;> linarith
    · exact Or.inl ⟨z1, z2, z3⟩
    · exfalso; rcases k1 with h | h | h | h <;> linarith
    · exfalso; rcases k1 with h | h | h | h <;> linarith
    · exact Or.inr (Or.inr ⟨z1, z2, z3⟩)
    · exfalso; rcases k4 with h | h | h | h <;> linarith
    · exfalso; rcases k3 with h | h | h | h <;> linarith
    · exact Or.inr (Or.inl ⟨z1, z2, z3⟩)
  rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · -- `a, d'` with `p`: diagonal `bc`
    refine Or.inr ⟨by rw [e', ball_comm]; exact h', by rw [e']; exact h4', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d5_sw1, d5_sw3, d5_sw4]; linarith
    · rw [d5_sw1, d5_sw3]; linarith
    · rw [d5_sw1, d5_sw3]; linarith
    · rw [d5_sw1]; linarith
    · rw [d5_sw2, d5_sw3]; linarith
    · rw [d5_sw2, d5_sw3]; linarith
  · -- `b, d'` with `p` is impossible: `ac` would belong to both fans
    exfalso
    obtain ⟨T, hT, hTe, _⟩ := hall a Xa c Xc n2
    obtain ⟨f, f0, fp⟩ := hX.sub_facet hT (subset_refl _)
    have fa := f0 a (hTe (by simp))
    have fc := f0 c (hTe (by simp))
    have nn : ∀ x ∈ X, 0 ≤ f x := fun x hx => by
      by_cases hxT : x ∈ T
      · rw [f0 x hxT]
      · exact (fp x hx hxT).le
    have r1 := R f
    have r2 := h.rel hX hpq f
    rw [fa, fc] at r1 r2
    have m1 := mul_nonneg k2.le (nn b Xb)
    have m2 := mul_nonneg abc.le (nn d' Xd')
    have m3 := mul_nonneg h.acd.le (nn b Xb)
    have m4 := mul_nonneg abc.le (nn d Xd)
    have fp0 := nn p hp
    have fq0 := nn q hq
    -- `|x4| f q = |x5| f p + ...`, `Q f p = P f q + ...`
    have u1 : - (ω * d5 q a b c d') * f p ≤ - (ω * d5 p a b c d') * f q := by linarith
    have u2 : (ω * d5 p a b c d) * f q ≤ (ω * d5 q a b c d) * f p := by linarith
    have u3 := mul_le_mul_of_nonneg_left u1 h.qq.le
    have u4 := mul_le_mul_of_nonneg_left u2 (neg_nonneg.mpr t5.le)
    have u5 : (ω * d5 p a b c d) * (-(ω * d5 q a b c d')) - (-(ω * d5 p a b c d')) * (ω * d5 q a b c d) > 0 := by linarith
    have fq : f q = 0 := by
      by_contra k
      have k := lt_of_le_of_ne fq0 (Ne.symm k)
      have := mul_pos u5 k
      nlinarith
    have fp' : f p = 0 := by
      rw [fq, mul_zero] at u1
      by_contra k
      have k := lt_of_le_of_ne fp0 (Ne.symm k)
      have := mul_pos (neg_pos.mpr t5) k; linarith
    have fb : f b = 0 := by
      rw [fp', fq] at r2
      by_contra k
      have k := lt_of_le_of_ne (nn b Xb) (Ne.symm k)
      have := mul_pos h.acd k; linarith
    have inT : ∀ x ∈ X, f x = 0 → x ∈ T := fun x hx h0 => by
      by_contra k; have := fp x hx k; linarith
    have sub : ({a, b, c, p, q} : Finset V5) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [inT _ Xa fa, inT _ Xb fb, inT _ Xc fc, inT _ hp fp', inT _ hq fq]
    have := card_le_card sub
    have c5 : ({a, b, c, p, q} : Finset V5).card = 5 := by
      have := List.toFinset_card_of_nodup nd5
      simpa using this
    rw [c5, hT.2.1] at this; omega
  · -- `c, d'` with `p`: diagonal `ab`
    refine Or.inl ⟨by rw [e, ball_comm]; exact h', by rw [e]; exact h4', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d5_sw1, d5_sw4]; linarith
    · rw [d5_sw1]; linarith
    · rw [d5_sw1]; linarith
    · rw [d5_sw1, d5_sw3]; linarith
    · rw [d5_sw3]; linarith
    · rw [d5_sw3]; linarith

end
end Shapes.P707
#print axioms Shapes.P707.Fm.glue
#print axioms Shapes.P707.exists_frame
