import BelowSixth.Lab

/-!
# P707, step 3: labels of real tetrahedra, part 1: sides
Every side of a tetrahedron of the ball has exactly one label.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {κ : Prop}

/-! ## Roles -/

/-- both roles at once: bad ring sides count for the first end iff `κ` -/
structure Ro (X : Finset V5) (C : V5 → V4) (κ : Prop) (p q : V5) (tp tq : V5 → V5 → Prop) : Prop where
  P : ∀ x y, tp x y ↔ InS X p q x y ∨ (BadR X C p q x y ∧ κ)
  Q : ∀ x y, tq x y ↔ InS X q p x y ∨ (BadR X C p q x y ∧ ¬ κ)

lemma swap2 (p q x y : V5) : ({q, p, x, y} : Finset V5) = {p, q, x, y} := insert_comm _ _ _
lemma swap3 (p q x y : V5) : ({p, q, y, x} : Finset V5) = {p, q, x, y} := by rw [pair_comm]

lemma badR_ends (x y : V5) : BadR X C q p x y ↔ BadR X C p q x y := by unfold BadR; rw [swap2]
lemma badR_symm (x y : V5) : BadR X C p q y x ↔ BadR X C p q x y := by unfold BadR; rw [swap3]
lemma inS_symm (x y : V5) : InS X p q y x ↔ InS X p q x y := by
  unfold InS; rw [swap3, pair_comm]

lemma Ro.exch (h : Ro X C κ p q tp tq) : Ro X C (¬ κ) q p tq tp :=
  ⟨fun x y => by rw [h.Q, badR_ends], fun x y => by rw [h.P, badR_ends, not_not]⟩

lemma Role.ro {p0 q0 : V5} (h : Role X C p0 q0 p q tp tq) : ∃ κ, Ro X C κ p q tp tq := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨True, fun x y => by simp [TP], fun x y => by simp [TQ]⟩
  · exact ⟨False, fun x y => by simp [TQ], fun x y => by simp [TP, badR_ends]⟩

lemma Role.exch {p0 q0 : V5} (h : Role X C p0 q0 p q tp tq) : Role X C p0 q0 q p tq tp := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h1, h4, h3⟩
  · exact Or.inl ⟨h2, h1, h4, h3⟩

lemma Role.ends {p0 q0 : V5} (h : Role X C p0 q0 p q tp tq) (hp : p0 ∈ X) (hq : q0 ∈ X) (hpq : p0 ≠ q0) : p ∈ X ∧ q ∈ X ∧ p ≠ q := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact ⟨hp, hq, hpq⟩
  · exact ⟨hq, hp, hpq.symm⟩

lemma Ro.symP (h : Ro X C κ p q tp tq) (x y : V5) : tp y x ↔ tp x y := by rw [h.P, h.P, inS_symm, badR_symm]
lemma Ro.symQ (h : Ro X C κ p q tp tq) (x y : V5) : tq y x ↔ tq x y := by rw [h.Q, h.Q, inS_symm, badR_symm]

/-! ## Signs of `p q x y` -/

lemma pos4A {x y z : V5} (h : ({p, q, x, y} : Finset V5).card = 4) :
    Pos C {p, q, x, y} z ↔ 0 < d5 p q x y z * D (C p) (C q) (C x) (C y) := by
  rw [pos_iff h, lam_eq h (inj4 h) img4]; exact Iff.rfl

lemma pos_same {r s t : ℝ} (h : 0 < ω * r) (k : 0 < ω * s) : 0 < r * t ↔ 0 < s * t := by
  have : 0 < r * s := by
    have w : 0 < ω ^ 2 := by have : ω ≠ 0 := fun e => by rw [e, zero_mul] at h; exact lt_irrefl _ h
                             positivity
    have := mul_pos h k
    by_contra n; nlinarith [mul_nonneg w.le (neg_nonneg.mpr (not_lt.mp n))]
  constructor <;> intro m <;> by_contra n
  · nlinarith [mul_pos m this, mul_nonneg (neg_nonneg.mpr (not_lt.mp n)) (sq_nonneg r)]
  · nlinarith [mul_pos m this, mul_nonneg (neg_nonneg.mpr (not_lt.mp n)) (sq_nonneg s)]

lemma pos_opp {r s t : ℝ} (h : 0 < ω * r) (k : 0 < ω * (- s)) (ht : t ≠ 0) : 0 < r * t ↔ ¬ 0 < s * t := by
  rw [pos_same h k]
  have : s * t ≠ 0 := mul_ne_zero (fun e => by rw [e] at k; simp at k) ht
  constructor
  · intro m n; linarith
  · intro m; have := lt_of_le_of_ne (not_lt.mp m) this; linarith

lemma facet_seen (hX : Config X) (gn : Gen4 X C) {x y z z' : V5} (hF : IsFacet X {p, q, x, y}) (hz : z ∈ X \ {p, q, x, y})
    (hz' : z' ∈ X \ {p, q, x, y}) : Pos C {p, q, x, y} z ↔ Pos C {p, q, x, y} z' := by
  have h4 := hF.2.1
  rw [mem_sdiff] at hz hz'
  rw [pos_iff h4, pos_iff h4]
  have s := facet_side hX hF hz.1 hz.2 hz'.1 hz'.2
  unfold lam
  exact pos_same (ω := dL {p, q, x, y} z) (mul_self_pos.mpr (dL_ne hX hF.1 h4 hz.1 hz.2)) s

/-! ## Facts of a frame -/

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C)

/-- all corners of a frame, different -/
structure Six (X : Finset V5) (p q a b c d : V5) : Prop where
  hp : p ∈ X
  hq : q ∈ X
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  pq : p ≠ q
  pa : p ≠ a
  pb : p ≠ b
  pc : p ≠ c
  pd : p ≠ d
  qa : q ≠ a
  qb : q ≠ b
  qc : q ≠ c
  qd : q ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

include hX in
lemma Fm.six (h : Fm ω X p q a b c d) (hpq : p ≠ q) : Six X p q a b c d := by
  obtain ⟨hp, hq, hpS, hqS, sX, _⟩ := ball_vals hX h.ball h.card
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne h.card
  simp only [mem_insert, mem_singleton, not_or] at hpS hqS
  exact ⟨hp, hq, sX (by simp), sX (by simp), sX (by simp), sX (by simp), hpq, hpS.1, hpS.2.1, hpS.2.2.1, hpS.2.2.2, hqS.1, hqS.2.1, hqS.2.2.1, hqS.2.2.2,
    n1, n2, n3, n4, n5, n6⟩

lemma c4_of {x y z w : V5} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) : ({x, y, z, w} : Finset V5).card = 4 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*]

lemma c3_of {x y z : V5} (h1 : x ≠ y) (h2 : x ≠ z) (h4 : y ≠ z) : ({x, y, z} : Finset V5).card = 3 := card_eq_three.mpr ⟨x, y, z, h1, h2, h4, rfl⟩

include hX in
/-- sides seen from the two other corners -/
lemma Fm.sames (h : Fm ω X p q a b c d) (hpq : p ≠ q) :
    (Pos C {p, q, a, b} c ↔ Pos C {p, q, a, b} d) ∧ (Pos C {p, q, b, c} d ↔ Pos C {p, q, b, c} a) := by
  have s := h.six hX hpq
  rw [pos4A (c4_of s.pq s.pa s.pb s.qa s.qb s.ab), pos4A (c4_of s.pq s.pa s.pb s.qa s.qb s.ab), pos4A (c4_of s.pq s.pb s.pc s.qb s.qc s.bc),
    pos4A (c4_of s.pq s.pb s.pc s.qb s.qc s.bc)]
  refine ⟨pos_same h.abc h.abd, pos_same h.bcd ?_⟩
  rw [d5_sw4, d5_sw3, neg_neg]; exact h.abc

include hX gn in
/-- the diagonal seen from its two sides -/
lemma Fm.opp (h : Fm ω X p q a b c d) (hpq : p ≠ q) : Pos C {p, q, a, c} d ↔ ¬ Pos C {p, q, a, c} b := by
  have s := h.six hX hpq
  rw [pos4A (c4_of s.pq s.pa s.pc s.qa s.qc s.ac), pos4A (c4_of s.pq s.pa s.pc s.qa s.qc s.ac)]
  refine pos_opp h.acd ?_ (gn _ s.hp _ s.hq _ s.ha _ s.hc s.pq s.pa s.pc s.qa s.qc s.ac)
  rw [← d5_sw4]; exact h.abc

include hX h8 hall in
/-- **every side of a tetrahedron of the ball is a ring side or an inner side of one of the fans** -/
lemma side_type {S : Finset V5} (hS : S ∈ ball X p q) (hpq : p ≠ q) {x y : V5} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsFacet X {p, q, x, y} ∨ InS X p q x y ∨ InS X q p x y := by
  classical
  obtain ⟨_, _, hp, hpS, hq, hqS, _⟩ := (mem_ball_iff hX).mp hS
  have hk : edgeDeg X p q ≠ 3 := by
    have := card_ball hX h8 hp hq hpq hall
    have := card_pos.mpr ⟨S, hS⟩; omega
  have tr := ball_tree hX h8 hall hp hq hpq hk
  -- a border triangle on the side
  obtain ⟨S', hS', a, ha, hF, hsub⟩ : ∃ S' ∈ ball X p q, ∃ a ∈ S', FanTri X p q (S'.erase a) ∧ ({x, y} : Finset V5) ⊆ S'.erase a := by
    by_contra hn
    push Not at hn
    let V := (ball X p q).filter fun S => ({x, y} : Finset V5) ⊆ S
    have hV : V.Nonempty := ⟨S, mem_filter.mpr ⟨hS, by intro z hz; rcases mem_insert.mp hz with rfl | hz; exacts [hx, mem_singleton.mp hz ▸ hy]⟩⟩
    have low : e2 V + 2 ≤ 2 * V.card := tr.sub (filter_subset _ _) hV
    let Pr : Finset (Σ _ : Finset V5, V5) := V.sigma fun S => S \ {x, y}
    have gl : ∀ z : (Σ _ : Finset V5, V5), z ∈ Pr → ∃ S'' ∈ V, S'' ≠ z.1 ∧ z.1.erase z.2 ⊆ S'' := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_sigma.mp hz
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      obtain ⟨h5, h6⟩ := mem_sdiff.mp h2
      have h7 : ({x, y} : Finset V5) ⊆ z.1.erase z.2 := subset_erase.mpr ⟨h4, h6⟩
      rcases fan_or_glued hX h8 hall hp hq hpq hk h3 h5 with ⟨h, _⟩ | ⟨_, S'', k1, k2, k3⟩
      · exact absurd h7 (hn _ h3 _ h5 h)
      · exact ⟨S'', mem_filter.mpr ⟨k1, h7.trans k3⟩, k2, k3⟩
    choose! g hg using gl
    have c1 : Pr.card = 2 * V.card := by
      rw [card_sigma, sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
      intro S1 h1
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      rw [card_sdiff_of_subset h4, tr.c4 _ h3, card_pair hxy]
    have c2 : Pr.card ≤ e2 V := by
      unfold e2
      refine card_le_card_of_injOn (fun z => (z.1, g z)) ?_ ?_
      · intro z hz
        obtain ⟨g1, g2, g3⟩ := hg z hz
        obtain ⟨h1, h2⟩ := mem_sigma.mp hz
        obtain ⟨h3, _⟩ := mem_filter.mp h1
        have h5 := (mem_sdiff.mp h2).1
        have c3 : (z.1.erase z.2).card = 3 := by rw [card_erase_of_mem h5, tr.c4 _ h3]
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨h1, g1⟩, (adj_of c3 (tr.c4 _ h3) (tr.c4 _ (mem_filter.mp g1).1) (erase_subset _ _) g3 g2.symm).1⟩)
      · rintro ⟨S1, a1⟩ h1 ⟨S2, a2⟩ h2 e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        obtain ⟨g1, g2, g3⟩ := hg _ h1
        obtain ⟨_, _, g3'⟩ := hg _ h2
        rw [← e] at g3'
        congr 1
        by_contra ne
        obtain ⟨m1, m2⟩ := mem_sigma.mp h1
        apply g2
        refine (eq_of_subset_of_card_le (fun w hw => ?_) (by rw [tr.c4 _ (mem_filter.mp g1).1, tr.c4 _ (mem_filter.mp m1).1])).symm
        by_cases hw1 : w = a1
        · exact g3' (mem_erase.mpr ⟨by rw [hw1]; exact ne, hw⟩)
        · exact g3 (mem_erase.mpr ⟨hw1, hw⟩)
    omega
  by_cases hA : IsFacet X {p, q, x, y}
  · exact Or.inl hA
  · rcases hF with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨hA, _, h, insert_subset_insert _ hsub⟩)
    · exact Or.inr (Or.inr ⟨by rwa [swap2], _, h, insert_subset_insert _ hsub⟩)

include hX h8 hall in
lemma inS_excl (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) {x y : V5} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (h1 : p ≠ x) (h2 : p ≠ y) (h3 : q ≠ x) (h4 : q ≠ y)
    (k : InS X p q x y) (k' : InS X q p x y) : False :=
  no_shared_side hX h8 hp hq hpq hall (e := {x, y}) (card_pair hxy) (by simp [h1, h2]) (by simp [h3, h4])
    (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exacts [hx, mem_singleton.mp hz ▸ hy]) (fun h => k.1 (mem_tets.mp h)) k.2 k'.2

/-! ## Labels of sides -/

lemma ELab.le {x y z : V5} {n : ℕ} (h : ELab X C p q tp tq x y z n) : n ≤ 4 := by
  rcases h with h | h | h | h | h <;> omega

lemma ELab.symm (hr : Ro X C κ p q tp tq) {x y z : V5} {n : ℕ} (h : ELab X C p q tp tq x y z n) : ELab X C p q tp tq y x z n := by
  unfold ELab at h ⊢; rw [hr.symP, hr.symQ, swap3 p q x y]; exact h

lemma ELab.seen {x y z z' : V5} {n : ℕ} (e : Pos C {p, q, x, y} z ↔ Pos C {p, q, x, y} z') (h : ELab X C p q tp tq x y z n) :
    ELab X C p q tp tq x y z' n := by unfold ELab at h ⊢; rwa [← e]

lemma ELab.exch {x y z : V5} {n : ℕ} (h : ELab X C p q tp tq x y z n) : ELab X C q p tq tp x y z (sw n) := by
  unfold ELab at h ⊢; rw [swap2 p q x y]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp only [sw] <;> simp [h]

include hX h8 hall gn in
/-- a side has only one label -/
lemma ELab.uniq (hr : Ro X C κ p q tp tq) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) {x y z : V5} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (h1 : p ≠ x) (h2 : p ≠ y)
    (h3 : q ≠ x) (h4 : q ≠ y) (hz : z ∈ X \ {p, q, x, y}) {n m : ℕ} (h : ELab X C p q tp tq x y z n) (k : ELab X C p q tp tq x y z m) : n = m := by
  have ex := inS_excl hX h8 hall hp hq hpq hx hy hxy h1 h2 h3 h4
  have nf : InS X q p x y → ¬ IsFacet X {p, q, x, y} := fun h => by have := h.1; rwa [swap2] at this
  have tt : ¬ (tp x y ∧ tq x y) := by
    rw [hr.P, hr.Q]
    rintro ⟨a | a, b | b⟩
    · exact ex a b
    · exact a.1 b.1.1
    · exact nf b a.1.1
    · exact b.2 a.2
  have f1 : IsFacet X {p, q, x, y} → Pos C {p, q, x, y} z → ¬ BadR X C p q x y := fun f g b => by
    obtain ⟨_, z', hz', n⟩ := b; exact n ((facet_seen hX gn f hz hz').mp g)
  have t1 : IsFacet X {p, q, x, y} → Pos C {p, q, x, y} z → ¬ tp x y := fun f g => by
    rw [hr.P]; rintro (a | a); exacts [a.1 f, f1 f g a.1]
  have t2 : IsFacet X {p, q, x, y} → Pos C {p, q, x, y} z → ¬ tq x y := fun f g => by
    rw [hr.Q]; rintro (a | a); exacts [nf a f, f1 f g a.1]
  rcases h with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
    rcases k with ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ <;>
    first
      | rfl
      | exact absurd b b'
      | exact absurd b' b
      | exact absurd a' (t1 a b)
      | exact absurd a' (t2 a b)
      | exact absurd a (t1 a' b')
      | exact absurd a (t2 a' b')
      | exact absurd (And.intro a a') tt
      | exact absurd (And.intro a' a) tt

include hX h8 hall in
/-- a side has a label -/
lemma elab_ex (hr : Ro X C κ p q tp tq) (hpq : p ≠ q) {S : Finset V5} (hS : S ∈ ball X p q) {x y z : V5} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hz : z ∈ X \ {p, q, x, y}) : ∃ n, ELab X C p q tp tq x y z n := by
  by_cases g : Pos C {p, q, x, y} z
  · rcases side_type hX h8 hall hS hpq hx hy hxy with h | h | h
    · exact ⟨0, Or.inl ⟨rfl, h, g⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, (hr.P x y).mpr (Or.inl h), g⟩)⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (hr.Q x y).mpr (Or.inl h), g⟩)))⟩
  · have two : tp x y ∨ tq x y := by
      rw [hr.P, hr.Q]
      rcases side_type hX h8 hall hS hpq hx hy hxy with h | h | h
      · by_cases k : κ
        · exact Or.inl (Or.inr ⟨⟨h, z, hz, g⟩, k⟩)
        · exact Or.inr (Or.inr ⟨⟨h, z, hz, g⟩, k⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    rcases two with h | h
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h, g⟩))⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h, g⟩)))⟩

end
end Shapes.P707
