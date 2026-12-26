import LeanShapes.Geom

/-!
# An edge with six tetrahedra: the statement about linear functions
Let `v u` be an edge with the six tetrahedra `v u p1 p2, ..., v u p6 p1`.  Suppose that `u p1 p3 p5` becomes a tetrahedron when
`v` is removed, and `v p2 p4 p6` when `u` is removed.  Then `p1 p4`, `p2 p5`, `p3 p6` are not all edges (`Hex.false`).
Everything is written with the supporting linear functions; nothing about surfaces is used.  This replaces Lemma 5 and the second
half of Lemma 2.6 of Addendum 55 (no set W, no boundaries).
-/
namespace Shapes

abbrev Fm := V5 →ₗ[ℝ] ℝ

/-- **Four corners in the order `a b c d` around `v u`**: the segments `a c` and `b d` cross modulo `v` and `u`. -/
lemma quad {v u a b c d : V5} (iv : ∃ y : Fm, y v = 1 ∧ y u = 0) (iu : ∃ y : Fm, y v = 0 ∧ y u = 1)
    (F1 : ∃ y : Fm, y v = 0 ∧ y u = 0 ∧ y b = 0 ∧ y c = 0 ∧ 0 < y a ∧ 0 < y d)
    (F2 : ∃ y : Fm, y v = 0 ∧ y u = 0 ∧ y c = 0 ∧ y d = 0 ∧ 0 < y a ∧ 0 < y b)
    (F3 : ∃ y : Fm, y v = 0 ∧ y u = 0 ∧ y a = 0 ∧ 0 < y b ∧ 0 < y c ∧ 0 < y d) :
    ∃ α β γ δ l m : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      ∀ y : Fm, α * y a + γ * y c = β * y b + δ * y d + l * y v + m * y u := by
  let w : Fin 6 → V5 := ![v, u, a, b, c, d]
  have hdep : ¬ LinearIndependent ℝ w := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have ev : ∀ y : Fm, g 0 * y v + g 1 * y u + g 2 * y a + g 3 * y b + g 4 * y c + g 5 * y d = 0 := by
    intro y
    have := congrArg y hg
    rw [map_sum, map_zero, Fin.sum_univ_six] at this
    simp only [map_smul, smul_eq_mul] at this
    exact this
  obtain ⟨y1, a1, a2, a3, a4, a5, a6⟩ := F1
  obtain ⟨y2, b1, b2, b3, b4, b5, b6⟩ := F2
  obtain ⟨y3, c1, c2, c3, c4, c5, c6⟩ := F3
  have e1 := ev y1
  have e2 := ev y2
  have e3 := ev y3
  rw [a1, a2, a3, a4] at e1
  rw [b1, b2, b3, b4] at e2
  rw [c1, c2, c3] at e3
  have key : ∀ g2 g3 g4 g5 : ℝ, g2 * y1 a + g5 * y1 d = 0 → g2 * y2 a + g3 * y2 b = 0 →
      g3 * y3 b + g4 * y3 c + g5 * y3 d = 0 → 0 < g2 → g3 < 0 ∧ 0 < g4 ∧ g5 < 0 := by
    intro g2 g3 g4 g5 h1 h2 h3 h
    have k5 : g5 < 0 := by by_contra! k; linarith [mul_pos h a5, mul_nonneg k a6.le]
    have k3 : g3 < 0 := by by_contra! k; linarith [mul_pos h b5, mul_nonneg k b6.le]
    refine ⟨k3, ?_, k5⟩
    by_contra! k; linarith [mul_neg_of_neg_of_pos k3 c4, mul_neg_of_neg_of_pos k5 c6,
      mul_nonneg (neg_nonneg.mpr k) c5.le]
  rcases lt_trichotomy (g 2) 0 with h | h | h
  · obtain ⟨k3, k4, k5⟩ := key (- g 2) (- g 3) (- g 4) (- g 5) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨- g 2, g 3, - g 4, g 5, g 0, g 1, by linarith, by linarith, k4, by linarith, fun y => by linarith [ev y]⟩
  · exfalso
    rw [h] at e1 e2
    have k5 : g 5 = 0 := by
      have : g 5 * y1 d = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right a6.ne'
    have k3 : g 3 = 0 := by
      have : g 3 * y2 b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right b6.ne'
    rw [k3, k5] at e3
    have k4 : g 4 = 0 := by
      have : g 4 * y3 c = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right c5.ne'
    obtain ⟨y, z1, z2⟩ := iv
    have k0 := ev y
    rw [h, k3, k4, k5, z1, z2] at k0
    obtain ⟨y, z1, z2⟩ := iu
    have k1 := ev y
    rw [h, k3, k4, k5, z1, z2] at k1
    apply hi0
    fin_cases i0
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
    · exact h
    · exact k3
    · exact k4
    · exact k5
  · obtain ⟨k3, k4, k5⟩ := key (g 2) (g 3) (g 4) (g 5) (by linarith) (by linarith) (by linarith) h
    exact ⟨g 2, - g 3, g 4, - g 5, - g 0, - g 1, h, by linarith, k4, by linarith, fun y => by linarith [ev y]⟩

/-- the function of the tetrahedron `v u p q`, positive at the other four corners -/
def Side (v u p q a b c d : V5) : Prop :=
  ∃ y : Fm, y v = 0 ∧ y u = 0 ∧ y p = 0 ∧ y q = 0 ∧ 0 < y a ∧ 0 < y b ∧ 0 < y c ∧ 0 < y d

/-- the function of a tetrahedron `u a b c` of the hole of `v` -/
def Mid (v u a b c x y z : V5) : Prop :=
  ∃ h : Fm, h u = 0 ∧ h a = 0 ∧ h b = 0 ∧ h c = 0 ∧ h v < 0 ∧ 0 < h x ∧ 0 < h y ∧ 0 < h z

/-- `f` is the function of the edge `p q` -/
def IsEd (f : Fm) (p q v u a b c d : V5) : Prop :=
  f p = 0 ∧ f q = 0 ∧ 0 < f v ∧ 0 < f u ∧ 0 < f a ∧ 0 < f b ∧ 0 < f c ∧ 0 < f d

/-- the six tetrahedra at the edge `v u` -/
structure Ring (v u p1 p2 p3 p4 p5 p6 : V5) : Prop where
  iv : ∃ y : Fm, y v = 1 ∧ y u = 0
  iu : ∃ y : Fm, y v = 0 ∧ y u = 1
  g12 : Side v u p1 p2 p3 p4 p5 p6
  g23 : Side v u p2 p3 p4 p5 p6 p1
  g34 : Side v u p3 p4 p5 p6 p1 p2
  g45 : Side v u p4 p5 p6 p1 p2 p3
  g56 : Side v u p5 p6 p1 p2 p3 p4
  g61 : Side v u p6 p1 p2 p3 p4 p5

variable {v u p1 p2 p3 p4 p5 p6 : V5}

lemma Side.rev {v u p q a b c d : V5} (h : Side v u p q a b c d) : Side v u q p d c b a := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; exact ⟨y, h1, h2, h4, h3, h8, h7, h6, h5⟩

/-- turn by one step -/
lemma Ring.rot (H : Ring v u p1 p2 p3 p4 p5 p6) : Ring v u p2 p3 p4 p5 p6 p1 :=
  ⟨H.iv, H.iu, H.g23, H.g34, H.g45, H.g56, H.g61, H.g12⟩

/-- reflection that keeps `p2` and `p5` -/
lemma Ring.refl (H : Ring v u p1 p2 p3 p4 p5 p6) : Ring v u p3 p2 p1 p6 p5 p4 :=
  ⟨H.iv, H.iu, H.g23.rev, H.g12.rev, H.g61.rev, H.g56.rev, H.g45.rev, H.g34.rev⟩

/-- **Same middle triangle in both holes**: then `p1 p3` is not an edge.  (Lemma 2.4 of Addendum 55, for this case.) -/
lemma Ring.same (H : Ring v u p1 p2 p3 p4 p5 p6) (m : Mid v u p1 p3 p5 p2 p4 p6) (m' : Mid u v p1 p3 p5 p2 p4 p6) {f : Fm}
    (hf : IsEd f p1 p3 v u p2 p4 p5 p6) : False := by
  obtain ⟨α, β, γ, δ, l, k, a1, a2, a3, a4, e⟩ := quad (a := p1) (b := p2) (c := p3) (d := p4) H.iv H.iu
    (let ⟨y, h1, h2, h3, h4, h5, _, _, h8⟩ := H.g23; ⟨y, h1, h2, h3, h4, h8, h5⟩)
    (let ⟨y, h1, h2, h3, h4, _, _, h7, h8⟩ := H.g34; ⟨y, h1, h2, h3, h4, h7, h8⟩)
    (let ⟨y, h1, h2, _, h4, h5, h6, h7, _⟩ := H.g61; ⟨y, h1, h2, h4, h5, h6, h7⟩)
  obtain ⟨h, u0, z1, z3, _, hv, h2, h4, _⟩ := m
  obtain ⟨h', v0, z1', z3', _, hu, h2', h4', _⟩ := m'
  obtain ⟨f1, f3, fv, fu, f2, f4, _, _⟩ := hf
  have e1 := e h
  have e2 := e h'
  have e3 := e f
  rw [u0, z1, z3] at e1
  rw [v0, z1', z3'] at e2
  rw [f1, f3] at e3
  have l0 : 0 < l := by by_contra! c; linarith [mul_pos a2 h2, mul_pos a4 h4, mul_nonneg_of_nonpos_of_nonpos c hv.le]
  have k0 : 0 < k := by by_contra! c; linarith [mul_pos a2 h2', mul_pos a4 h4', mul_nonneg_of_nonpos_of_nonpos c hu.le]
  linarith [mul_pos a2 f2, mul_pos a4 f4, mul_pos l0 fv, mul_pos k0 fu]

/-- **Different middle triangles**, with the functions of the three long pairs in one order of `f v : f u`. -/
lemma Ring.core (H : Ring v u p1 p2 p3 p4 p5 p6) (m : Mid v u p1 p3 p5 p2 p4 p6) (m' : Mid u v p2 p4 p6 p1 p3 p5)
    {f1 f2 f3 : Fm} (h1 : IsEd f1 p1 p4 v u p2 p3 p5 p6) (h2 : IsEd f2 p2 p5 v u p1 p3 p4 p6)
    (h3 : IsEd f3 p3 p6 v u p1 p2 p4 p5) (o1 : f1 v * f2 u ≤ f2 v * f1 u) (o2 : f2 v * f3 u ≤ f3 v * f2 u) : False := by
  -- three crossings
  obtain ⟨α1, β1, γ1, δ1, l1, k1, a1, b1, c1, d1, e1⟩ := quad (a := p1) (b := p3) (c := p4) (d := p5) H.iv H.iu
    (let ⟨y, h1, h2, h3, h4, h5, _, h7, _⟩ := H.g34; ⟨y, h1, h2, h3, h4, h7, h5⟩)
    (let ⟨y, h1, h2, h3, h4, _, h6, _, h8⟩ := H.g45; ⟨y, h1, h2, h3, h4, h6, h8⟩)
    (let ⟨y, h1, h2, h3, _, h5, h6, h7, _⟩ := H.g12; ⟨y, h1, h2, h3, h5, h6, h7⟩)
  obtain ⟨α2, β2, γ2, δ2, l2, k2, a2, b2, c2, d2, e2⟩ := quad (a := p6) (b := p2) (c := p3) (d := p4) H.iv H.iu
    (let ⟨y, h1, h2, h3, h4, h5, _, h7, _⟩ := H.g23; ⟨y, h1, h2, h3, h4, h7, h5⟩)
    (let ⟨y, h1, h2, h3, h4, _, h6, _, h8⟩ := H.g34; ⟨y, h1, h2, h3, h4, h6, h8⟩)
    (let ⟨y, h1, h2, h3, _, h5, h6, h7, _⟩ := H.g61; ⟨y, h1, h2, h3, h5, h6, h7⟩)
  obtain ⟨α3, β3, γ3, δ3, l3, k3, a3, b3, c3, d3, e3⟩ := quad (a := p5) (b := p6) (c := p1) (d := p2) H.iv H.iu
    (let ⟨y, h1, h2, h3, h4, h5, _, _, h8⟩ := H.g61; ⟨y, h1, h2, h3, h4, h8, h5⟩)
    (let ⟨y, h1, h2, h3, h4, _, _, h7, h8⟩ := H.g12; ⟨y, h1, h2, h3, h4, h7, h8⟩)
    (let ⟨y, h1, h2, _, h4, h5, h6, h7, _⟩ := H.g45; ⟨y, h1, h2, h4, h5, h6, h7⟩)
  obtain ⟨h, u0, z1, z3, z5, hv, _, h4, _⟩ := m
  obtain ⟨h', v0, z2', z4', z6', hu, _, h3', _⟩ := m'
  obtain ⟨f11, f14, f1v, f1u, f12, f13, f15, f16⟩ := h1
  obtain ⟨f22, f25, f2v, f2u, f21, f23, f24, f26⟩ := h2
  obtain ⟨f33, f36, f3v, f3u, f31, f32, f34, f35⟩ := h3
  -- first crossing: `p1 p4` against `p3 p5`
  have r1 := e1 h
  rw [u0, z1, z3, z5] at r1
  have l1n : l1 < 0 := by by_contra! c; linarith [mul_pos c1 h4, mul_nonneg c (neg_nonneg.mpr hv.le)]
  have r2 := e1 f1
  rw [f11, f14] at r2
  have s1 : l1 * f1 v + k1 * f1 u < 0 := by linarith [mul_pos b1 f13, mul_pos d1 f15]
  have t1 : l1 * f2 v + k1 * f2 u < 0 := by
    have q1 : f1 u * (l1 * f2 v + k1 * f2 u) ≤ f2 u * (l1 * f1 v + k1 * f1 u) := by
      have := mul_le_mul_of_nonpos_left o1 l1n.le
      linarith
    have q2 := mul_neg_of_pos_of_neg f2u s1
    by_contra! c
    linarith [mul_nonneg f1u.le c]
  have r3 := e1 f2
  rw [f25] at r3
  have w1 : γ1 * f2 p4 < β1 * f2 p3 := by linarith [mul_pos a1 f21]
  -- second crossing: `p6 p3` against `p2 p4`
  have r4 := e2 h'
  rw [v0, z2', z4', z6'] at r4
  have k2n : k2 < 0 := by by_contra! c; linarith [mul_pos c2 h3', mul_nonneg c (neg_nonneg.mpr hu.le)]
  have r5 := e2 f3
  rw [f33, f36] at r5
  have s2 : l2 * f3 v + k2 * f3 u < 0 := by linarith [mul_pos b2 f32, mul_pos d2 f34]
  have t2 : l2 * f2 v + k2 * f2 u < 0 := by
    have q1 : f3 v * (l2 * f2 v + k2 * f2 u) ≤ f2 v * (l2 * f3 v + k2 * f3 u) := by
      have := mul_le_mul_of_nonpos_left o2 k2n.le
      linarith
    have q2 := mul_neg_of_pos_of_neg f2v s2
    by_contra! c
    linarith [mul_nonneg f3v.le c]
  have r6 := e2 f2
  rw [f22] at r6
  have w2 : γ2 * f2 p3 < δ2 * f2 p4 := by linarith [mul_pos a2 f26]
  -- a function that vanishes at `v, u, p2, p5`
  obtain ⟨A, A1, A2, A3, A4, A5, _, A7, _⟩ := H.g12
  obtain ⟨B, B1, B2, B3, B4, _, B6, _, B8⟩ := H.g23
  let g : Fm := B p5 • A - A p5 • B
  have gv : g v = 0 := by simp [g, A1, B1]
  have gu : g u = 0 := by simp [g, A2, B2]
  have g2 : g p2 = 0 := by simp [g, A4, B3]
  have g5 : g p5 = 0 := by simp [g]; ring
  have g3 : 0 < g p3 := by simp [g, B4]; exact mul_pos B6 A5
  have g1 : g p1 < 0 := by simp [g, A3]; exact mul_pos A7 B8
  have q3 := e3 g
  rw [gv, gu, g2, g5] at q3
  have g6 : g p6 < 0 := by by_contra! c; linarith [mul_neg_of_pos_of_neg c3 g1, mul_nonneg b3.le c]
  have q1 := e1 g
  rw [gv, gu, g5] at q1
  have x1 : β1 * g p3 < γ1 * g p4 := by linarith [mul_neg_of_pos_of_neg a1 g1]
  have g4 : 0 < g p4 := by by_contra! c; linarith [mul_pos b1 g3, mul_nonpos_of_nonneg_of_nonpos c1.le c]
  have q2 := e2 g
  rw [gv, gu, g2] at q2
  have x2 : δ2 * g p4 < γ2 * g p3 := by linarith [mul_neg_of_pos_of_neg a2 g6]
  -- the two products contradict each other
  have y1 : (γ1 * γ2) * (f2 p4 * f2 p3) < (β1 * δ2) * (f2 p4 * f2 p3) := by
    have := mul_lt_mul'' w1 w2 (mul_pos c1 f24).le (mul_pos c2 f23).le
    linarith
  have y2 : (β1 * δ2) * (g p4 * g p3) < (γ1 * γ2) * (g p4 * g p3) := by
    have := mul_lt_mul'' x1 x2 (mul_pos b1 g3).le (mul_pos d2 g4).le
    linarith
  have := lt_of_mul_lt_mul_right y1 (mul_pos f24 f23).le
  have := lt_of_mul_lt_mul_right y2 (mul_pos g4 g3).le
  linarith

/-- **Different middle triangles in the two holes**: the three long pairs are not all edges. -/
theorem Ring.different (H : Ring v u p1 p2 p3 p4 p5 p6) (m : Mid v u p1 p3 p5 p2 p4 p6) (m' : Mid u v p2 p4 p6 p1 p3 p5)
    {f1 f2 f3 : Fm} (h1 : IsEd f1 p1 p4 v u p2 p3 p5 p6) (h2 : IsEd f2 p2 p5 v u p1 p3 p4 p6)
    (h3 : IsEd f3 p3 p6 v u p1 p2 p4 p5) : False := by
  -- the same data after a turn by two steps, and after the reflection
  have mrot : ∀ {v u a b c x y z : V5}, Mid v u a b c x y z → Mid v u b c a y z x := fun ⟨h, a, b, c, d, e, f, g, i⟩ =>
    ⟨h, a, c, d, b, e, g, i, f⟩
  have mswap : ∀ {v u a b c x y z : V5}, Mid v u a b c x y z → Mid v u b a c x z y := fun ⟨h, a, b, c, d, e, f, g, i⟩ =>
    ⟨h, a, c, b, d, e, f, i, g⟩
  have mswap' : ∀ {v u a b c x y z : V5}, Mid v u a b c x y z → Mid v u a c b y x z := fun ⟨h, a, b, c, d, e, f, g, i⟩ =>
    ⟨h, a, b, d, c, e, g, f, i⟩
  have ed1 : ∀ {f : Fm} {p q v u a b c d a' b' c' d' : V5}, IsEd f p q v u a b c d → (0 < f a → 0 < f b → 0 < f c → 0 < f d →
      0 < f a' ∧ 0 < f b' ∧ 0 < f c' ∧ 0 < f d') → IsEd f q p v u a' b' c' d' := fun ⟨a, b, c, d, e, f, g, h⟩ k =>
    ⟨b, a, c, d, k e f g h⟩
  have ed2 : ∀ {f : Fm} {p q v u a b c d a' b' c' d' : V5}, IsEd f p q v u a b c d → (0 < f a → 0 < f b → 0 < f c → 0 < f d →
      0 < f a' ∧ 0 < f b' ∧ 0 < f c' ∧ 0 < f d') → IsEd f p q v u a' b' c' d' := fun ⟨a, b, c, d, e, f, g, h⟩ k =>
    ⟨a, b, c, d, k e f g h⟩
  -- `core` in three turned positions and their reflections
  have step : ∀ {p1 p2 p3 p4 p5 p6 : V5}, Ring v u p1 p2 p3 p4 p5 p6 → Mid v u p1 p3 p5 p2 p4 p6 → Mid u v p2 p4 p6 p1 p3 p5 →
      ∀ {f1 f2 f3 : Fm}, IsEd f1 p1 p4 v u p2 p3 p5 p6 → IsEd f2 p2 p5 v u p1 p3 p4 p6 → IsEd f3 p3 p6 v u p1 p2 p4 p5 →
      ¬ (f1 v * f2 u ≤ f2 v * f1 u ∧ f2 v * f3 u ≤ f3 v * f2 u) ∧ ¬ (f3 v * f2 u ≤ f2 v * f3 u ∧ f2 v * f1 u ≤ f1 v * f2 u) := by
    intro p1 p2 p3 p4 p5 p6 H m m' f1 f2 f3 h1 h2 h3
    refine ⟨fun o => H.core m m' h1 h2 h3 o.1 o.2, fun o => ?_⟩
    exact H.refl.core (mswap m) (mswap' m') (ed2 h3 fun a b c d => ⟨b, a, d, c⟩)
      (ed2 h2 fun a b c d => ⟨b, a, d, c⟩) (ed2 h1 fun a b c d => ⟨b, a, d, c⟩) o.1 o.2
  have s1 := step H m m' h1 h2 h3
  have s2 := step H.rot.rot (mrot m) (mrot m') (ed2 h3 fun a b c d => ⟨c, d, a, b⟩) (ed1 h1 fun a b c d => ⟨b, c, d, a⟩)
    (ed1 h2 fun a b c d => ⟨b, c, d, a⟩)
  have s3 := step H.rot.rot.rot.rot (mrot (mrot m)) (mrot (mrot m')) (ed1 h2 fun a b c d => ⟨d, a, b, c⟩)
    (ed1 h3 fun a b c d => ⟨d, a, b, c⟩) (ed2 h1 fun a b c d => ⟨c, d, a, b⟩)
  rcases le_total (f1 v * f2 u) (f2 v * f1 u) with a | a <;> rcases le_total (f2 v * f3 u) (f3 v * f2 u) with b | b <;>
    rcases le_total (f3 v * f1 u) (f1 v * f3 u) with c | c <;> tauto

end Shapes
