import TwoPolygons.Finite
/-! # More finite sign lemmas: antisymmetry, symmetry, cones with random nodes, two-triple inequality -/
set_option linter.unusedSimpArgs false
namespace TwoPolygons

lemma D_2341 (a b c d : V4) : D b c d a = - D a b c d := by simp only [D_eq]; ring
lemma D_3412 (a b c d : V4) : D c d a b = D a b c d := by simp only [D_eq]; ring

section negs
lemma D_neg1 (a b c d : V4) : D (-a) b c d = - D a b c d := by simp only [D_eq, Pi.neg_apply]; ring
lemma D_neg2 (a b c d : V4) : D a (-b) c d = - D a b c d := by simp only [D_eq, Pi.neg_apply]; ring
lemma D_neg3 (a b c d : V4) : D a b (-c) d = - D a b c d := by simp only [D_eq, Pi.neg_apply]; ring
lemma D_neg4 (a b c d : V4) : D a b c (-d) = - D a b c d := by simp only [D_eq, Pi.neg_apply]; ring
lemma nb_neg1 {a b c d : V4} (h : D a b c d ≠ 0) : nb (-a) b c d = !nb a b c d := by
  unfold nb; rw [D_neg1]; exact neg_flip h
lemma nb_neg2 {a b c d : V4} (h : D a b c d ≠ 0) : nb a (-b) c d = !nb a b c d := by
  unfold nb; rw [D_neg2]; exact neg_flip h
lemma nb_neg3 {a b c d : V4} (h : D a b c d ≠ 0) : nb a b (-c) d = !nb a b c d := by
  unfold nb; rw [D_neg3]; exact neg_flip h
lemma nb_neg4 {a b c d : V4} (h : D a b c d ≠ 0) : nb a b c (-d) = !nb a b c d := by
  unfold nb; rw [D_neg4]; exact neg_flip h
end negs

/-- general position of a triple and an arc: the five determinants used by `g` -/
structure Gen5 (a b c p q : V4) : Prop where
  h1 : D a b c p ≠ 0
  h2 : D a b c q ≠ 0
  h3 : D b c p q ≠ 0
  h4 : D a c p q ≠ 0
  h5 : D a b p q ≠ 0

lemma g_swap {a b c p q : V4} (h : Gen5 a b c p q) : g a c b p q = - g a b c p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold g
  rw [nb_swap23 h1, nb_swap23 h2, nb_swap12 h3]
  generalize nb a b c p = x1; generalize nb a b c q = x2; generalize nb b c p q = x3
  generalize nb a c p q = x4; generalize nb a b p q = x5
  revert x1 x2 x3 x4 x5; decide

/-- crossing number with a triangle and its antipode -/
noncomputable def gt (a b c p q : V4) : ℤ := g a b c p q + g (-a) (-b) (-c) p q

def gtB (A B X Y Z : Bool) : ℤ := gB A B X Y Z + gB (!A) (!B) X Y Z

lemma gt_eq {a b c p q : V4} (h : Gen5 a b c p q) :
    gt a b c p q = gtB (nb a b c p) (nb a b c q) (nb b c p q) (nb a c p q) (nb a b p q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : ∀ {x : V4}, D a b c x ≠ 0 → nb (-a) (-b) (-c) x = !nb a b c x := by
    intro x hx; unfold nb
    rw [D_neg1, D_neg2, D_neg3, neg_neg]; exact neg_flip hx
  have e2 : ∀ {x y : V4}, nb (-x) (-y) p q = nb x y p q := by
    intro x y; unfold nb; rw [D_neg1, D_neg2, neg_neg]
  unfold gt g gtB
  rw [e1 h1, e1 h2, e2, e2, e2]

/-- the antipodal map preserves crossing numbers -/
lemma g_neg_all (a b c p q : V4) : g (-a) (-b) (-c) (-p) (-q) = g a b c p q := by
  have e : ∀ x y z w : V4, nb (-x) (-y) (-z) (-w) = nb x y z w := by
    intro x y z w; unfold nb; rw [D_neg1, D_neg2, D_neg3, D_neg4, neg_neg, neg_neg]
  unfold g; simp only [e]

/-- the lune term `e * 1[alpha * gamma < 0]` as a chain of four triangles -/
noncomputable def lune (a b c p q : V4) : ℤ :=
  - g a b (-c) p q + g a (-b) (-c) p q + g (-a) (-b) c p q - g (-a) b c p q

def luneB (A B X _Y Z : Bool) : ℤ := if A == B then 0 else if (X == B) != (Z == B) then (if B then -1 else 1) else 0

lemma lune_eq {a b c p q : V4} (h : Gen5 a b c p q) :
    lune a b c p q = luneB (nb a b c p) (nb a b c q) (nb b c p q) (nb a c p q) (nb a b p q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have n1 : ∀ {x y z w : V4}, D x y z w ≠ 0 → D (-x) y z w ≠ 0 := by
    intro x y z w hx; rw [D_neg1]; exact neg_ne_zero.mpr hx
  have n2 : ∀ {x y z w : V4}, D x y z w ≠ 0 → D x (-y) z w ≠ 0 := by
    intro x y z w hx; rw [D_neg2]; exact neg_ne_zero.mpr hx
  have n3 : ∀ {x y z w : V4}, D x y z w ≠ 0 → D x y (-z) w ≠ 0 := by
    intro x y z w hx; rw [D_neg3]; exact neg_ne_zero.mpr hx
  unfold lune g
  rw [nb_neg3 h1, nb_neg3 h2, nb_neg2 h3, nb_neg2 h4,
    nb_neg2 (n3 h1), nb_neg3 h1, nb_neg2 (n3 h2), nb_neg3 h2, nb_neg1 (n2 h3), nb_neg2 h3, nb_neg2 h5,
    nb_neg1 (n2 h1), nb_neg2 h1, nb_neg1 (n2 h2), nb_neg2 h2, nb_neg1 h3, nb_neg1 h4, nb_neg1 (n2 h5), nb_neg2 h5,
    nb_neg1 h1, nb_neg1 h2, nb_neg1 h5]
  generalize nb a b c p = x1; generalize nb a b c q = x2; generalize nb b c p q = x3
  generalize nb a c p q = x4; generalize nb a b p q = x5
  revert x1 x2 x3 x4 x5; decide

/-- symmetry of the linking number, for one pair of edges `[b,c]`, `[e,f]` with cone points `a`, `d` -/
lemma symm_pair {a b c d e f : V4} (h : Gen6 a b c d e f) :
    g a b c e f - g a b c d f + g a b c d e = g d e f b c - g d e f a c + g d e f a b := by
  have key := by_signs (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => decide (
     gB x1 x2 x12 x8 x5 - gB x0 x2 x11 x7 x4 + gB x0 x1 x10 x6 x3
      = gB (!x13) (!x14) x12 x11 x10 - gB (!x9) (!x14) x8 x7 x6 + gB (!x9) (!x13) x5 x4 x3)) (by decide +kernel) h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have r1 : ∀ {x : V4}, D x d e f ≠ 0 → nb d e f x = !nb x d e f := by
    intro x hx; unfold nb; rw [D_2341]; exact neg_flip hx
  have r2 : ∀ {x y u v : V4}, nb u v x y = nb x y u v := by
    intro x y u v; unfold nb; rw [D_3412]
  have : g d e f b c - g d e f a c + g d e f a b =
      gB (!nb b d e f) (!nb c d e f) (nb b c e f) (nb b c d f) (nb b c d e)
      - gB (!nb a d e f) (!nb c d e f) (nb a c e f) (nb a c d f) (nb a c d e)
      + gB (!nb a d e f) (!nb b d e f) (nb a b e f) (nb a b d f) (nb a b d e) := by
    unfold g
    rw [r1 h13, r1 h14, r1 h9]
    rw [@r2 b c e f, @r2 b c d f, @r2 b c d e, @r2 a c e f, @r2 a c d f, @r2 a c d e, @r2 a b e f, @r2 a b d f, @r2 a b d e]
  rw [this]
  simpa [app6, g] using key

/-- doubled local term: `2 * (e*1[alpha gamma<0]) + 2 * e tau` -/
noncomputable def t1 (a b c p q : V4) : ℤ := 2 * lune a b c p q + 2 * gt a b c p q
/-- `2` for a crossing positive about `[a,c]`, `1` for a negative one -/
noncomputable def z2 (a b c p q : V4) : ℤ :=
  if nb a b c p = nb a b c q then 0 else if nb a c p q then 1 else 2
/-- the potential -/
noncomputable def ph (a b c p q : V4) : ℤ :=
  if nb a b c p = nb a b c q ∧ nb a c p q = false ∧ ¬ (nb a b p q = false ∧ nb b c p q = false) then
    (if nb a b c p then 1 else -1) else 0
noncomputable def FF (a b c u v w : V4) : ℤ :=
  t1 a b c u v + t1 a b c v w + (2 * gt a b c u w + z2 a b c u w) + (ph a b c v w - ph a b c u v)

def FB (ku kv kw uvx uvy uvz vwx vwy vwz uwx uwy uwz : Bool) : ℤ :=
  (2 * luneB ku kv uvy uvz uvx + 2 * gtB ku kv uvy uvz uvx) +
  (2 * luneB kv kw vwy vwz vwx + 2 * gtB kv kw vwy vwz vwx) +
  (2 * gtB ku kw uwy uwz uwx + (if ku = kw then 0 else if uwz then 1 else 2)) +
  ((if kv = kw ∧ vwz = false ∧ ¬ (vwx = false ∧ vwy = false) then (if kv then 1 else -1) else 0)
   - (if ku = kv ∧ uvz = false ∧ ¬ (uvx = false ∧ uvy = false) then (if ku then 1 else -1) else 0))

/-- **Proposition 3** (two-triple inequality), multiplied by 2 -/
theorem two_triple {a b c u v w : V4} (h : Gen6 a b c u v w) : FF a b c u v w + FF u v w a b c ≤ 8 := by
  have key := by_signs (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => decide (
     FB x0 x1 x2 x3 x10 x6 x5 x12 x8 x4 x11 x7 +
     FB (!x9) (!x13) (!x14) x3 x5 x4 x10 x12 x11 x6 x8 x7 ≤ 8)) (by decide +kernel) h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have r1 : ∀ {x : V4}, D x u v w ≠ 0 → nb u v w x = !nb x u v w := by
    intro x hx; unfold nb; rw [D_2341]; exact neg_flip hx
  have r2 : ∀ {x y s t : V4}, nb s t x y = nb x y s t := by
    intro x y s t; unfold nb; rw [D_3412]
  have q : ∀ {x y s t : V4}, D x y s t ≠ 0 → D s t x y ≠ 0 := by intro x y s t hx; rwa [D_3412]
  have q1 : ∀ {x : V4}, D x u v w ≠ 0 → D u v w x ≠ 0 := by intro x hx; rw [D_2341]; exact neg_ne_zero.mpr hx
  have e1 : FF a b c u v w = FB (nb a b c u) (nb a b c v) (nb a b c w) (nb a b u v) (nb b c u v) (nb a c u v)
      (nb a b v w) (nb b c v w) (nb a c v w) (nb a b u w) (nb b c u w) (nb a c u w) := by
    unfold FF t1 z2 ph FB
    rw [lune_eq ⟨h0, h1, h10, h6, h3⟩, gt_eq ⟨h0, h1, h10, h6, h3⟩, lune_eq ⟨h1, h2, h12, h8, h5⟩, gt_eq ⟨h1, h2, h12, h8, h5⟩,
      gt_eq ⟨h0, h2, h11, h7, h4⟩]
  have e2 : FF u v w a b c = FB (!nb a u v w) (!nb b u v w) (!nb c u v w) (nb a b u v) (nb a b v w) (nb a b u w)
      (nb b c u v) (nb b c v w) (nb b c u w) (nb a c u v) (nb a c v w) (nb a c u w) := by
    unfold FF t1 z2 ph FB
    rw [lune_eq ⟨q1 h9, q1 h13, q h5, q h4, q h3⟩, gt_eq ⟨q1 h9, q1 h13, q h5, q h4, q h3⟩,
      lune_eq ⟨q1 h13, q1 h14, q h12, q h11, q h10⟩, gt_eq ⟨q1 h13, q1 h14, q h12, q h11, q h10⟩,
      gt_eq ⟨q1 h9, q1 h14, q h8, q h7, q h6⟩, r1 h9, r1 h13, r1 h14]
    rw [@r2 a b u v, @r2 a b v w, @r2 a b u w, @r2 b c u v, @r2 b c v w, @r2 b c u w, @r2 a c u v, @r2 a c v w, @r2 a c u w]
  rw [e1, e2]
  simpa [app6] using key

end TwoPolygons
