import TwoPolygons.Finite2
/-! # Theorem Z: zigzag filling with nodes of independent signs -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset

lemma Gen6.neg {a b c d e f : V4} (h : Gen6 a b c d e f) : Gen6 (-a) (-b) (-c) (-d) e f := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  constructor <;> simp only [D_neg1, D_neg2, D_neg3, D_neg4, neg_neg, ne_eq, neg_eq_zero] <;> assumption

/-- the four faces of the tetrahedron -/
lemma Gen6.f234 {a b c d e f : V4} (h : Gen6 a b c d e f) : Gen5 b c d e f := ⟨h.h10, h.h11, h.h14, h.h13, h.h12⟩
lemma Gen6.f134 {a b c d e f : V4} (h : Gen6 a b c d e f) : Gen5 a c d e f := ⟨h.h6, h.h7, h.h14, h.h9, h.h8⟩
lemma Gen6.f124 {a b c d e f : V4} (h : Gen6 a b c d e f) : Gen5 a b d e f := ⟨h.h3, h.h4, h.h13, h.h9, h.h5⟩
lemma Gen6.f123 {a b c d e f : V4} (h : Gen6 a b c d e f) : Gen5 a b c e f := ⟨h.h1, h.h2, h.h12, h.h8, h.h5⟩

/-- change of sign of one vector -/
def sm (s : Bool) (v : V4) : V4 := if s then -v else v

lemma Gen6.sm4 {a b c d e f : V4} (h : Gen6 a b c d e f) (s : Bool) : Gen6 a b c (sm s d) e f := by
  cases s
  · simpa [sm] using h
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    constructor <;> simp only [sm, ite_true, D_neg1, D_neg2, D_neg3, D_neg4, neg_neg, ne_eq, neg_eq_zero] <;> assumption
lemma Gen6.sm2 {a b c d e f : V4} (h : Gen6 a b c d e f) (s : Bool) : Gen6 a (sm s b) c d e f := by
  cases s
  · simpa [sm] using h
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    constructor <;> simp only [sm, ite_true, D_neg1, D_neg2, D_neg3, D_neg4, neg_neg, ne_eq, neg_eq_zero] <;> assumption

/-- a family of arcs `[p i, p' i]` that is a closed 1-cycle -/
def Closed {I : Type} [Fintype I] (p p' : I → V4) : Prop := ∀ F : V4 → ℤ, ∑ i, F (p' i) = ∑ i, F (p i)

variable {I : Type} [Fintype I]

/-- crossing number of a cycle with a triangle, and with a triangle plus its antipode -/
noncomputable def G (p p' : I → V4) (a b c : V4) : ℤ := ∑ i, g a b c (p i) (p' i)
noncomputable def Gt (p p' : I → V4) (a b c : V4) : ℤ := ∑ i, gt a b c (p i) (p' i)

lemma G_cocycle {p p' : I → V4} (hc : Closed p p') {a b c d : V4} (h : ∀ i, Gen6 a b c d (p i) (p' i)) :
    G p p' b c d = G p p' a c d - G p p' a b d + G p p' a b c := by
  have e : ∑ i, (g b c d (p i) (p' i) - g a c d (p i) (p' i) + g a b d (p i) (p' i) - g a b c (p i) (p' i))
      = ∑ i, (sg a b c d (p i) - sg a b c d (p' i)) := Finset.sum_congr rfl fun i _ => cocycle (h i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at e
  have := hc (sg a b c d)
  unfold G; linarith

lemma Gt_eq (p p' : I → V4) (a b c : V4) : Gt p p' a b c = G p p' a b c + G p p' (-a) (-b) (-c) := by
  unfold Gt G gt; rw [Finset.sum_add_distrib]

lemma Gt_cocycle {p p' : I → V4} (hc : Closed p p') {a b c d : V4} (h : ∀ i, Gen6 a b c d (p i) (p' i)) :
    Gt p p' b c d = Gt p p' a c d - Gt p p' a b d + Gt p p' a b c := by
  have h1 := G_cocycle hc h
  have h2 := G_cocycle hc fun i => (h i).neg
  simp only [Gt_eq]; linarith

lemma Gen5.neg {a b c p q : V4} (h : Gen5 a b c p q) : Gen5 (-a) (-b) (-c) p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp only [D_neg1, D_neg2, D_neg3, neg_neg, ne_eq, neg_eq_zero] <;> assumption

lemma G_swap {p p' : I → V4} {a b c : V4} (h : ∀ i, Gen5 a b c (p i) (p' i)) : G p p' a c b = - G p p' a b c := by
  unfold G; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => g_swap (h i)
lemma Gt_swap {p p' : I → V4} {a b c : V4} (h : ∀ i, Gen5 a b c (p i) (p' i)) : Gt p p' a c b = - Gt p p' a b c := by
  rw [Gt_eq, Gt_eq, G_swap h, G_swap fun i => (h i).neg]; ring

/-- scalar product -/
def dot (a b : V4) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

lemma cramer_dot (x y q p p' v : V4) : D x y q p * dot v p' - D x y q p' * dot v p
    + D x y p p' * dot v q - D x q p p' * dot v y + D y q p p' * dot v x = 0 := by
  simp only [D_eq, dot]; ring

noncomputable def sd (v p : V4) : Bool := decide (dot v p < 0)

lemma side_iff {x y q p p' v : V4} (h1 : D x y q p ≠ 0) (h2 : D x y q p' ≠ 0) (hx : dot v x = 0) (hy : dot v y = 0)
    (hq : dot v q = 0) (hp : dot v p ≠ 0) (hp' : dot v p' ≠ 0) :
    (nb x y q p = nb x y q p') ↔ (sd v p = sd v p') := by
  have key := cramer_dot x y q p p' v
  rw [hx, hy, hq] at key
  have k : D x y q p * dot v p' = D x y q p' * dot v p := by linarith
  have k1 := mul_sign h1 hp'
  have k2 := mul_sign h2 hp
  rw [k, k2] at k1
  unfold nb sd
  revert k1
  generalize decide (D x y q p < 0) = a; generalize decide (D x y q p' < 0) = b
  generalize decide (dot v p < 0) = c; generalize decide (dot v p' < 0) = d
  revert a b c d; decide

lemma gt_sm3 {x y q p p' : V4} (h : Gen5 x y q p p') (s : Bool) : gt x y (sm s q) p p' =
    gtB (nb x y q p ^^ s) (nb x y q p' ^^ s) (nb y q p p' ^^ s) (nb x q p p' ^^ s) (nb x y p p') := by
  cases s
  · simp [sm, gt_eq h]
  · have h' : Gen5 x y (-q) p p' := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      constructor <;> simp only [D_neg1, D_neg2, D_neg3, neg_neg, ne_eq, neg_eq_zero] <;> assumption
    simp only [sm, ite_true, gt_eq h', nb_neg3 h.h1, nb_neg3 h.h2, nb_neg2 h.h3, nb_neg2 h.h4, Bool.xor_true]

lemma gt_sm13 {x y q p p' : V4} (h : Gen5 x y q p p') (s t : Bool) : gt (sm s x) y (sm t q) p p' =
    gtB (nb x y q p ^^ s ^^ t) (nb x y q p' ^^ s ^^ t) (nb y q p p' ^^ t) (nb x q p p' ^^ s ^^ t) (nb x y p p' ^^ s) := by
  cases s
  · simpa [sm] using gt_sm3 h t
  · have h' : Gen5 (-x) y q p p' := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      constructor <;> simp only [D_neg1, D_neg2, D_neg3, neg_neg, ne_eq, neg_eq_zero] <;> assumption
    simp only [sm, ite_true]
    have := gt_sm3 h' t
    simp only [sm] at this
    rw [this, nb_neg1 h.h1, nb_neg1 h.h2, nb_neg1 h.h4, nb_neg1 h.h5]
    simp only [Bool.xor_true]

/-- first triangle of a face: only crossings positive about the edge contribute (at most 1 in two choices) -/
lemma boundA {x y q p p' : V4} (h : Gen5 x y q p p') :
    (gt x y (sm false q) p p' + gt x y (sm true q) p p' ≤ if nb x y q p = nb x y q p' then 0 else if nb x y p p' then 0 else 1) ∧
    (-(gt x y (sm false q) p p' + gt x y (sm true q) p p') ≤ if nb x y q p = nb x y q p' then 0 else if nb x y p p' then 1 else 0) := by
  rw [gt_sm3 h, gt_sm3 h]
  generalize nb x y q p = x1; generalize nb x y q p' = x2; generalize nb y q p p' = x3
  generalize nb x q p p' = x4; generalize nb x y p p' = x5
  revert x1 x2 x3 x4 x5; decide

/-- the other triangles of a face -/
lemma boundB {x y q p p' : V4} (h : Gen5 x y q p p') :
    |gt (sm false x) y (sm false q) p p' + gt (sm false x) y (sm true q) p p' + gt (sm true x) y (sm false q) p p'
      + gt (sm true x) y (sm true q) p p'| ≤ if nb x y q p = nb x y q p' then 0 else 1 := by
  simp only [gt_sm13 h]
  generalize nb x y q p = x1; generalize nb x y q p' = x2; generalize nb y q p p' = x3
  generalize nb x q p p' = x4; generalize nb x y p p' = x5
  revert x1 x2 x3 x4 x5; decide

/-- telescoping along the zigzag -/
lemma zigzag_tel (f : ℕ → ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * (f (k + 1) (k - 2) - f (k - 1) (k - 2))
    + ∑ m ∈ range M, (-1 : ℤ) ^ m * (f (m + 3) (m + 1) - f (m + 3) m - f (m + 2) (m + 1) + f (m + 2) m)
    = (-1 : ℤ) ^ M * (f (M + 3) M - f (M + 2) M) := by
  induction M with
  | zero => simp [Finset.sum_range_succ]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := M)]
    have e1 : M + 3 - 2 = M + 1 := by omega
    have e2 : M + 3 - 1 = M + 2 := by omega
    rw [e1, e2]
    have e3 : (-1 : ℤ) ^ (M + 3) = - (-1) ^ M := by ring
    have e4 : (-1 : ℤ) ^ (M + 1) = - (-1) ^ M := by ring
    rw [e3, e4]
    linear_combination ih

/-- successor in the ladder: the last corner is its own successor -/
def sc (M k : ℕ) : ℕ := min (k + 1) (M + 2)

lemma zigzag_tel' (f : ℕ → ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * (f (sc M k) (k - 2) - f (k - 1) (k - 2))
    + ∑ m ∈ range M, (-1 : ℤ) ^ m * (f (m + 3) (m + 1) - f (m + 3) m - f (m + 2) (m + 1) + f (m + 2) m) = 0 := by
  have h := zigzag_tel f M
  rw [Finset.sum_range_succ] at h ⊢
  have e : ∑ k ∈ range (M + 2), (-1 : ℤ) ^ k * (f (sc M k) (k - 2) - f (k - 1) (k - 2))
      = ∑ k ∈ range (M + 2), (-1 : ℤ) ^ k * (f (k + 1) (k - 2) - f (k - 1) (k - 2)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k < M + 2 := Finset.mem_range.mp hk
    rw [show sc M k = k + 1 by unfold sc; omega]
  rw [e]
  have e1 : M + 2 - 2 = M := by omega
  have e2 : sc M (M + 2) = M + 2 := by unfold sc; omega
  have e3 : (-1 : ℤ) ^ (M + 2) = (-1) ^ M := by ring
  rw [e1, e3] at h ⊢
  rw [e2]
  have e4 : M + 2 - 1 = M + 1 := by omega
  rw [e4] at h ⊢
  linear_combination h


/-- node with the sign attached to the parity of its index -/
def nd (q : ℕ → V4) (s t : Bool) (m : ℕ) : V4 := if m % 2 = 0 then sm s (q m) else sm t (q m)

lemma nd_cases (q : ℕ → V4) (s t : Bool) (m : ℕ) : ∃ r, nd q s t m = sm r (q m) := by
  unfold nd; split
  · exact ⟨s, rfl⟩
  · exact ⟨t, rfl⟩

/-- Hypotheses of Theorem Z in ladder order.  `n = M + 3` corners.  Corner `k` lies in the great sphere
with normal `ν k`, its edge joins `u (k-1)` and `u (sc M k)`, and `q m` is a common point of the
spheres `m, m+1, m+2`. -/
structure Ladder (M : ℕ) (u q ν : ℕ → V4) (z : V4) (p p' : I → V4) : Prop where
  hA : ∀ k < M + 3, ∀ i, Gen6 z (u (k - 1)) (u (sc M k)) (q (k - 2)) (p i) (p' i)
  hB : ∀ m < M, ∀ i, Gen6 z (q m) (u (m + 3)) (q (m + 1)) (p i) (p' i)
  hB' : ∀ m < M, ∀ i, Gen6 z (q m) (u (m + 2)) (q (m + 1)) (p i) (p' i)
  o1 : ∀ k < M + 3, dot (ν k) (u (k - 1)) = 0
  o2 : ∀ k < M + 3, dot (ν k) (u (sc M k)) = 0
  q0 : ∀ m < M + 1, dot (ν m) (q m) = 0
  q1 : ∀ m < M + 1, dot (ν (m + 1)) (q m) = 0
  q2 : ∀ m < M + 1, dot (ν (m + 2)) (q m) = 0
  hp : ∀ k < M + 3, ∀ i, dot (ν k) (p i) ≠ 0
  hp' : ∀ k < M + 3, ∀ i, dot (ν k) (p' i) ≠ 0

/-- the weight of a crossing with corner sphere `k`: 2 if positive about the oriented edge, 1 if negative -/
noncomputable def wt (M : ℕ) (u ν : ℕ → V4) (p p' : V4) (k : ℕ) : ℤ :=
  if sd (ν k) p = sd (ν k) p' then 0
  else if (nb (u (k - 1)) (u (sc M k)) p p' ^^ decide (k % 2 = 1)) then 1 else 2

variable {M : ℕ} {u q ν : ℕ → V4} {z : V4} {p p' : I → V4}

lemma Ladder.qk (L : Ladder M u q ν z p p') (k : ℕ) (hk : k < M + 3) : dot (ν k) (q (k - 2)) = 0 := by
  rcases k with _ | _ | k
  · exact L.q0 0 (by omega)
  · exact L.q1 0 (by omega)
  · exact L.q2 k (by omega)

/-- the filling, for one choice of signs -/
lemma Ladder.fill (L : Ladder M u q ν z p p') (hc : Closed p p') (s t : Bool) :
    ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' z (u (k - 1)) (u (sc M k)) =
    ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' (u (k - 1)) (u (sc M k)) (nd q s t (k - 2))
    + ∑ m ∈ range M, (-1 : ℤ) ^ m * (Gt p p' (nd q s t m) (u (m + 3)) (nd q s t (m + 1))
        - Gt p p' (nd q s t m) (u (m + 2)) (nd q s t (m + 1))) := by
  have A : ∀ k < M + 3, ∀ i, Gen6 z (u (k - 1)) (u (sc M k)) (nd q s t (k - 2)) (p i) (p' i) := by
    intro k hk i; obtain ⟨r, hr⟩ := nd_cases q s t (k - 2); rw [hr]; exact (L.hA k hk i).sm4 r
  have B : ∀ m < M, ∀ i, Gen6 z (nd q s t m) (u (m + 3)) (nd q s t (m + 1)) (p i) (p' i) := by
    intro m hm i; obtain ⟨r, hr⟩ := nd_cases q s t m; obtain ⟨r', hr'⟩ := nd_cases q s t (m + 1)
    rw [hr, hr']; exact ((L.hB m hm i).sm4 r').sm2 r
  have B' : ∀ m < M, ∀ i, Gen6 z (nd q s t m) (u (m + 2)) (nd q s t (m + 1)) (p i) (p' i) := by
    intro m hm i; obtain ⟨r, hr⟩ := nd_cases q s t m; obtain ⟨r', hr'⟩ := nd_cases q s t (m + 1)
    rw [hr, hr']; exact ((L.hB' m hm i).sm4 r').sm2 r
  have T := zigzag_tel' (fun j m => Gt p p' z (u j) (nd q s t m)) M
  have e1 : ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' (u (k - 1)) (u (sc M k)) (nd q s t (k - 2)) =
      ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' z (u (k - 1)) (u (sc M k)) +
      ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * (Gt p p' z (u (sc M k)) (nd q s t (k - 2)) - Gt p p' z (u (k - 1)) (nd q s t (k - 2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Gt_cocycle hc (A k (Finset.mem_range.mp hk))]; ring
  have e2 : ∑ m ∈ range M, (-1 : ℤ) ^ m * (Gt p p' (nd q s t m) (u (m + 3)) (nd q s t (m + 1))
        - Gt p p' (nd q s t m) (u (m + 2)) (nd q s t (m + 1))) =
      ∑ m ∈ range M, (-1 : ℤ) ^ m * (Gt p p' z (u (m + 3)) (nd q s t (m + 1)) - Gt p p' z (u (m + 3)) (nd q s t m)
        - Gt p p' z (u (m + 2)) (nd q s t (m + 1)) + Gt p p' z (u (m + 2)) (nd q s t m)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.mp hm
    rw [Gt_cocycle hc (B m hm), Gt_cocycle hc (B' m hm)]
    have s1 := Gt_swap (p := p) (p' := p') fun i => (B m hm i).f123
    have s2 := Gt_swap (p := p) (p' := p') fun i => (B' m hm i).f123
    rw [s1, s2]; ring
  rw [e1, e2]; linarith [T]

end TwoPolygons
