import LeanShapes.Final

/-!
# The lower bound `c* ≥ 1/8`, on the cyclic shapes
Corners `v_i = (1, i, i², i³, i⁴)`, `0 ≤ i < n`; vertex map `C_i = (-1)^i (1, i, i², i³)`; counting point
`z = (1, n, n², n³)`.  A facet `a < b < c < d` covers `z` only if `a` is odd, `b` even, `c` odd, `d` even, and then it
counts `+1`.  All `{i, i+1, j, j+1}` with `i < j` odd are such facets.  So the degree is at least `binom(m, 2)`,
`m = ⌊(n-1)/2⌋`.
-/
open Finset Filter Topology TwoPolygons

namespace Shapes

/-- the point `(1, s, s², s³)` -/
def g4 (s : ℝ) : V4 := ![1, s, s ^ 2, s ^ 3]

/-- the vertex map: `v_i ↦ (-1)^i (1, i, i², i³)` -/
noncomputable def altMap (x : V5) : V4 := ((-1 : ℝ) ^ ⌊x 1⌋₊) • ![x 0, x 1, x 2, x 3]

lemma altMap_mc (i : ℕ) : altMap (mc i) = ((-1 : ℝ) ^ i) • g4 i := by
  have h : mc i 1 = (i : ℝ) := by simp [mc]
  have h0 : mc i 0 = 1 := by simp [mc]
  have h2 : mc i 2 = (i : ℝ) ^ 2 := by simp [mc]
  have h3 : mc i 3 = (i : ℝ) ^ 3 := by simp [mc]
  unfold altMap g4
  rw [h, h0, h2, h3, Nat.floor_natCast]

/-- product of the six differences -/
def V6 (a b c d : ℝ) : ℝ := (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)

lemma D_g4 (p q r s a b c d : ℝ) : D (p • g4 a) (q • g4 b) (r • g4 c) (s • g4 d) = p * q * r * s * V6 a b c d := by
  rw [D_eq]
  simp only [Pi.smul_apply, smul_eq_mul, g4, Matrix.cons_val]
  unfold V6; ring

lemma sq_sign (i : ℕ) : ((-1 : ℝ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)

lemma V6_ne {a b c d : ℝ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : V6 a b c d ≠ 0 := by
  unfold V6
  simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
  exact ⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩

lemma reg_alt {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Reg (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d)) (g4 n) := by
  have hz : g4 n = (1 : ℝ) • g4 n := (one_smul _ _).symm
  have k : ∀ {x y : ℕ}, x ≠ y → (x : ℝ) ≠ y := fun h => by exact_mod_cast h
  have s := sq_sign
  rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, hz]
  constructor <;> rw [D_g4]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (s a) (s b)) (s c)) (s d))
      (V6_ne (k h1) (k h2) (k h3) (k h4) (k h5) (k h6))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (s b)) (s c)) (s d))
      (V6_ne (k hb.ne') (k hc.ne') (k hd.ne') (k h4) (k h5) (k h6))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (s a) one_ne_zero) (s c)) (s d))
      (V6_ne (k ha.ne) (k h2) (k h3) (k hc.ne') (k hd.ne') (k h6))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (s a) (s b)) one_ne_zero) (s d))
      (V6_ne (k h1) (k ha.ne) (k h3) (k hb.ne) (k h5) (k hd.ne'))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (s a) (s b)) (s c)) one_ne_zero)
      (V6_ne (k h1) (k h2) (k ha.ne) (k h4) (k hb.ne) (k hc.ne))

/-- The covering rule on the cyclic shape. -/
lemma cov_alt {n a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n) :
    cov (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d)) (g4 n)
      = if Odd a ∧ Even b ∧ Odd c ∧ Even d then 1 else 0 := by
  have r := reg_alt (n := n) (a := a) (b := b) (c := c) (d := d) (by omega) (by omega) (by omega) hd (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hz : g4 n = (1 : ℝ) • g4 n := (one_smul _ _).symm
  have x1 : (0 : ℝ) < b - a := sub_pos.mpr (by exact_mod_cast hab)
  have x2 : (0 : ℝ) < c - b := sub_pos.mpr (by exact_mod_cast hbc)
  have x3 : (0 : ℝ) < d - c := sub_pos.mpr (by exact_mod_cast hcd)
  have x4 : (0 : ℝ) < n - d := sub_pos.mpr (by exact_mod_cast hd)
  have x5 : (0 : ℝ) < c - a := by linarith
  have x6 : (0 : ℝ) < d - a := by linarith
  have x7 : (0 : ℝ) < d - b := by linarith
  have x8 : (0 : ℝ) < n - a := by linarith
  have x9 : (0 : ℝ) < n - b := by linarith
  have x10 : (0 : ℝ) < n - c := by linarith
  have v0 : 0 < V6 a b c d := by unfold V6; positivity
  have sg : ∀ i : ℕ, (Even i ∧ (-1 : ℝ) ^ i = 1) ∨ (Odd i ∧ (-1 : ℝ) ^ i = -1) := fun i => by
    rcases Nat.even_or_odd i with h | h
    · exact Or.inl ⟨h, h.neg_one_pow⟩
    · exact Or.inr ⟨h, h.neg_one_pow⟩
  have r0 := r.h0
  have hcov := covers_iff (z := g4 n) r0
  -- the four quotients
  have q1 : D (g4 n) (altMap (mc b)) (altMap (mc c)) (altMap (mc d)) / D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d))
      = (-1 : ℝ) ^ a * (-(((n : ℝ) - b) * (n - c) * (n - d) * (c - b) * (d - b) * (d - c) / V6 a b c d)) := by
    rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, hz, D_g4, D_g4]
    have := sq_sign b; have := sq_sign c; have := sq_sign d
    have hsa : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sq_sign a) (sq_sign b)) (sq_sign c)) (sq_sign d)) v0.ne')]
    have e : (-1 : ℝ) ^ a * -((n - b) * (n - c) * (n - d) * (c - b) * (d - b) * (d - c) / V6 a b c d) *
        ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * V6 a b c d)
        = -(((-1 : ℝ) ^ a * (-1) ^ a) * ((-1) ^ b * (-1) ^ c * (-1) ^ d) * ((n - b) * (n - c) * (n - d) * (c - b) * (d - b) * (d - c)) * (V6 a b c d / V6 a b c d)) := by ring
    rw [e, hsa, div_self v0.ne']
    unfold V6; ring
  have q2 : D (altMap (mc a)) (g4 n) (altMap (mc c)) (altMap (mc d)) / D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d))
      = (-1 : ℝ) ^ b * (((n : ℝ) - a) * (c - a) * (d - a) * (n - c) * (n - d) * (d - c) / V6 a b c d) := by
    rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, hz, D_g4, D_g4]
    have hsa : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sq_sign a) (sq_sign b)) (sq_sign c)) (sq_sign d)) v0.ne')]
    have e : (-1 : ℝ) ^ b * ((n - a) * (c - a) * (d - a) * (n - c) * (n - d) * (d - c) / V6 a b c d) *
        ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * V6 a b c d)
        = (((-1 : ℝ) ^ b * (-1) ^ b) * ((-1) ^ a * (-1) ^ c * (-1) ^ d) * ((n - a) * (c - a) * (d - a) * (n - c) * (n - d) * (d - c)) * (V6 a b c d / V6 a b c d)) := by ring
    rw [e, hsa, div_self v0.ne']
    unfold V6; ring
  have q3 : D (altMap (mc a)) (altMap (mc b)) (g4 n) (altMap (mc d)) / D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d))
      = (-1 : ℝ) ^ c * (-(((b : ℝ) - a) * (n - a) * (d - a) * (n - b) * (d - b) * (n - d) / V6 a b c d)) := by
    rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, hz, D_g4, D_g4]
    have hsa : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sq_sign a) (sq_sign b)) (sq_sign c)) (sq_sign d)) v0.ne')]
    have e : (-1 : ℝ) ^ c * -((b - a) * (n - a) * (d - a) * (n - b) * (d - b) * (n - d) / V6 a b c d) *
        ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * V6 a b c d)
        = -(((-1 : ℝ) ^ c * (-1) ^ c) * ((-1) ^ a * (-1) ^ b * (-1) ^ d) * ((b - a) * (n - a) * (d - a) * (n - b) * (d - b) * (n - d)) * (V6 a b c d / V6 a b c d)) := by ring
    rw [e, hsa, div_self v0.ne']
    unfold V6; ring
  have q4 : D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (g4 n) / D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d))
      = (-1 : ℝ) ^ d * (((b : ℝ) - a) * (c - a) * (n - a) * (c - b) * (n - b) * (n - c) / V6 a b c d) := by
    rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, hz, D_g4, D_g4]
    have hsa : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sq_sign a) (sq_sign b)) (sq_sign c)) (sq_sign d)) v0.ne')]
    have e : (-1 : ℝ) ^ d * ((b - a) * (c - a) * (n - a) * (c - b) * (n - b) * (n - c) / V6 a b c d) *
        ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * V6 a b c d)
        = (((-1 : ℝ) ^ d * (-1) ^ d) * ((-1) ^ a * (-1) ^ b * (-1) ^ c) * ((b - a) * (c - a) * (n - a) * (c - b) * (n - b) * (n - c)) * (V6 a b c d / V6 a b c d)) := by ring
    rw [e, hsa, div_self v0.ne']
    unfold V6; ring
  rw [q1, q2, q3, q4] at hcov
  have p1 : 0 < ((n : ℝ) - b) * (n - c) * (n - d) * (c - b) * (d - b) * (d - c) / V6 a b c d := by positivity
  have p2 : 0 < ((n : ℝ) - a) * (c - a) * (d - a) * (n - c) * (n - d) * (d - c) / V6 a b c d := by positivity
  have p3 : 0 < ((b : ℝ) - a) * (n - a) * (d - a) * (n - b) * (d - b) * (n - d) / V6 a b c d := by positivity
  have p4 : 0 < ((b : ℝ) - a) * (c - a) * (n - a) * (c - b) * (n - b) * (n - c) / V6 a b c d := by positivity
  have neg : ∀ (i : ℕ) (t : ℝ), 0 < t → (0 < (-1 : ℝ) ^ i * (-t) ↔ Odd i) := fun i t ht => by
    rcases sg i with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun k => by linarith, fun k => absurd h (Nat.not_even_iff_odd.mpr k)⟩
    · exact ⟨fun _ => h, fun _ => by linarith⟩
  have pos : ∀ (i : ℕ) (t : ℝ), 0 < t → (0 < (-1 : ℝ) ^ i * t ↔ Even i) := fun i t ht => by
    rcases sg i with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun _ => h, fun _ => by linarith⟩
    · exact ⟨fun k => by linarith, fun k => absurd k (Nat.not_even_iff_odd.mpr h)⟩
  rw [neg a _ p1, pos b _ p2, neg c _ p3, pos d _ p4] at hcov
  unfold cov
  by_cases h : Odd a ∧ Even b ∧ Odd c ∧ Even d
  · rw [ite_eq_left (hcov.mpr h), ite_eq_left h]
    have : 0 < D (altMap (mc a)) (altMap (mc b)) (altMap (mc c)) (altMap (mc d)) := by
      rw [altMap_mc, altMap_mc, altMap_mc, altMap_mc, D_g4, h.1.neg_one_pow, h.2.1.neg_one_pow, h.2.2.1.neg_one_pow,
        h.2.2.2.neg_one_pow]
      linarith
    rw [sign_pos this]; rfl
  · rw [ite_eq_right (mt hcov.mp h), ite_eq_right h]

/-- the 5-dimensional Vandermonde determinant -/
lemma D5_mc (a b c d s : ℕ) : D5 ![mc a, mc b, mc c, mc d, mc s]
    = V6 a b c d * (((s : ℝ) - a) * (s - b) * (s - c) * (s - d)) := by
  have h : (Matrix.of ![mc a, mc b, mc c, mc d, mc s]) = Matrix.vandermonde ![(a : ℝ), b, c, d, s] := by
    ext i j
    fin_cases i <;> rfl
  have e : D5 ![mc a, mc b, mc c, mc d, mc s] = (Matrix.vandermonde ![(a : ℝ), b, c, d, s]).det := by
    rw [← h]; exact detRow_eq _
  rw [e, Matrix.det_vandermonde]
  have i0 : Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have i1 : Ioi (1 : Fin 5) = {2, 3, 4} := by decide
  have i2 : Ioi (2 : Fin 5) = {3, 4} := by decide
  have i3 : Ioi (3 : Fin 5) = {4} := by decide
  have i4 : Ioi (4 : Fin 5) = ∅ := by decide
  rw [Fin.prod_univ_five, i0, i1, i2, i3, i4]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton,
    prod_insert (by decide), prod_insert (by decide), prod_singleton, prod_insert (by decide), prod_singleton,
    prod_singleton, prod_empty]
  simp only [Matrix.cons_val]
  unfold V6; ring

lemma orient_sgn (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (a b c d : V5) :
    (orient X hX h5).sgn a b c d = (SignType.sign (D5 ![a, b, c, d, ∑ x ∈ X, x]) : ℤ) := rfl

section
variable {n : ℕ} (h5 : 5 ≤ (cyc n).card)

/-- Every facet of the cyclic shape counts 0 or +1; the covered ones are given by the parity rule. -/
lemma value_sorted {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) (ht : IsFacet (cyc n) {mc a, mc b, mc c, mc d}) :
    Surface.Qset (orient (cyc n) (cyc_config n) h5) altMap (g4 n) {mc a, mc b, mc c, mc d}
      = if Odd a ∧ Even b ∧ Odd c ∧ Even d then 1 else 0 := by
  have hv : Function.Injective ![mc a, mc b, mc c, mc d] := by
    have k : ∀ {x y : ℕ}, x < y → mc x ≠ mc y := fun h => mc_inj.ne h.ne
    have k1 := k hab; have k2 := k hbc; have k3 := k hcd
    have k4 := k (hab.trans hbc); have k5 := k (hbc.trans hcd); have k6 := k ((hab.trans hbc).trans hcd)
    intro i j e
    fin_cases i <;> fin_cases j <;> simp at e <;>
      first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)
  have h1 := Surface.Qset_eq (o := orient (cyc n) (cyc_config n) h5) (C := altMap) (z := g4 n) hv
  have h2 : Surface.cs ![mc a, mc b, mc c, mc d] = {mc a, mc b, mc c, mc d} := rfl
  rw [h2] at h1
  rw [h1]
  have h3 : ∀ (o : (surf (cyc n) (cyc_config n) h5).Orient) (p q r s : V5), Surface.Q o altMap (g4 n) ![p, q, r, s]
      = o.sgn p q r s * cov (altMap p) (altMap q) (altMap r) (altMap s) (g4 n) := fun _ _ _ _ _ => rfl
  rw [h3, orient_sgn, cov_alt hab hbc hcd hd]
  by_cases h : Odd a ∧ Even b ∧ Odd c ∧ Even d
  · rw [ite_eq_left h, mul_one]
    have ha : 0 < a := h.1.pos
    have m0 : mc 0 ∈ cyc n := mem_image_of_mem _ (mem_range.mpr (by omega))
    have n0 : mc 0 ∉ ({mc a, mc b, mc c, mc d} : Finset V5) := by
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or]; omega
    have p := (nf_spec (cyc_config n) h5 ht).2.1 _ m0 n0
    have e := D5_facet (cyc_config n) h5 ht (mc 0)
    rw [D5_mc] at e
    have x1 : (0 : ℝ) < b - a := sub_pos.mpr (by exact_mod_cast hab)
    have x2 : (0 : ℝ) < c - b := sub_pos.mpr (by exact_mod_cast hbc)
    have x3 : (0 : ℝ) < d - c := sub_pos.mpr (by exact_mod_cast hcd)
    have x4 : (0 : ℝ) < a := by exact_mod_cast ha
    have x5 : (0 : ℝ) < c - a := by linarith
    have x6 : (0 : ℝ) < d - a := by linarith
    have x7 : (0 : ℝ) < d - b := by linarith
    have y1 : (0 : ℝ) < b := by linarith
    have y2 : (0 : ℝ) < c := by linarith
    have y3 : (0 : ℝ) < d := by linarith
    have v0 : 0 < V6 a b c d := by unfold V6; positivity
    have l : 0 < V6 a b c d * ((((0 : ℕ) : ℝ) - a) * ((0 : ℕ) - b) * ((0 : ℕ) - c) * ((0 : ℕ) - d)) := by
      have : (((0 : ℕ) : ℝ) - a) * ((0 : ℕ) - b) * ((0 : ℕ) - c) * ((0 : ℕ) - d) = a * b * c * d := by push_cast; ring
      rw [this]; positivity
    rw [e] at l
    have aux : ∀ x y : ℝ, 0 < y → 0 < x * y → 0 < x := fun x y h1 h2 => (mul_pos_iff_of_pos_right h1).mp h2
    generalize nf (cyc n) {mc a, mc b, mc c, mc d} (mc 0) = N at p l
    generalize D5 ![mc a, mc b, mc c, mc d, ∑ x ∈ cyc n, x] = M at l ⊢
    have l' := aux _ _ p l
    rw [sign_pos l']; exact SignType.coe_one
  · rw [ite_eq_right h, mul_zero]

/-- Every facet of the cyclic shape, with its corners in increasing order. -/
lemma facet_sorted {t : Finset V5} (ht : IsFacet (cyc n) t) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ t = {mc a, mc b, mc c, mc d} := by
  obtain ⟨S, hS, rfl⟩ := Finset.subset_image_iff.mp ht.1
  have h4 : S.card = 4 := by rw [← card_image_of_injective S mc_inj]; exact ht.2.1
  let e := S.orderEmbOfFin h4
  have mem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem h4 i
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide),
    mem_range.mp (by exact_mod_cast hS (mem 3)), ?_⟩
  have : S = {e 0, e 1, e 2, e 3} := by
    have h1 : S = univ.image e := by
      apply coe_injective; rw [coe_image, coe_univ, Set.image_univ]; exact (S.range_orderEmbOfFin h4).symm
    have h2 := Surface.cs_eq_image (fun i => e i)
    rw [h2]; exact h1
  conv_lhs => rw [this]
  simp only [image_insert, image_singleton]

/-- `{i, i+1, j, j+1}` is a facet of the cyclic shape. -/
lemma cyc_facet {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (h1 : i ≠ j) (h2 : i + 1 ≠ j) (h3 : j + 1 ≠ i) :
    IsFacet (cyc n) {mc i, mc (i + 1), mc j, mc (j + 1)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_range.mpr (by omega))
  · rw [card_eq_four]
    exact ⟨_, _, _, _, mc_inj.ne (by omega), mc_inj.ne h1, mc_inj.ne (by omega), mc_inj.ne h2, mc_inj.ne (by omega),
      mc_inj.ne (by omega), rfl⟩
  · let a : ℝ := i
    let b : ℝ := j
    let p := a * (a + 1)
    let q := b * (b + 1)
    let r := -(2 * a + 1)
    let s := -(2 * b + 1)
    refine ⟨polyForm ![p * q, r * q + p * s, q + r * s + p, r + s, 1], ?_, ?_⟩
    all_goals
      have hp : ∀ x : ℕ, polyForm ![p * q, r * q + p * s, q + r * s + p, r + s, 1] (mc x)
          = (((x : ℝ) - a) * (x - (a + 1))) * ((x - b) * (x - (b + 1))) := by
        intro x; rw [polyForm_mc]; simp only [Matrix.cons_val, p, q, r, s]; ring
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rw [hp] <;> simp [a, b]
    · intro x hx hx'
      obtain ⟨x, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] at hx'
      rw [hp]
      have key : ∀ k : ℕ, x ≠ k → x ≠ k + 1 → 0 < ((x : ℝ) - k) * (x - (k + 1)) := by
        intro k h1 h2
        rcases lt_or_ge x k with h | h
        · have : (x : ℝ) < k := by exact_mod_cast h
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have : (k + 1 : ℝ) < x := by
            have : k + 1 < x := by omega
            exact_mod_cast this
          exact mul_pos (by linarith) (by linarith)
      exact mul_pos (key i hx'.1 hx'.2.1) (key j hx'.2.2.1 hx'.2.2.2)

lemma cyc_verts : (surf (cyc n) (cyc_config n) h5).verts = cyc n := by
  apply subset_antisymm verts_subset
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
  have hs := mem_range.mp hs
  have hn : 5 ≤ n := by rwa [cyc_card] at h5
  rw [Surface.mem_verts]
  by_cases h3 : 3 ≤ s
  · refine ⟨_, mem_facets.mpr (cyc_facet (n := n) (i := 0) (j := s - 1) (by omega) (by omega) (by omega) (by omega) (by omega)), ?_⟩
    have : s - 1 + 1 = s := by omega
    rw [this]; simp
  · by_cases h1 : s = 0
    · refine ⟨_, mem_facets.mpr (cyc_facet (n := n) (i := 0) (j := 3) (by omega) (by omega) (by omega) (by omega) (by omega)), ?_⟩
      rw [h1]; simp
    · refine ⟨_, mem_facets.mpr (cyc_facet (n := n) (i := s - 1) (j := 3) (by omega) (by omega) (by omega) (by omega) (by omega)), ?_⟩
      have : s - 1 + 1 = s := by omega
      rw [this]; simp

lemma cyc_general : General (cyc n) altMap (g4 n) := by
  intro a b c d h
  have hm : ∀ x ∈ ({a, b, c, d} : Finset V5), ∃ i < n, mc i = x := fun x hx => by
    obtain ⟨i, hi, e⟩ := mem_image.mp (h.1 hx); exact ⟨i, mem_range.mp hi, e⟩
  obtain ⟨i, hi, rfl⟩ := hm a (by simp)
  obtain ⟨j, hj, rfl⟩ := hm b (by simp)
  obtain ⟨k, hk, rfl⟩ := hm c (by simp)
  obtain ⟨l, hl, rfl⟩ := hm d (by simp)
  have h4 := h.2.1
  have key : ∀ x y z : V5, ({mc i, mc j, mc k, mc l} : Finset V5) ≠ {x, y, z} := fun x y z e => by
    rw [e] at h4; have := card_le_three (a := x) (b := y) (c := z); omega
  refine reg_alt hi hj hk hl ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro rfl
  · exact key (mc i) (mc k) (mc l) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key (mc i) (mc j) (mc l) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key (mc i) (mc j) (mc k) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key (mc i) (mc j) (mc l) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key (mc i) (mc j) (mc k) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key (mc i) (mc j) (mc k) (by ext w; simp only [mem_insert, mem_singleton]; tauto)

/-- The degree of the alternating map on the cyclic shape is at least `binom(⌊(n-1)/2⌋, 2)`. -/
theorem cyc_degree : (((n - 1) / 2).choose 2 : ℤ) ≤ shapeDegree (cyc n) (cyc_config n) h5 altMap (g4 n) := by
  classical
  set o := orient (cyc n) (cyc_config n) h5
  let T : Finset ℕ → Finset V5 := fun P => P.biUnion fun p => {mc (2 * p + 1), mc (2 * p + 2)}
  set Pm := (range ((n - 1) / 2)).powersetCard 2
  have good : ∀ P ∈ Pm, IsFacet (cyc n) (T P) ∧ Surface.Qset o altMap (g4 n) (T P) = 1 := by
    have main : ∀ p q, p < q → q < (n - 1) / 2 → IsFacet (cyc n) (T {p, q}) ∧ Surface.Qset o altMap (g4 n) (T {p, q}) = 1 := by
      intro p q hpq hq
      have e : T {p, q} = {mc (2 * p + 1), mc (2 * p + 2), mc (2 * q + 1), mc (2 * q + 2)} := by
        simp only [T]
        ext w; simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
      have hf : IsFacet (cyc n) {mc (2 * p + 1), mc (2 * p + 2), mc (2 * q + 1), mc (2 * q + 2)} :=
        cyc_facet (n := n) (i := 2 * p + 1) (j := 2 * q + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [e]
      refine ⟨hf, ?_⟩
      rw [value_sorted h5 (by omega) (by omega) (by omega) (by omega) hf]
      exact ite_eq_left ⟨⟨p, rfl⟩, ⟨p + 1, by omega⟩, ⟨q, rfl⟩, ⟨q + 1, by omega⟩⟩
    intro P hP
    obtain ⟨hP1, hP2⟩ := mem_powersetCard.mp hP
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hP2
    have hp := mem_range.mp (hP1 (mem_insert_self _ _))
    have hq := mem_range.mp (hP1 (mem_insert_of_mem (mem_singleton_self _)))
    rcases lt_or_gt_of_ne hpq with h | h
    · exact main p q h hq
    · rw [pair_comm]; exact main q p h hp
  have inj : Set.InjOn T (Pm : Set (Finset ℕ)) := by
    have rec_ : ∀ P : Finset ℕ, ∀ p, p ∈ P ↔ mc (2 * p + 1) ∈ T P := by
      intro P p
      simp only [T, mem_biUnion, mem_insert, mem_singleton, mc_inj.eq_iff]
      constructor
      · intro h; exact ⟨p, h, Or.inl rfl⟩
      · rintro ⟨q, hq, h | h⟩
        · have : p = q := by omega
          rw [this]; exact hq
        · omega
    intro P _ P' _ e
    ext p; rw [rec_ P p, rec_ P' p, e]
  have sub : Pm.image T ⊆ (surf (cyc n) (cyc_config n) h5).facets := by
    intro t ht; obtain ⟨P, hP, rfl⟩ := mem_image.mp ht; exact mem_facets.mpr (good P hP).1
  have nonneg : ∀ t ∈ (surf (cyc n) (cyc_config n) h5).facets, 0 ≤ Surface.Qset o altMap (g4 n) t := by
    intro t ht
    have ht := mem_facets.mp ht
    obtain ⟨a, b, c, d, h1, h2, h3, h4, rfl⟩ := facet_sorted ht
    rw [value_sorted h5 h1 h2 h3 h4 ht]; split_ifs <;> norm_num
  calc (((n - 1) / 2).choose 2 : ℤ) = ∑ P ∈ Pm, (1 : ℤ) := by
        rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_one]
    _ = ∑ P ∈ Pm, Surface.Qset o altMap (g4 n) (T P) := sum_congr rfl fun P hP => (good P hP).2.symm
    _ = ∑ t ∈ Pm.image T, Surface.Qset o altMap (g4 n) t := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun t ht _ => nonneg t ht

end

theorem maxDeg_ge {n : ℕ} (hn : 5 ≤ n) : ((n - 1) / 2).choose 2 ≤ maxDeg n := by
  have h5 : 5 ≤ (cyc n).card := by rw [cyc_card]; exact hn
  have h := cyc_degree h5
  have h1 : (shapeDegree (cyc n) (cyc_config n) h5 altMap (g4 n)).natAbs ≤ maxDeg n :=
    le_csSup (bddAbove_degSizes n) ⟨cyc n, cyc_config n, h5, altMap, g4 n, cyc_card n, cyc_verts h5, cyc_general, rfl⟩
  omega

/-- **The lower bound**: `c* ≥ 1/8`, without any hypothesis. -/
theorem le_cstar : 1 / 8 ≤ cstar := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  obtain ⟨n0, hn0⟩ := exists_nat_gt (1 / ε)
  refine le_limsup_of_frequently_le ?_ ?_
  · refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop (max n0 5)] with n hn
    have h5 : 5 ≤ n := (le_max_right _ _).trans hn
    have h0 : (n0 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast h5
    have h1 : (((n - 1) / 2).choose 2 : ℝ) ≤ maxDeg n := by exact_mod_cast maxDeg_ge h5
    set m := (n - 1) / 2 with hm
    have h2 : (n : ℝ) - 2 ≤ 2 * m := by
      have : n ≤ 2 * m + 2 := by omega
      have : (n : ℝ) ≤ 2 * m + 2 := by exact_mod_cast this
      linarith
    have h3 : ((m.choose 2 : ℕ) : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
    have h4 : ((n : ℝ) - 2) * (n - 4) / 8 ≤ m * (m - 1) / 2 := by nlinarith
    have h6 : 1 < n * ε := by
      have := hn0.trans_le h0
      rwa [div_lt_iff₀ hε] at this
    rw [le_div_iff₀ (by positivity)]
    rw [h3] at h1
    nlinarith
  · exact isBoundedUnder_of ⟨1 / 2, ratio_le⟩

/-- **THE CONDITIONAL THEOREM.**  If the two-groups statement (2C) holds, then `c* = 1/8`. -/
theorem cstar_eq_of_twoC (h : TwoC) : cstar = 1 / 8 := le_antisymm (cstar_le_of_twoC h) le_cstar

/-- The same with (LOW\*). -/
theorem cstar_eq_of_lowstar (h : LOWstar) : cstar = 1 / 8 := cstar_eq_of_twoC (twoC_iff_lowstar.mpr h)

end Shapes
