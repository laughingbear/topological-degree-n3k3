import LeanShapes.Grid2

/-!
# L12, third part: rectangles of flags, averaging, the grid theorem
-/
open Finset TwoPolygons

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-- the flag reached from `f` by `i` moves `H`, then `j` moves `U` -/
noncomputable def P (K : Surface α) (i j : ℕ) (f : Fin 4 → α) : Fin 4 → α := K.U^[j] (K.H^[i] f)

lemma isFlag_P {f : Fin 4 → α} (h : K.IsFlag f) (i j : ℕ) : K.IsFlag (P K i j f) := by
  have h1 : K.IsFlag (K.H^[i] f) := by
    induction i with
    | zero => exact h
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.H
  unfold P
  induction j with
  | zero => exact h1
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.U

lemma P_inj {f g : Fin 4 → α} (hf : K.IsFlag f) (hg : K.IsFlag g) (i j : ℕ) (e : P K i j f = P K i j g) : f = g := by
  have h1 : ∀ i, K.H^[i] f = K.H^[i] g → f = g := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact fun e => ih (H_inj (isFlag_P hf i 0) (isFlag_P hg i 0) e)
  apply h1 i
  unfold P at e
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    exact ih (U_inj (isFlag_P hf i j) (isFlag_P hg i j) e)

/-- `f` is FULL: the whole `m × m` rectangle of flags that starts at `f` is good -/
def Full (K : Surface α) (m : ℕ) (f : Fin 4 → α) : Prop := ∀ i < m, ∀ j < m, K.Good (P K i j f)

section
variable {m : ℕ} {f : Fin 4 → α} (hf : K.IsFlag f) (hF : K.Full m f)
include hf hF

lemma P_succ {i j : ℕ} (hi : i < m) (hj : j ≤ m) : P K (i + 1) j f = K.H (P K i j f) := by
  induction j with
  | zero => exact Function.iterate_succ_apply' _ _ _
  | succ j ih =>
    have h1 : P K (i + 1) (j + 1) f = K.U (P K (i + 1) j f) := Function.iterate_succ_apply' _ _ _
    have h2 : P K i (j + 1) f = K.U (P K i j f) := Function.iterate_succ_apply' _ _ _
    rw [h1, h2, ih (by omega)]
    exact commute (isFlag_P hf i j) (hF i hi j (by omega)).2.2.2

lemma P_first {i j : ℕ} : P K i j f 0 = P K i 0 f 0 ∧ P K i j f 1 = P K i 0 f 1 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have h2 : P K i (j + 1) f = K.U (P K i j f) := Function.iterate_succ_apply' _ _ _
    rw [h2]; exact ih

lemma P_second {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : P K i j f 2 = P K 0 j f 2 ∧ P K i j f 3 = P K 0 j f 3 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih => rw [P_succ hf hF (by omega) hj]; exact ih (by omega)

/-- the claim of section 3: the rectangle is given by two broken lines `x 0, x 1, …` and `b 0, b 1, …` -/
lemma P_coords {i j : ℕ} (hi : i < m) (hj : j < m) : P K i j f 0 = P K i 0 f 0 ∧ P K i j f 1 = P K (i + 1) 0 f 0 ∧
    P K i j f 2 = P K 0 j f 2 ∧ P K i j f 3 = P K 0 (j + 1) f 2 := by
  have a1 := P_first hf hF (i := i) (j := j)
  have a2 := P_second hf hF hi.le hj.le
  refine ⟨a1.1, a1.2.trans ?_, a2.1, a2.2.trans ?_⟩
  · rw [P_succ hf hF hi (Nat.zero_le _)]; rfl
  · have : P K 0 (j + 1) f = K.U (P K 0 j f) := Function.iterate_succ_apply' _ _ _
    rw [this]; rfl

end

section
variable (o : Orient K)

lemma sgn_H {f : Fin 4 → α} (h : K.IsFlag f) :
    o.sgn (K.H f 0) (K.H f 1) (K.H f 2) (K.H f 3) = o.sgn (f 0) (f 1) (f 2) (f 3) := by
  simp only [H_0, H_1, H_2, H_3]
  have := o.flip _ _ _ _ _ (opp_ne h).symm h (opp_facet h)
  rw [o.swap12, this, neg_neg]

lemma sgn_U {f : Fin 4 → α} (h : K.IsFlag f) :
    o.sgn (K.U f 0) (K.U f 1) (K.U f 2) (K.U f 3) = o.sgn (f 0) (f 1) (f 2) (f 3) := by
  simp only [U_0, U_1, U_2, U_3]
  have h' := flagU h
  have := o.flip _ _ _ _ _ (opp_ne h').symm h' (opp_facet h')
  rw [o.swap34, o.swap23, o.swap12, this, neg_neg, neg_neg]
  have e1 := o.swap12 (f 0) (f 2) (f 1) (f 3)
  have e2 := o.swap23 (f 0) (f 1) (f 2) (f 3)
  linarith

lemma sgn_P {f : Fin 4 → α} (h : K.IsFlag f) (i j : ℕ) : o.sgn (P K i j f 0) (P K i j f 1) (P K i j f 2) (P K i j f 3)
    = o.sgn (f 0) (f 1) (f 2) (f 3) := by
  have h1 : ∀ i, o.sgn (P K i 0 f 0) (P K i 0 f 1) (P K i 0 f 2) (P K i 0 f 3) = o.sgn (f 0) (f 1) (f 2) (f 3) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have : P K (i + 1) 0 f = K.H (P K i 0 f) := Function.iterate_succ_apply' _ _ _
      rw [this, sgn_H o (isFlag_P h i 0), ih]
  induction j with
  | zero => exact h1 i
  | succ j ih =>
    have : P K i (j + 1) f = K.U (P K i j f) := Function.iterate_succ_apply' _ _ _
    rw [this, sgn_U o (isFlag_P h i j), ih]

/-- Sections 3 and 4: the sum over one full rectangle is at most `(m² + 20 m + 20)/4`. -/
lemma rectangle {m : ℕ} (hm : 1 ≤ m) {f : Fin 4 → α} (hf : K.IsFlag f) (hF : K.Full m f) (C : α → V4) (z : V4)
    (hR : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → Reg (C a) (C b) (C c) (C d) z) :
    4 * |∑ i ∈ range m, ∑ j ∈ range m, Q o C z (P K i j f)| ≤ (m : ℤ) ^ 2 + 20 * m + 20 := by
  have h1 : ∑ i ∈ range m, ∑ j ∈ range m, Q o C z (P K i j f) = o.sgn (f 0) (f 1) (f 2) (f 3) *
      ∑ i ∈ range m, ∑ j ∈ range m, cov (C (P K i 0 f 0)) (C (P K (i + 1) 0 f 0)) (C (P K 0 j f 2))
        (C (P K 0 (j + 1) f 2)) z := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨e1, e2, e3, e4⟩ := P_coords hf hF (mem_range.mp hi) (mem_range.mp hj)
    rw [Q, sgn_P o hf, e1, e2, e3, e4]
  rw [h1, abs_mul, o.unit _ _ _ _ hf, one_mul]
  refine rect_bound hm (fun i => C (P K i 0 f 0)) (fun j => C (P K 0 j f 2)) z fun i hi j hj => ?_
  obtain ⟨e1, e2, e3, e4⟩ := P_coords hf hF hi hj
  have := hR _ _ _ _ (isFlag_P hf i j)
  rw [e1, e2, e3, e4] at this
  exact this

end

open Classical in
/-- Section 6: good flags that are not full are few. -/
lemma card_good_not_full (m : ℕ) (hm : 1 ≤ m) : (K.flags.filter K.Good).card
    ≤ (K.flags.filter (K.Full m)).card + m ^ 2 * (K.flags.filter K.Step).card := by
  have hsub : ∀ f ∈ (K.flags.filter K.Good).filter (fun f => ¬ K.Full m f), ∃ p : ℕ × ℕ,
      p ∈ range m ×ˢ range m ∧ P K p.1 p.2 f ∈ K.flags.filter K.Step := by
    intro f hf
    obtain ⟨hf, hnF⟩ := mem_filter.mp hf
    obtain ⟨hf, hG⟩ := mem_filter.mp hf
    have hfl := mem_flags.mp hf
    by_cases h : ∃ i, i < m ∧ ¬ K.Good (P K i 0 f)
    · -- the first bad flag in the first row
      have h1 := Nat.find_spec h
      have h2 : ∀ k < Nat.find h, ¬ (k < m ∧ ¬ K.Good (P K k 0 f)) := fun k hk => Nat.find_min h hk
      obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        rw [h0] at h1; exact h1.2 hG
      rw [hi] at h1 h2
      have h3 : K.Good (P K i 0 f) := by
        by_contra h3; exact h2 i (Nat.lt_succ_self i) ⟨by omega, h3⟩
      refine ⟨(i + 1, 0), mem_product.mpr ⟨mem_range.mpr h1.1, mem_range.mpr (by omega)⟩,
        mem_filter.mpr ⟨mem_flags.mpr (isFlag_P hfl _ _), h1.2, Or.inl ?_⟩⟩
      have : P K (i + 1) 0 f = K.H (P K i 0 f) := Function.iterate_succ_apply' _ _ _
      rw [this, H'_H (isFlag_P hfl _ _)]; exact h3
    · push Not at h
      unfold Full at hnF
      push Not at hnF
      obtain ⟨i, hi, hj⟩ := hnF
      have h1 := Nat.find_spec hj
      have h2 : ∀ k < Nat.find hj, ¬ (k < m ∧ ¬ K.Good (P K i k f)) := fun k hk => Nat.find_min hj hk
      obtain ⟨j, hj'⟩ : ∃ j, Nat.find hj = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        rw [h0] at h1; exact h1.2 (h i hi)
      rw [hj'] at h1 h2
      have h3 : K.Good (P K i j f) := by
        by_contra h3; exact h2 j (Nat.lt_succ_self j) ⟨by omega, h3⟩
      refine ⟨(i, j + 1), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr h1.1⟩,
        mem_filter.mpr ⟨mem_flags.mpr (isFlag_P hfl _ _), h1.2, Or.inr ?_⟩⟩
      have : P K i (j + 1) f = K.U (P K i j f) := Function.iterate_succ_apply' _ _ _
      rw [this, U'_U (isFlag_P hfl _ _)]; exact h3
  choose! p hp using hsub
  have h1 : ((K.flags.filter K.Good).filter fun f => ¬ K.Full m f).card
      ≤ ((range m ×ˢ range m) ×ˢ K.flags.filter K.Step).card := by
    refine card_le_card_of_injOn (fun f => (p f, P K (p f).1 (p f).2 f)) (fun f hf => ?_) fun f hf g hg e => ?_
    · exact mem_product.mpr (hp f hf)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e1] at e2
      exact P_inj (mem_flags.mp (mem_filter.mp (mem_filter.mp hf).1).1) (mem_flags.mp (mem_filter.mp (mem_filter.mp hg).1).1) _ _ e2
  rw [card_product, card_product, card_range, ← sq] at h1
  have h2 := card_filter_add_card_filter_not (s := K.flags.filter K.Good) (fun f => K.Full m f)
  have h3 : ((K.flags.filter K.Good).filter fun f => K.Full m f).card ≤ (K.flags.filter (K.Full m)).card :=
    card_le_card fun f hf => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1, (mem_filter.mp hf).2⟩
  omega

open Classical in
/-- Section 5, averaging over the `m²` positions in the rectangles. -/
lemma averaging (o : Orient K) {m : ℕ} (hm : 1 ≤ m) (C : α → V4) (z : V4)
    (hR : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → Reg (C a) (C b) (C c) (C d) z) :
    4 * ((m : ℤ) ^ 2 * |∑ f ∈ K.flags.filter K.Good, Q o C z f|) ≤
      (K.flags.filter (K.Full m)).card * ((m : ℤ) ^ 2 + 20 * m + 20) +
      4 * (m : ℤ) ^ 2 * ((K.flags.filter K.Good).card - (K.flags.filter (K.Full m)).card) := by
  set G := K.flags.filter K.Good
  set Φ := K.flags.filter (K.Full m)
  set SG := ∑ f ∈ G, Q o C z f
  have flag : ∀ f ∈ Φ, K.IsFlag f := fun f hf => mem_flags.mp (mem_filter.mp hf).1
  -- one position
  have one : ∀ i ∈ range m, ∀ j ∈ range m, |SG - ∑ f ∈ Φ, Q o C z (P K i j f)| ≤ G.card - Φ.card := by
    intro i hi j hj
    have inj : Set.InjOn (P K i j) (Φ : Set (Fin 4 → α)) := fun f hf g hg e => P_inj (flag f hf) (flag g hg) i j e
    have sub : Φ.image (P K i j) ⊆ G := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
      exact mem_filter.mpr ⟨mem_flags.mpr (isFlag_P (flag f hf) i j),
        (mem_filter.mp hf).2 i (mem_range.mp hi) j (mem_range.mp hj)⟩
    have h1 : SG - ∑ f ∈ Φ, Q o C z (P K i j f) = ∑ f ∈ G \ Φ.image (P K i j), Q o C z f := by
      rw [← sum_image (f := fun g => Q o C z g) inj, sub_eq_iff_eq_add]; exact (sum_sdiff sub).symm
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f hf => abs_Q_le (mem_flags.mp
      (mem_filter.mp (mem_sdiff.mp hf).1).1)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset sub, card_image_of_injOn inj,
      Nat.cast_sub (by rw [← card_image_of_injOn inj]; exact card_le_card sub)]
  -- all positions
  have h1 : (m : ℤ) ^ 2 * SG - ∑ i ∈ range m, ∑ j ∈ range m, ∑ f ∈ Φ, Q o C z (P K i j f)
      = ∑ i ∈ range m, ∑ j ∈ range m, (SG - ∑ f ∈ Φ, Q o C z (P K i j f)) := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : |(m : ℤ) ^ 2 * SG - ∑ i ∈ range m, ∑ j ∈ range m, ∑ f ∈ Φ, Q o C z (P K i j f)|
      ≤ (m : ℤ) ^ 2 * (G.card - Φ.card) := by
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j hj => one i hi j hj)).trans ?_)
    simp only [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h3 : ∑ i ∈ range m, ∑ j ∈ range m, ∑ f ∈ Φ, Q o C z (P K i j f)
      = ∑ f ∈ Φ, ∑ i ∈ range m, ∑ j ∈ range m, Q o C z (P K i j f) := by
    rw [sum_comm]
    rw [sum_congr rfl fun j _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => sum_comm
  have h4 : 4 * |∑ i ∈ range m, ∑ j ∈ range m, ∑ f ∈ Φ, Q o C z (P K i j f)|
      ≤ Φ.card * ((m : ℤ) ^ 2 + 20 * m + 20) := by
    rw [h3]
    calc _ ≤ 4 * ∑ f ∈ Φ, |∑ i ∈ range m, ∑ j ∈ range m, Q o C z (P K i j f)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ f ∈ Φ, 4 * |∑ i ∈ range m, ∑ j ∈ range m, Q o C z (P K i j f)| := mul_sum _ _ _
      _ ≤ ∑ f ∈ Φ, ((m : ℤ) ^ 2 + 20 * m + 20) := sum_le_sum fun f hf =>
          rectangle o hm (flag f hf) (mem_filter.mp hf).2 C z hR
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  set T := ∑ i ∈ range m, ∑ j ∈ range m, ∑ f ∈ Φ, Q o C z (P K i j f)
  have h5 : (m : ℤ) ^ 2 * |SG| = |(m : ℤ) ^ 2 * SG| := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (m : ℤ) ^ 2 by positivity)]
  have h6 : |(m : ℤ) ^ 2 * SG| ≤ |(m : ℤ) ^ 2 * SG - T| + |T| := by
    have := abs_add_le ((m : ℤ) ^ 2 * SG - T) T
    rwa [sub_add_cancel] at this
  rw [h5]
  linarith

/-- **L12, the grid theorem (Theorem G of P648).**  For every surface with planar links and `E ≤ F + V`, every orientation,
every vertex map `C` into 4-space and every counting point `z` in general position, and every `m ≥ 1`:
`|deg| ≤ F/4 + 6F/m + 9 m² V + 126 m² beta`. -/
theorem grid (hP : K.PlanarLinks) (hE : K.edges.card ≤ K.facets.card + K.verts.card) (o : Orient K) (C : α → V4) (z : V4)
    (hR : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → Reg (C a) (C b) (C c) (C d) z) {m : ℕ} (hm : 1 ≤ m) :
    (|degree o C z| : ℝ) ≤ K.facets.card / 4 + 6 * K.facets.card / m + 9 * (m : ℝ) ^ 2 * K.verts.card
      + 126 * (m : ℝ) ^ 2 * K.non4.card := by
  classical
  have hF0 : (0 : ℝ) ≤ K.facets.card := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ K.verts.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ K.non4.card := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have triv : (|degree o C z| : ℝ) ≤ K.facets.card := by
    have := abs_degree_le (o := o) (C := C) (z := z); exact_mod_cast this
  rcases Nat.lt_or_ge m 9 with h9 | h9
  · -- small `m`: the trivial bound
    have h8 : (m : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp h9
    have : 3 / 4 * (K.facets.card : ℝ) ≤ 6 * K.facets.card / m := by
      rw [le_div_iff₀ hm0]; nlinarith
    have : 0 ≤ 9 * (m : ℝ) ^ 2 * K.verts.card + 126 * (m : ℝ) ^ 2 * K.non4.card := by positivity
    linarith
  have h9' : (9 : ℝ) ≤ m := by exact_mod_cast h9
  -- all counts as real numbers
  have a1 := averaging o hm C z hR
  have a2 := card_good_not_full (K := K) m hm
  have a3 := card_step (K := K)
  have a4 := card_good (K := K)
  have a5 := sum_good_vs_degree o C z
  have a6 := cBad_le hP
  have a7 := c01_le hP hE
  set g := (K.flags.filter K.Good).card
  set φ := (K.flags.filter (K.Full m)).card
  set s := (K.flags.filter K.Step).card
  set SG := ∑ f ∈ K.flags.filter K.Good, Q o C z f
  have hφg : φ ≤ g := card_le_card fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,
    (mem_filter.mp hf).2 0 (by omega) 0 (by omega)⟩
  have b1 : 4 * ((m : ℝ) ^ 2 * |(SG : ℝ)|) ≤ φ * ((m : ℝ) ^ 2 + 20 * m + 20) + 4 * (m : ℝ) ^ 2 * (g - φ) := by
    exact_mod_cast a1
  have b2 : (g : ℝ) ≤ φ + (m : ℝ) ^ 2 * s := by exact_mod_cast a2
  have b3 : (s : ℝ) ≤ 24 * cBad K + 16 * c1 K := by exact_mod_cast a3
  have b4 : (g : ℝ) ≤ 8 * K.facets.card + 16 * c0 K := by exact_mod_cast a4
  have b5 : |8 * (degree o C z : ℝ) - SG| ≤ 8 * cBad K + 16 * c0 K := by exact_mod_cast a5
  have b6 : (cBad K : ℝ) ≤ 12 * K.non4.card := by exact_mod_cast a6
  have b7 : 2 * (c0 K : ℝ) + c1 K ≤ 4 * K.verts.card + 44 * K.non4.card := by exact_mod_cast a7
  have b8 : (φ : ℝ) ≤ g := by exact_mod_cast hφg
  have n0 : (0 : ℝ) ≤ c0 K := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ c1 K := Nat.cast_nonneg _
  have nφ : (0 : ℝ) ≤ φ := Nat.cast_nonneg _
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  -- divide the averaged inequality by `4 m²`
  have k : ((m : ℝ) ^ 2 + 20 * m + 20) / (4 * (m : ℝ) ^ 2) ≤ 1 / 4 + 6 / m := by
    rw [div_add_div _ _ (by norm_num) hm0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hm0 hm0, mul_nonneg (sub_nonneg.mpr h9') (mul_pos hm0 hm0).le]
  have b1' : |(SG : ℝ)| ≤ φ * (1 / 4 + 6 / m) + (g - φ) := by
    have h1 : |(SG : ℝ)| ≤ φ * (((m : ℝ) ^ 2 + 20 * m + 20) / (4 * (m : ℝ) ^ 2)) + (g - φ) := by
      have : φ * (((m : ℝ) ^ 2 + 20 * m + 20) / (4 * (m : ℝ) ^ 2)) + ((g : ℝ) - φ)
          = (φ * ((m : ℝ) ^ 2 + 20 * m + 20) + 4 * (m : ℝ) ^ 2 * (g - φ)) / (4 * (m : ℝ) ^ 2) := by
        field_simp
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans (by gcongr)
  have hb : 1 / 4 + 6 / (m : ℝ) ≤ 1 := by
    have : 6 / (m : ℝ) ≤ 6 / 9 := by gcongr
    linarith
  have hb0 : 0 ≤ 1 / 4 + 6 / (m : ℝ) := by positivity
  have b9 : |(SG : ℝ)| ≤ (8 * K.facets.card) * (1 / 4 + 6 / m) + 16 * c0 K + (m : ℝ) ^ 2 * s := by
    have h1 : φ * (1 / 4 + 6 / (m : ℝ)) ≤ (8 * K.facets.card + 16 * c0 K) * (1 / 4 + 6 / m) := by
      gcongr; exact b8.trans b4
    have h2 : 16 * c0 K * (1 / 4 + 6 / (m : ℝ)) ≤ 16 * c0 K * 1 := by gcongr
    linarith
  have b10 : 8 * |(degree o C z : ℝ)| ≤ |(SG : ℝ)| + (8 * cBad K + 16 * c0 K) := by
    have h1 : |8 * (degree o C z : ℝ)| ≤ |8 * (degree o C z : ℝ) - SG| + |(SG : ℝ)| := by
      have := abs_add_le (8 * (degree o C z : ℝ) - SG) SG
      rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    linarith
  have b11 : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 2 * (64 * K.verts.card + 992 * K.non4.card) := by
    gcongr; linarith
  have h81 : (81 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have e1 : (8 * (K.facets.card : ℝ)) * (1 / 4 + 6 / m) = 2 * K.facets.card + 8 * (6 * K.facets.card / m) := by
    field_simp; ring
  rw [e1] at b9
  have p1 := mul_le_mul_of_nonneg_right h81 hV0
  have p2 := mul_le_mul_of_nonneg_right h81 hB0
  linarith

end Surface
end Shapes
