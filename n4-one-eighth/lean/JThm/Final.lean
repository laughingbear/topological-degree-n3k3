import JThm.Rate

/-!
# Theorem J: from linear functions on `ℝ^5` to two charts, and the final statements
-/
open Finset
namespace Shapes.JThm
open Shapes.Curve
variable {P Q X : Type}

lemma dot_add (u v w : Aff) : dot u (v + w) = dot u v + dot u w := by simp only [dot, Prod.fst_add, Prod.snd_add]; ring
lemma dot_sub (u v w : Aff) : dot u (v - w) = dot u v - dot u w := by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
lemma dot_smul (u : Aff) (c : ℝ) (v : Aff) : dot u (c • v) = c * dot u v := by simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- a linear function on `ℝ^5`, by its values on the axes -/
lemma split5 (y : R5 →ₗ[ℝ] ℝ) (a b : ℝ) (u : Aff) : y (a, b, u) = a * y (1, 0, 0) + b * y (0, 1, 0) + dot (y (0, 0, 1, 0, 0), y (0, 0, 0, 1, 0), y (0, 0, 0, 0, 1)) u := by
  have : ((a, b, u) : R5) = a • (1, 0, 0) + b • (0, 1, 0) + u.1 • (0, 0, 1, 0, 0) + u.2.1 • (0, 0, 0, 1, 0) + u.2.2 • (0, 0, 0, 0, 1) := by
    ext <;> simp
  rw [this]; simp only [map_add, map_smul, smul_eq_mul, dot]; ring

/-- what a member is, in terms of the vector `η` of `ℝ^3` -/
lemma member_eta {K : Conf P Q X} {m : P × Q × X} (h : Member K m) : ∃ η : Aff,
    (∀ i, i ≠ m.1 → dot η (K.p m.1) - K.a2 m.1 * dot η (K.q m.2.1) < dot η (K.p i) - K.a2 i * dot η (K.q m.2.1)) ∧
    (∀ j, j ≠ m.2.1 → dot η (K.q m.2.1) < dot η (K.q j)) ∧
    dot η (K.p m.1) + (K.t m.2.2 - K.a2 m.1) * dot η (K.q m.2.1) - dot η (K.w m.2.2) = 0 ∧
    ∀ y, y ≠ m.2.2 → dot η (K.p m.1) + (K.t y - K.a2 m.1) * dot η (K.q m.2.1) - dot η (K.w y) < 0 := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h
  have sp := split5 y
  replace h1 := (sp 1 (K.a2 m.1) (K.p m.1)).symm.trans h1
  replace h2 := (sp 0 1 (K.q m.2.1)).symm.trans h2
  replace h3 := (sp 1 (K.t m.2.2) (K.w m.2.2)).symm.trans h3
  replace h4 := fun i hi => (h4 i hi).trans_eq (sp 1 (K.a2 i) (K.p i))
  replace h5 := fun j hj => (h5 j hj).trans_eq (sp 0 1 (K.q j))
  replace h6 := fun x hx => (h6 x hx).trans_eq (sp 1 (K.t x) (K.w x))
  refine ⟨(y (0, 0, 1, 0, 0), y (0, 0, 0, 1, 0), y (0, 0, 0, 0, 1)), fun i hi => ?_, fun j hj => ?_, ?_, fun x hx => ?_⟩
  · have := h4 i hi; linear_combination this + h1 + (K.a2 i - K.a2 m.1) * h2
  · have := h5 j hj; linarith
  · linear_combination h1 + (K.t m.2.2 - K.a2 m.1) * h2 - h3
  · have := h6 x hx; linear_combination this + h1 + (K.t x - K.a2 m.1) * h2

/-- the picture of `K` in a chart: `b1` = uphill direction, `s = ±1` -/
def ch (b1 b2 b3 : Aff) (t s : ℝ) (u : Aff) : Aff := (dot b1 u, dot b2 u + t * dot b3 u, s * dot b3 u)

def chart (K : Conf P Q X) (b1 b2 b3 : Aff) (t s : ℝ) : Conf P Q X :=
  ⟨K.a2, fun i => ch b1 b2 b3 t s (K.p i), fun j => ch b1 b2 b3 t s (K.q j), K.t, fun x => ch b1 b2 b3 t s (K.w x)⟩

lemma ev_ch (b1 b2 b3 : Aff) (t s : ℝ) (hs : s * s = 1) (ξ : Aff) {H : ℝ} (hH : H = s * (ξ.2.2 - t * ξ.2.1)) (H0 : H ≠ 0) (u : Aff) :
    dot (ξ.1 • b1 + ξ.2.1 • b2 + ξ.2.2 • b3) u = H * ev (ch b1 b2 b3 t s u) (ξ.1 / H, ξ.2.1 / H) := by
  have e : H * ev (ch b1 b2 b3 t s u) (ξ.1 / H, ξ.2.1 / H) = ξ.1 * dot b1 u + ξ.2.1 * (dot b2 u + t * dot b3 u) + H * s * dot b3 u := by
    simp only [ev, ch]; field_simp
  have e2 : H * s = ξ.2.2 - t * ξ.2.1 := by rw [hH]; linear_combination (ξ.2.2 - t * ξ.2.1) * hs
  rw [e, e2]
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **Theorem J, with a real number `u` such that `n = u^60`** -/
theorem finalU [Fintype P] [Fintype Q] [Fintype X] {K : Conf P Q X} {M : Finset (P × Q × X)} (U : Uphill K) (F : Family K M) {n : ℕ}
    (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) {u : ℝ} (hu : 1 ≤ u) (hn : (n : ℝ) = u ^ 60) : (M.card : ℝ) ≤ 32000 * u ^ 119 := by
  classical
  by_cases one : M.card ≤ 1
  · have a : (M.card : ℝ) ≤ 1 := by exact_mod_cast one
    have := one_le_pow₀ hu (n := 119)
    linarith
  push Not at one
  obtain ⟨m0, hm0⟩ : M.Nonempty := card_pos.mp (by omega)
  haveI : Nonempty Q := ⟨m0.2.1⟩
  obtain ⟨hs, e, he⟩ := U
  have e0 : e ≠ 0 := fun h => by
    have := he m0.1 m0.2.1 m0.2.2
    rw [h] at this; simp [dot] at this
  -- a basis of `ℝ^3` that starts with the uphill direction
  obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (V := Aff) (x := (1, 0, 0)) (y := e) (by simp) e0
  set b2 := T (0, 1, 0) with hb2
  set b3 := T (0, 0, 1) with hb3
  have basis : ∀ η : Aff, ∃ ξ : Aff, η = ξ.1 • e + ξ.2.1 • b2 + ξ.2.2 • b3 := fun η => by
    refine ⟨T.symm η, ?_⟩
    rw [← hT, hb2, hb3, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    have : (T.symm η).1 • ((1, 0, 0) : Aff) + (T.symm η).2.1 • ((0, 1, 0) : Aff) + (T.symm η).2.2 • ((0, 0, 1) : Aff) = T.symm η := by ext <;> simp
    rw [this, T.apply_symm_apply]
  have ex : ∀ m : P × Q × X, ∃ ξ : Aff, m ∈ M → ∃ η : Aff, η = ξ.1 • e + ξ.2.1 • b2 + ξ.2.2 • b3 ∧
      (∀ i, i ≠ m.1 → dot η (K.p m.1) - K.a2 m.1 * dot η (K.q m.2.1) < dot η (K.p i) - K.a2 i * dot η (K.q m.2.1)) ∧
      (∀ j, j ≠ m.2.1 → dot η (K.q m.2.1) < dot η (K.q j)) ∧
      dot η (K.p m.1) + (K.t m.2.2 - K.a2 m.1) * dot η (K.q m.2.1) - dot η (K.w m.2.2) = 0 ∧
      ∀ y, y ≠ m.2.2 → dot η (K.p m.1) + (K.t y - K.a2 m.1) * dot η (K.q m.2.1) - dot η (K.w y) < 0 := fun m => by
    by_cases hm : m ∈ M
    · obtain ⟨η, h⟩ := member_eta (F.1 m hm)
      obtain ⟨ξ, hξ⟩ := basis η
      exact ⟨ξ, fun _ => ⟨η, hξ, h⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose ξ hξ using ex
  -- a chart direction that no member meets
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (M.image fun m => (ξ m).2.2 / (ξ m).2.1)
  have h0 : ∀ m ∈ M, (ξ m).2.2 - t * (ξ m).2.1 ≠ 0 := fun m hm h => by
    by_cases z : (ξ m).2.1 = 0
    · -- the vector is a multiple of the uphill direction
      have z3 : (ξ m).2.2 = 0 := by rw [z] at h; linarith
      obtain ⟨η, hη, a1, a2, a3, a4⟩ := hξ m hm
      rw [z, z3, zero_smul, zero_smul, add_zero, add_zero] at hη
      have dd : ∀ w, dot η w = (ξ m).1 * dot e w := fun w => by rw [hη]; simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have p := he m.1 m.2.1 m.2.2
      rw [dot_sub, dot_add, dot_smul] at p
      have z1 : (ξ m).1 = 0 := by
        rw [dd, dd, dd] at a3
        have : (ξ m).1 * (dot e (K.p m.1) + (K.t m.2.2 - K.a2 m.1) * dot e (K.q m.2.1) - dot e (K.w m.2.2)) = 0 := by linear_combination a3
        exact (mul_eq_zero.mp this).resolve_right p.ne'
      have dz : ∀ w, dot η w = 0 := fun w => by rw [dd, z1, zero_mul]
      -- then all groups have one element
      have : M ⊆ {m} := fun m' _ => by
        rw [mem_singleton]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · by_contra hh; have := a1 _ hh; simp only [dz] at this; linarith
        · by_contra hh; have := a2 _ hh; simp only [dz] at this; linarith
        · by_contra hh; have := a4 _ hh; simp only [dz] at this; linarith
      have := card_le_card this
      rw [card_singleton] at this; omega
    · refine ht (mem_image.mpr ⟨m, hm, ?_⟩)
      field_simp; linarith
  -- the two charts
  have side : ∀ s : ℝ, s * s = 1 → ((M.filter fun m => 0 < s * ((ξ m).2.2 - t * (ξ m).2.1)).card : ℝ) ≤ 16000 * u ^ 119 := fun s ss => by
    refine chartU (K := chart K e b2 b3 t s) (v := fun m => ((ξ m).1 / (s * ((ξ m).2.2 - t * (ξ m).2.1)), (ξ m).2.1 / (s * ((ξ m).2.2 - t * (ξ m).2.1)))) ⟨⟨hs, fun i j x => ?_⟩, fun m hm => ?_, fun m hm m' hm' => ?_⟩ hP hQ hX hu hn
    · have := he i j x
      rw [dot_sub, dot_add, dot_smul] at this
      exact this
    · obtain ⟨hm, H0⟩ := mem_filter.mp hm
      obtain ⟨η, hη, a1, a2, a3, a4⟩ := hξ m hm
      set H := s * ((ξ m).2.2 - t * (ξ m).2.1) with hH
      have E : ∀ w, dot η w = H * ev (ch e b2 b3 t s w) ((ξ m).1 / H, (ξ m).2.1 / H) := fun w => by rw [hη]; exact ev_ch e b2 b3 t s ss (ξ m) hH H0.ne' w
      simp only [E] at a1 a2 a3 a4
      refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, fun y hy => ?_⟩
      · refine lt_of_mul_lt_mul_left ?_ H0.le
        have := a1 i hi
        show H * (ev (ch e b2 b3 t s (K.p m.1)) _ - K.a2 m.1 * ev (ch e b2 b3 t s (K.q m.2.1)) _) < H * (ev (ch e b2 b3 t s (K.p i)) _ - K.a2 i * ev (ch e b2 b3 t s (K.q m.2.1)) _)
        linarith
      · exact lt_of_mul_lt_mul_left (a2 j hj) H0.le
      · refine (mul_eq_zero.mp (?_ : H * _ = 0)).resolve_left H0.ne'
        show H * (ev (ch e b2 b3 t s (K.p m.1)) _ + (K.t m.2.2 - K.a2 m.1) * ev (ch e b2 b3 t s (K.q m.2.1)) _ - ev (ch e b2 b3 t s (K.w m.2.2)) _) = 0
        linear_combination a3
      · refine lt_of_mul_lt_mul_left ?_ H0.le
        have := a4 y hy
        show H * (ev (ch e b2 b3 t s (K.p m.1)) _ + (K.t y - K.a2 m.1) * ev (ch e b2 b3 t s (K.q m.2.1)) _ - ev (ch e b2 b3 t s (K.w y)) _) < H * 0
        linarith
    · exact F.2 m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1
  have cov : M ⊆ (M.filter fun m => 0 < (1 : ℝ) * ((ξ m).2.2 - t * (ξ m).2.1)) ∪ M.filter fun m => 0 < (-1 : ℝ) * ((ξ m).2.2 - t * (ξ m).2.1) := fun m hm => by
    rcases lt_or_gt_of_ne (h0 m hm) with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, by linarith⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, by linarith⟩)
  have c := (Nat.cast_le (α := ℝ)).mpr ((card_le_card cov).trans (card_union_le _ _))
  push_cast at c
  have s1 := side 1 (by norm_num)
  have s2 := side (-1) (by norm_num)
  linarith

/-- the real number `u` -/
lemma root {n : ℕ} (hn : 0 < n) : ∃ u : ℝ, 1 ≤ u ∧ (n : ℝ) = u ^ 60 ∧ (n : ℝ) ^ (2 - 1 / 60 : ℝ) = u ^ 119 ∧ (n : ℝ) ^ (7 / 4 : ℝ) = u ^ 105 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  refine ⟨(n : ℝ) ^ (1 / 60 : ℝ), Real.one_le_rpow n1 (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul n0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul n0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul n0]; norm_num

/-- **THEOREM J of P984**, `C = 32000` -/
theorem theoremJ : TheoremJ := by
  classical
  refine ⟨32000, fun n P Q X _ _ _ K M hP hQ hX U F => ?_⟩
  rcases Nat.eq_zero_or_pos n with e | e
  · have : M = ∅ := by
      by_contra hne
      obtain ⟨m, _⟩ := nonempty_iff_ne_empty.mpr hne
      have := Fintype.card_pos_iff.mpr ⟨m.1⟩
      omega
    rw [this, card_empty, Nat.cast_zero]; positivity
  · obtain ⟨u, u1, u2, u3, _⟩ := root e
    rw [u3]; exact finalU U F hP hQ hX u1 u2

/-- **families sorted by `b`**, `C = 70` -/
theorem sortedJ : SortedJ := by
  classical
  refine ⟨70, fun n P Q X _ _ _ K M v hP hQ hX U hA hD hS => ?_⟩
  rcases M.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  haveI : Nonempty Q := ⟨m.2.1⟩
  have : 0 < n := (Fintype.card_pos_iff.mpr ⟨m.1⟩).trans_le hP
  obtain ⟨u, u1, u2, _, u4⟩ := root this
  rw [u4]; exact sortedU ⟨U, hA, hD⟩ hS hP hQ hX u1 u2
end Shapes.JThm
#print axioms Shapes.JThm.theoremJ
#print axioms Shapes.JThm.sortedJ
