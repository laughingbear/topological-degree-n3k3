import StraightSph.Fan3

/-!
# P822, sections 2 to 4: the corners and the turning signs (Lemmas 1 and 3)
Labels start at 0 here: `B j`, `C k` are `B_(j+1)`, `C_(k+1)` of the page; `n = m - 1` is the number of cells in a row.
-/
open Finset TwoPolygons

namespace Straight

/-- the numbers of section 2: `M ≥ 1`, `n ≥ 2` cells in a row, `q = 4 (M + n + 1)` -/
structure Par where
  M : ℕ
  n : ℕ
  hM : 1 ≤ M
  hn : 2 ≤ n

namespace Par
variable (S : Par)
noncomputable def q : ℝ := 4 * (S.M + S.n + 1)
/-- `P_(j+1) = R_(j+1)` -/
noncomputable def P (j : ℕ) : ℝ := S.M + j + 1
noncomputable def B (j : ℕ) : V4 := ![1, - S.P j, 0, S.q ^ (2 * j + 1)]
noncomputable def C (k : ℕ) : V4 := ![1, S.P k, S.q ^ (2 * k + 2), 0]
noncomputable def A (i : ℤ) : V4 := ![0, 0, 1, S.q ^ (2 * i)]
noncomputable def p : V4 := ![1, 0, S.q ^ 2, S.q]
/-- the closing corner -/
noncomputable def o : V4 := ![-1, 0, - S.q ^ 2, - S.q]

lemma q16 : 16 ≤ S.q := by
  unfold q
  have h1 : (1 : ℝ) ≤ S.M := by exact_mod_cast S.hM
  have h2 : (2 : ℝ) ≤ S.n := by exact_mod_cast S.hn
  linarith
lemma q0 : 0 < S.q := by linarith [S.q16]
lemma P2 (j : ℕ) : 2 ≤ S.P j := by
  unfold P
  have h1 : (1 : ℝ) ≤ S.M := by exact_mod_cast S.hM
  have h2 : (0 : ℝ) ≤ j := by positivity
  linarith
lemma Pq {j : ℕ} (hj : j ≤ S.n) : S.P j ≤ S.q / 4 := by
  unfold P q
  have : (j : ℝ) ≤ S.n := by exact_mod_cast hj
  linarith
lemma Ps (j : ℕ) : S.P (j + 1) = S.P j + 1 := by unfold P; push_cast; ring
lemma P_lt {j k : ℕ} (h : j < k) : S.P j < S.P k := by
  unfold P; have : (j : ℝ) < k := by exact_mod_cast h
  linarith
end Par

/-! ## Inequalities -/
section ineq
variable {q u x y P R a b c f : ℝ}

lemma q2x (hq : 16 ≤ q) (hx : 0 < x) : 256 * x ≤ q ^ 2 * x := mul_le_mul_of_nonneg_right (by nlinarith) hx.le

lemma big (hq : 16 ≤ q) (hu : u ≤ q / 2) (hx : 0 < x) (h : q * (q ^ 2 * x) ≤ y) : 0 < x - (q ^ 2 * x - x) * u + y := by
  have h1 : (q ^ 2 * x - x) * u ≤ (q ^ 2 * x - x) * (q / 2) := mul_le_mul_of_nonneg_left hu (by linarith [q2x hq hx])
  have h2 : 0 < q ^ 2 * x := by positivity
  nlinarith [mul_pos (by linarith : (0 : ℝ) < q) h2, mul_pos (by linarith : (0 : ℝ) < q) hx]

lemma small (hq : 16 ≤ q) (hu : 4 ≤ u) (hx : 0 < x) (h : y ≤ q * x) : x - (q ^ 2 * x - x) * u + y < 0 := by
  have h1 : (q ^ 2 * x - x) * 4 ≤ (q ^ 2 * x - x) * u := mul_le_mul_of_nonneg_left hu (by linarith [q2x hq hx])
  have h2 : q * x * 16 ≤ q * x * q := mul_le_mul_of_nonneg_left hq (by nlinarith)
  nlinarith

end ineq

namespace Par
variable (S : Par)

/-! ## Determinants -/
lemma det_FA (i : ℤ) (j k : ℕ) : D (S.A i) (S.B j) (S.B (j + 1)) (S.C k) =
    S.q ^ (2 * j + 1) - (S.q ^ 2 * S.q ^ (2 * j + 1) - S.q ^ (2 * j + 1)) * (S.P j + S.P k) + S.q ^ (2 * i) * S.q ^ (2 * k + 2) := by
  have e : S.q ^ (2 * (j + 1) + 1) = S.q ^ 2 * S.q ^ (2 * j + 1) := by ring
  simp [D_eq, A, B, C, Ps, e]; ring

lemma det_GA (i : ℤ) (j k : ℕ) : D (S.A i) (S.B j) (S.C k) (S.C (k + 1)) =
    S.q ^ (2 * i) * S.q ^ (2 * k + 2) - (S.q ^ 2 * (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) - S.q ^ (2 * i) * S.q ^ (2 * k + 2)) * (S.P j + S.P k) + S.q ^ (2 * j + 1) := by
  have e : S.q ^ (2 * (k + 1) + 2) = S.q ^ 2 * S.q ^ (2 * k + 2) := by ring
  simp [D_eq, A, B, C, Ps, e]; ring

lemma ac_eq (i : ℤ) (k : ℕ) : S.q ^ (2 * i) * S.q ^ (2 * k + 2) = S.q ^ (2 * (i + k + 1)) := by
  rw [← zpow_natCast, ← zpow_add₀ S.q0.ne']; congr 1; push_cast; ring
lemma b_eq (j : ℕ) : S.q ^ (2 * j + 1) = S.q ^ (2 * (j : ℤ) + 1) := by rw [← zpow_natCast]; congr 1
lemma q1 : 1 ≤ S.q := by linarith [S.q16]
lemma zle {s t : ℤ} (h : s ≤ t) : S.q ^ s ≤ S.q ^ t := zpow_le_zpow_right₀ S.q1 h
lemma zadd (s t : ℤ) : S.q ^ s * S.q ^ t = S.q ^ (s + t) := (zpow_add₀ S.q0.ne' _ _).symm
lemma z1 : S.q = S.q ^ (1 : ℤ) := (zpow_one _).symm
lemma z2 : S.q ^ 2 = S.q ^ (2 : ℤ) := by norm_cast

variable {j k : ℕ} {i : ℤ}
lemma sum_le (hj : j ≤ S.n) (hk : k ≤ S.n) : S.P j + S.P k ≤ S.q / 2 := by linarith [S.Pq hj, S.Pq hk]
lemma four_le (j k : ℕ) : 4 ≤ S.P j + S.P k := by linarith [S.P2 j, S.P2 k]
lemma zpos (s : ℤ) : 0 < S.q ^ s := zpow_pos S.q0 _

/-- **Lemma 1 (a)**, both halves -/
lemma FA_pos (hj : j ≤ S.n) (hk : k ≤ S.n) (h : (j : ℤ) - k ≤ i - 1) : 0 < D (S.A i) (S.B j) (S.B (j + 1)) (S.C k) := by
  rw [det_FA]
  refine big S.q16 (S.sum_le hj hk) (pow_pos S.q0 _) ?_
  rw [ac_eq, b_eq]; conv_lhs => rw [z2]; enter [1]; rw [z1]
  rw [zadd, zadd]; exact S.zle (by omega)
lemma FA_neg (h : i ≤ (j : ℤ) - k) : D (S.A i) (S.B j) (S.B (j + 1)) (S.C k) < 0 := by
  rw [det_FA]
  refine small S.q16 (S.four_le j k) (pow_pos S.q0 _) ?_
  rw [ac_eq, b_eq]; conv_rhs => enter [1]; rw [z1]
  rw [zadd]; exact S.zle (by omega)
/-- **Lemma 1 (b)**, both halves -/
lemma GA_pos (hj : j ≤ S.n) (hk : k ≤ S.n) (h : i + 2 ≤ (j : ℤ) - k) : 0 < D (S.A i) (S.B j) (S.C k) (S.C (k + 1)) := by
  rw [det_GA]
  refine big S.q16 (S.sum_le hj hk) (by have := S.q0; positivity) ?_
  rw [ac_eq, b_eq]; conv_lhs => rw [z2]; enter [1]; rw [z1]
  rw [zadd, zadd]; exact S.zle (by omega)
lemma GA_neg (h : (j : ℤ) - k ≤ i + 1) : D (S.A i) (S.B j) (S.C k) (S.C (k + 1)) < 0 := by
  rw [det_GA]
  refine small S.q16 (S.four_le j k) (by have := S.q0; positivity) ?_
  rw [ac_eq, b_eq]; conv_rhs => enter [1]; rw [z1]
  rw [zadd]; exact S.zle (by omega)

/-! ## The point `p` (Lemma 3) -/
lemma det_Fp (j k : ℕ) : D S.p (S.B j) (S.B (j + 1)) (S.C k) =
    (S.q ^ 2 * S.q ^ (2 * j + 1) - S.q ^ (2 * j + 1)) * (S.P j * S.q ^ (2 * k + 2) - (S.P j + S.P k) * S.q ^ 2) - (S.q ^ (2 * k + 2) - S.q ^ 2) * S.q ^ (2 * j + 1) + S.q * S.q ^ (2 * k + 2) := by
  have e : S.q ^ (2 * (j + 1) + 1) = S.q ^ 2 * S.q ^ (2 * j + 1) := by ring
  simp [D_eq, p, B, C, Ps, e]; ring
lemma det_Gp (j k : ℕ) : D S.p (S.B j) (S.C k) (S.C (k + 1)) =
    (S.q ^ 2 * S.q ^ (2 * k + 2) - S.q ^ (2 * k + 2)) * (S.P k * S.q ^ (2 * j + 1) - (S.P j + S.P k) * S.q) - (S.q ^ (2 * j + 1) - S.q) * S.q ^ (2 * k + 2) + S.q ^ 2 * S.q ^ (2 * j + 1) := by
  have e : S.q ^ (2 * (k + 1) + 2) = S.q ^ 2 * S.q ^ (2 * k + 2) := by ring
  simp [D_eq, p, B, C, Ps, e]; ring

lemma side_neg {q P x y d : ℝ} (hq : 16 ≤ q) (hP : 2 ≤ P) (hy : 0 < y) (h : y ≤ x) (hd : 0 < d) :
    (q ^ 2 * x - x) * (- P * d) + y * d < 0 := by
  have h1 : 0 < x := lt_of_lt_of_le hy h
  have h2 : x < q ^ 2 * x - x := by linarith [q2x hq h1]
  have h3 : y < (q ^ 2 * x - x) * P := by nlinarith
  nlinarith

lemma Fp_left (j : ℕ) : D S.p (S.B j) (S.B (j + 1)) (S.C 0) < 0 := by
  rw [det_Fp]
  have h : S.q ≤ S.q ^ (2 * j + 1) := le_self_pow₀ S.q1 (by omega)
  have := side_neg S.q16 (S.P2 0) S.q0 h (pow_pos S.q0 2)
  refine lt_of_eq_of_lt ?_ this
  simp only [Nat.mul_zero, Nat.zero_add]; ring
lemma Gp_bot (k : ℕ) : D S.p (S.B 0) (S.C k) (S.C (k + 1)) < 0 := by
  rw [det_Gp]
  have h : S.q ^ 2 ≤ S.q ^ (2 * k + 2) := pow_le_pow_right₀ S.q1 (by omega)
  have := side_neg S.q16 (S.P2 0) (pow_pos S.q0 2) h S.q0
  refine lt_of_eq_of_lt ?_ this
  simp only [Nat.mul_zero, Nat.zero_add]; ring

lemma side_pos {q P R x y c : ℝ} (hq : 16 ≤ q) (hP : 2 ≤ P) (hPR : P + R ≤ q / 2) (hx : 0 < x) (hc : 0 < c) (h : q ^ 2 * c ≤ y) (e : ℝ) (he : 0 < e) :
    0 < (q ^ 2 * x - x) * (P * y - (P + R) * c) - (y - c) * x + e * y := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) h
  have h1 : (P + R) * c ≤ q / 2 * c := mul_le_mul_of_nonneg_right hPR hc.le
  have h2 : q * c * 16 ≤ q ^ 2 * c := by nlinarith [mul_pos (by linarith : 0 < q) hc]
  have h3 : y ≤ P * y - (P + R) * c := by nlinarith
  have h4 : x ≤ q ^ 2 * x - x := by linarith [q2x hq hx]
  have h5 : x * y ≤ (q ^ 2 * x - x) * (P * y - (P + R) * c) := mul_le_mul h4 h3 y0.le (by linarith)
  nlinarith [mul_pos he y0, mul_pos hc hx]

lemma Fp_right (hj : j ≤ S.n) : 0 < D S.p (S.B j) (S.B (j + 1)) (S.C S.n) := by
  rw [det_Fp]
  refine side_pos S.q16 (S.P2 j) (S.sum_le hj le_rfl) (pow_pos S.q0 _) (pow_pos S.q0 _) ?_ _ S.q0
  rw [← pow_add]; exact pow_le_pow_right₀ S.q1 (by have := S.hn; omega)
lemma Gp_top (hk : k ≤ S.n) : 0 < D S.p (S.B S.n) (S.C k) (S.C (k + 1)) := by
  rw [det_Gp, add_comm (S.P S.n)]
  refine side_pos S.q16 (S.P2 k) (S.sum_le hk le_rfl) (pow_pos S.q0 _) S.q0 ?_ _ (pow_pos S.q0 _)
  rw [← pow_succ]; exact pow_le_pow_right₀ S.q1 (by have := S.hn; omega)

/-- the height of `p` seen from `A i` -/
noncomputable def f0 (i : ℤ) : ℝ := S.q - S.q ^ (2 * i) * S.q ^ 2

lemma det_pBC (i : ℤ) (j k : ℕ) : D S.p (S.A i) (S.B j) (S.C k) =
    S.P k * S.q ^ (2 * j + 1) - S.P j * (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) - S.f0 i * (S.P j + S.P k) := by
  simp [D_eq, p, A, B, C, f0]; ring
lemma det_pBB (i : ℤ) (j : ℕ) : D S.p (S.A i) (S.B j) (S.B (j + 1)) =
    S.P j * (S.q ^ 2 * S.q ^ (2 * j + 1)) - (S.P j + 1) * S.q ^ (2 * j + 1) + S.f0 i := by
  have e : S.q ^ (2 * (j + 1) + 1) = S.q ^ 2 * S.q ^ (2 * j + 1) := by ring
  simp [D_eq, p, A, B, f0, Ps, e]; ring
lemma det_pCC (i : ℤ) (k : ℕ) : D S.p (S.A i) (S.C k) (S.C (k + 1)) =
    S.P k * (S.q ^ 2 * (S.q ^ (2 * i) * S.q ^ (2 * k + 2))) - (S.P k + 1) * (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) - S.f0 i := by
  have e : S.q ^ (2 * (k + 1) + 2) = S.q ^ 2 * S.q ^ (2 * k + 2) := by ring
  simp [D_eq, p, A, C, f0, Ps, e]; ring

lemma f0_right (hi : i ≤ -1) : 0 < S.f0 i ∧ S.f0 i ≤ S.q := by
  unfold f0
  have h1 : S.q ^ (2 * i) * S.q ^ 2 ≤ 1 := by
    rw [z2, zadd, ← zpow_zero S.q]; exact S.zle (by omega)
  have h2 : 0 < S.q ^ (2 * i) * S.q ^ 2 := by have := S.q0; positivity
  constructor <;> linarith [S.q16]

/-- right side, lower outer segment -/
lemma right_first (hi : i ≤ -1) (hj : (j : ℤ) = S.n + i) (hjn : j ≤ S.n) : D S.p (S.A i) (S.B j) (S.C S.n) < 0 := by
  rw [det_pBC]
  have e : S.q ^ (2 * i) * S.q ^ (2 * S.n + 2) = S.q * S.q ^ (2 * j + 1) := by
    rw [ac_eq, b_eq]; conv_rhs => enter [1]; rw [z1]
    rw [zadd]; congr 1; omega
  rw [e]
  have b0 := pow_pos S.q0 (2 * j + 1)
  obtain ⟨f1, _⟩ := S.f0_right hi
  have h1 : S.P S.n * S.q ^ (2 * j + 1) ≤ S.q / 4 * S.q ^ (2 * j + 1) := mul_le_mul_of_nonneg_right (S.Pq le_rfl) b0.le
  have h2 : 2 * (S.q * S.q ^ (2 * j + 1)) ≤ S.P j * (S.q * S.q ^ (2 * j + 1)) := mul_le_mul_of_nonneg_right (S.P2 j) (mul_pos S.q0 b0).le
  nlinarith [mul_pos f1 (by linarith [S.four_le j S.n] : 0 < S.P j + S.P S.n), mul_pos S.q0 b0]

/-- right side, upper outer segment -/
lemma right_last (hi : i ≤ -1) (h0 : 0 ≤ (S.n : ℤ) + i) (hj : (S.n : ℤ) + i + 1 ≤ j) (hjn : j ≤ S.n) : 0 < D S.p (S.A i) (S.B j) (S.C S.n) := by
  rw [det_pBC]
  have e : S.q * (S.q ^ (2 * i) * S.q ^ (2 * S.n + 2)) ≤ S.q ^ (2 * j + 1) := by
    rw [ac_eq, b_eq]; conv_lhs => enter [1]; rw [z1]
    rw [zadd]; exact S.zle (by omega)
  have g : S.q ^ 2 ≤ S.q ^ (2 * i) * S.q ^ (2 * S.n + 2) := by rw [ac_eq, z2]; exact S.zle (by omega)
  set y := S.q ^ (2 * i) * S.q ^ (2 * S.n + 2)
  obtain ⟨f1, f2⟩ := S.f0_right hi
  have q16 := S.q16
  have y0 : 0 < y := lt_of_lt_of_le (pow_pos S.q0 2) g
  have h1 : S.P j * y ≤ S.q / 4 * y := mul_le_mul_of_nonneg_right (S.Pq hjn) y0.le
  have h2 : 2 * (S.q * y) ≤ S.P S.n * S.q ^ (2 * j + 1) := by
    calc 2 * (S.q * y) ≤ S.P S.n * (S.q * y) := mul_le_mul_of_nonneg_right (S.P2 _) (mul_pos S.q0 y0).le
      _ ≤ _ := mul_le_mul_of_nonneg_left e (by linarith [S.P2 S.n])
  have h3 : S.f0 i * (S.P j + S.P S.n) ≤ S.q * (S.q / 2) := mul_le_mul f2 (S.sum_le hjn le_rfl) (by linarith [S.four_le j S.n]) S.q0.le
  nlinarith [mul_pos S.q0 y0]

/-- right side, the segments between -/
lemma right_mid (hi : i ≤ -1) (j : ℕ) : 0 < D S.p (S.A i) (S.B j) (S.B (j + 1)) := by
  rw [det_pBB]
  have b0 := pow_pos S.q0 (2 * j + 1)
  obtain ⟨f1, _⟩ := S.f0_right hi
  have h := S.P2 j
  have q16 := S.q16
  have h1 : 16 * 16 * S.q ^ (2 * j + 1) ≤ S.q ^ 2 * S.q ^ (2 * j + 1) := mul_le_mul_of_nonneg_right (by nlinarith) b0.le
  nlinarith [mul_pos (by linarith : 0 < S.P j) b0, mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ S.P j)]

/-- top side: numbers -/
lemma top_num (h0 : 0 ≤ i) (hk : (k : ℤ) = S.n - 1 - i) : S.q ^ (2 * S.n + 1) = S.q * (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) ∧ S.f0 i < 0 ∧ - (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) ≤ S.f0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ac_eq, b_eq]; conv_rhs => enter [1]; rw [z1]
    rw [zadd]; congr 1; omega
  · unfold f0
    have : S.q ^ 2 ≤ S.q ^ (2 * i) * S.q ^ 2 := by rw [z2, zadd]; exact S.zle (by omega)
    nlinarith [S.q16]
  · unfold f0
    have : S.q ^ (2 * i) * S.q ^ 2 ≤ S.q ^ (2 * i) * S.q ^ (2 * k + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.q1 (by omega)) (S.zpos _).le
    linarith [S.q0]

lemma top_first (h0 : 0 ≤ i) (hk : (k : ℤ) = S.n - 1 - i) : 0 < D S.p (S.A i) (S.B S.n) (S.C k) := by
  rw [det_pBC]
  obtain ⟨e, f1, _⟩ := S.top_num h0 hk
  rw [e]
  set y := S.q ^ (2 * i) * S.q ^ (2 * k + 2)
  have y0 : 0 < y := by have := S.q0; positivity
  have h1 : S.P S.n * y ≤ S.q / 4 * y := mul_le_mul_of_nonneg_right (S.Pq le_rfl) y0.le
  have h2 : 2 * (S.q * y) ≤ S.P k * (S.q * y) := mul_le_mul_of_nonneg_right (S.P2 k) (mul_pos S.q0 y0).le
  nlinarith [mul_pos (neg_pos.mpr f1) (by linarith [S.four_le S.n k] : 0 < S.P S.n + S.P k), mul_pos S.q0 y0]

lemma top_last (h0 : 0 ≤ i) (hk : (k : ℤ) = S.n - 1 - i) : D S.p (S.A i) (S.B S.n) (S.C (k + 1)) < 0 := by
  rw [det_pBC]
  obtain ⟨e, _, f2⟩ := S.top_num h0 hk
  have hk1 : k + 1 ≤ S.n := by omega
  have e' : S.q ^ (2 * i) * S.q ^ (2 * (k + 1) + 2) = S.q ^ 2 * (S.q ^ (2 * i) * S.q ^ (2 * k + 2)) := by ring
  rw [e, e']
  set y := S.q ^ (2 * i) * S.q ^ (2 * k + 2)
  have y0 : 0 < y := by have := S.q0; positivity
  have q16 := S.q16
  have h1 : S.P (k + 1) * (S.q * y) ≤ S.q / 4 * (S.q * y) := mul_le_mul_of_nonneg_right (S.Pq hk1) (mul_pos S.q0 y0).le
  have h2 : 2 * (S.q ^ 2 * y) ≤ S.P S.n * (S.q ^ 2 * y) := mul_le_mul_of_nonneg_right (S.P2 _) (by have := S.q0; positivity)
  have h3 : - S.f0 i * (S.P S.n + S.P (k + 1)) ≤ y * (S.q / 2) := mul_le_mul (by linarith) (S.sum_le le_rfl hk1) (by linarith [S.four_le S.n (k + 1)]) y0.le
  have h4 : 16 * (S.q * y) ≤ S.q * (S.q * y) := mul_le_mul_of_nonneg_right q16 (mul_pos S.q0 y0).le
  nlinarith [mul_pos S.q0 y0]

lemma top_mid (h0 : 0 ≤ i) (hk : (k : ℤ) = S.n - 1 - i) : 0 < D S.p (S.A i) (S.C k) (S.C (k + 1)) := by
  rw [det_pCC]
  obtain ⟨_, f1, _⟩ := S.top_num h0 hk
  set y := S.q ^ (2 * i) * S.q ^ (2 * k + 2)
  have y0 : 0 < y := by have := S.q0; positivity
  have h := S.P2 k
  have h1 : 16 * 16 * y ≤ S.q ^ 2 * y := mul_le_mul_of_nonneg_right (by nlinarith [S.q16]) y0.le
  nlinarith [mul_pos (by linarith : 0 < S.P k) y0, mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ S.P k)]

end Par
end Straight
