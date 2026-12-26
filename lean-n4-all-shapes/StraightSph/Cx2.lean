import StraightSph.Cx

/-!
# Lemmas 3, 4, 5 of Addendum 52: all tetrahedra turn positively, one vector is covered once, the complex is a straight sphere
-/
open Finset TwoPolygons

namespace Straight
namespace Rule
variable {S : Par} (R : Rule S)

/-- the tetrahedra of `T` -/
lemma mem_T {t : T4} : t ∈ R.T ↔ ∃ j < S.n, ∃ k < S.n, (R.cL j k ∧ t = (S.A (R.st j k), S.B (j + 1), S.B j, S.C k)) ∨ (R.cR j k ∧ t = (S.A (R.st j k), S.B j, S.B (j + 1), S.C (k + 1))) ∨
    (R.cD j k ∧ t = (S.A (R.st j k), S.C k, S.B j, S.C (k + 1))) ∨ (R.cU j k ∧ t = (S.A (R.st j k), S.B (j + 1), S.C k, S.C (k + 1))) := by
  classical
  have e : ∀ (c : Prop) (a : T4), t ∈ (if c then ({a} : Multiset T4) else 0) ↔ c ∧ t = a := fun c a => by split_ifs with h <;> simp [h]
  unfold T
  simp only [Multiset.mem_sum, mem_range, cell, Multiset.mem_add, e]
  constructor
  · rintro ⟨j, hj, k, hk, h⟩; exact ⟨j, hj, k, hk, by tauto⟩
  · rintro ⟨j, hj, k, hk, h⟩; exact ⟨j, hj, k, hk, by tauto⟩

/-- the triangles of `G` -/
lemma mem_G {g : T3} (h : g ∈ R.G) : (∃ j < S.n, g = (S.B (j + 1), S.B j, S.C 0)) ∨ (∃ k < S.n, g = (S.C k, S.B 0, S.C (k + 1))) ∨
    (∃ j < S.n, g = (S.B j, S.B (j + 1), S.C S.n)) ∨ (∃ k < S.n, g = (S.B S.n, S.C k, S.C (k + 1))) ∨
    (∃ j < S.n, R.nr j ∧ (g = (S.A (R.st j (S.n - 1)), S.B j, S.B (j + 1)) ∨ (g = (S.A (R.st j (S.n - 1)), S.B (j + 1), S.C S.n)) ∨
      (¬ R.pv j ∧ g = (S.A (R.st j (S.n - 1)), S.C S.n, S.B j)))) ∨
    (∃ k < S.n, R.nt k ∧ (g = (S.A (R.st (S.n - 1) k), S.C k, S.C (k + 1)) ∨ g = (S.A (R.st (S.n - 1) k), S.C (k + 1), S.B S.n) ∨ g = (S.A (R.st (S.n - 1) k), S.B S.n, S.C k))) := by
  classical
  unfold G at h
  simp only [Multiset.mem_add, Multiset.mem_sum, mem_range, Multiset.mem_singleton] at h
  rcases h with ((⟨j, hj, h⟩ | ⟨k, hk, h⟩) | ⟨j, hj, h⟩) | ⟨k, hk, h⟩
  · exact Or.inl ⟨j, hj, h⟩
  · exact Or.inr (Or.inl ⟨k, hk, h⟩)
  · unfold gR at h
    by_cases c : R.nr j
    · rw [ite_eq_left c] at h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, c, ?_⟩))))
      by_cases a : R.nx j <;> by_cases b : R.pv j <;> simp [a, b] at h ⊢ <;> tauto
    · rw [ite_eq_right c] at h
      exact Or.inr (Or.inr (Or.inl ⟨j, hj, by simpa using h⟩))
  · unfold gT at h
    by_cases c : R.nt k
    · rw [ite_eq_left c] at h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, c, ?_⟩))))
      simpa [or_assoc] using h
    · rw [ite_eq_right c] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, by simpa using h⟩)))

/-- `T` turns positively -/
lemma T_pos {t : T4} (ht : t ∈ R.T) : 0 < t.dt := by
  obtain ⟨j, hj, k, hk, h⟩ := R.mem_T.mp ht
  rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · change 0 < D _ _ _ _
    rw [D_swap23]
    refine neg_pos.mpr (S.FA_neg ?_)
    rcases c with rfl | c
    · simpa using R.h3 j hj
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by rcases k with _ | k; exacts [absurd rfl c, rfl]⟩
      rcases R.h1 j l hj hk with e | ⟨_, e⟩
      · exact absurd e c
      · push_cast; omega
  · change 0 < D _ _ _ _
    refine S.FA_pos hj.le hk ?_
    rcases c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases R.h1 j k hj h1 with e | ⟨e, _⟩
      · exact absurd e h2
      · push_cast; omega
    · unfold nr at h2
      have : k = S.n - 1 := by omega
      subst this; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at h2 ⊢; omega
  · change 0 < D _ _ _ _
    rw [D_swap23]
    refine neg_pos.mpr (S.GA_neg ?_)
    rcases c with rfl | c
    · have := R.h4 k hk; push_cast; omega
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by rcases j with _ | j; exacts [absurd rfl c, rfl]⟩
      rcases R.h2 l k hj hk with e | ⟨e, _⟩
      · exact absurd e c
      · push_cast; omega
  · change 0 < D _ _ _ _
    refine S.GA_pos hj hk.le ?_
    rcases c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases R.h2 j k h1 hk with e | ⟨_, e⟩
      · exact absurd e h2
      · push_cast; omega
    · unfold nt at h2
      have : j = S.n - 1 := by omega
      subst this; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at h2 ⊢; omega

lemma cap_dt (g : T3) : (cap S g).dt = D S.p g.1 g.2.1 g.2.2 := by
  change D S.o g.2.1 g.1 g.2.2 = _
  simp only [D_eq, Par.o, Par.p]; simp; ring

/-- **Lemma 3**: the closing tetrahedra turn positively -/
lemma G_pos {g : T3} (hg : g ∈ R.G) : 0 < (cap S g).dt := by
  have hn := S.hn
  rw [cap_dt]
  rcases R.mem_G hg with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, c, h⟩ | ⟨k, hk, c, h⟩
  · dsimp only; rw [D_swap23]; exact neg_pos.mpr (S.Fp_left j)
  · dsimp only; rw [D_swap23]; exact neg_pos.mpr (S.Gp_bot k)
  · exact S.Fp_right hj.le
  · exact S.Gp_top hk.le
  · have h7 := R.h7 j (S.n - 1) hj (by omega)
    unfold nr at c
    have hi : R.st j (S.n - 1) ≤ -1 := by omega
    rcases h with rfl | rfl | ⟨hp, rfl⟩
    · exact S.right_mid hi j
    · exact S.right_last hi h7 (by push_cast; omega) hj
    · dsimp only; rw [D_swap34]
      refine neg_pos.mpr (S.right_first hi ?_ hj.le)
      by_contra hne
      obtain ⟨h1, h2⟩ := R.h5 j hj (by omega)
      refine hp ⟨h1, ?_, h2⟩
      unfold nr; rw [h2]; push_cast [Nat.cast_sub h1]; omega
  · unfold nt at c
    have h6 := R.h6 k hk
    have e : (k : ℤ) = S.n - 1 - R.st (S.n - 1) k := by omega
    have h0 : 0 ≤ R.st (S.n - 1) k := by omega
    rcases h with rfl | rfl | rfl
    · exact S.top_mid h0 e
    · dsimp only; rw [D_swap34]; exact neg_pos.mpr (S.top_last h0 e)
    · exact S.top_first h0 e

lemma K_pos : ∀ t ∈ R.K, 0 < t.dt := by
  intro t ht
  rcases Multiset.mem_add.mp ht with h | h
  · exact R.T_pos h
  · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp h; exact R.G_pos hg

/-! ## Lemma 4: one vector lies in one cone only -/

lemma cone_nonneg {T : Finset V4} (f : V4 →ₗ[ℝ] ℝ) (h : ∀ x ∈ T, 0 ≤ f x) {v : V4} (hv : v ∈ cone T) : 0 ≤ f v := by
  obtain ⟨c, c0, rfl⟩ := hv
  rw [map_sum]
  exact sum_nonneg fun x hx => by rw [map_smul]; exact mul_nonneg (c0 x) (h x hx)

/-- linear functions with given coefficients -/
noncomputable def lf (a b c d : ℝ) : V4 →ₗ[ℝ] ℝ where
  toFun v := a * v 0 + b * v 1 + c * v 2 + d * v 3
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' r u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
lemma lf_ap (a b c d : ℝ) (v : V4) : lf a b c d v = a * v 0 + b * v 1 + c * v 2 + d * v 3 := rfl

/-- the test vector -/
noncomputable def z0 (S : Par) : V4 := (3 : ℝ) • S.o + S.B 0 + S.C 0 + (1 / S.q ^ 2) • S.C 1

/-- nonnegative on everything but `B 0`, negative at the test vector -/
noncomputable def f1 (S : Par) : V4 →ₗ[ℝ] ℝ := lf (- S.q) (S.q / 2) 0 1
noncomputable def f2 (S : Par) : V4 →ₗ[ℝ] ℝ := lf (- S.q ^ 2) (- (S.q ^ 2 / 2)) 1 0

lemma f1_vals (S : Par) : f1 S S.o = 0 ∧ (∀ i, 0 ≤ f1 S (S.A i)) ∧ (∀ k, 0 ≤ f1 S (S.C k)) ∧ (∀ j, 1 ≤ j → j ≤ S.n → 0 ≤ f1 S (S.B j)) ∧ f1 S (z0 S) < 0 := by
  have q16 := S.q16; have q0 := S.q0
  refine ⟨?_, fun i => ?_, fun k => ?_, fun j h1 h2 => ?_, ?_⟩
  · simp [f1, lf_ap, Par.o]
  · simp [f1, lf_ap, Par.A]; exact (S.zpos _).le
  · simp [f1, lf_ap, Par.C]; nlinarith [S.P2 k]
  · simp only [f1, lf_ap, Par.B]; simp
    have h := S.Pq h2
    have g : S.q ^ 3 ≤ S.q ^ (2 * j + 1) := pow_le_pow_right₀ S.q1 (by omega)
    have g2 : 256 * S.q ≤ S.q ^ 3 := (q2x q16 q0).trans_eq (by ring)
    have g3 : S.q / 2 * S.P j ≤ S.q / 2 * (S.q / 4) := mul_le_mul_of_nonneg_left h (by linarith)
    have g4 : 16 * S.q ^ 2 ≤ S.q ^ 3 := by nlinarith [sq_nonneg S.q]
    nlinarith
  · have e : f1 S (z0 S) = - S.q + (S.q / 2 * S.P 1 - S.q) / S.q ^ 2 := by
      simp only [z0, map_add, map_smul, f1, lf_ap, Par.o, Par.B, Par.C]; simp; field_simp; ring
    rw [e]
    have h := S.Pq (show 1 ≤ S.n by have := S.hn; omega)
    have : (S.q / 2 * S.P 1 - S.q) / S.q ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith

lemma f2_vals (S : Par) : f2 S S.o = 0 ∧ (∀ i, 0 ≤ f2 S (S.A i)) ∧ (∀ j, 0 ≤ f2 S (S.B j)) ∧ (∀ k, 1 ≤ k → k ≤ S.n → 0 ≤ f2 S (S.C k)) ∧ f2 S (z0 S) < 0 := by
  have q16 := S.q16; have q0 := S.q0
  have qq : 0 < S.q ^ 2 := by positivity
  refine ⟨?_, fun i => ?_, fun k => ?_, fun k h1 h2 => ?_, ?_⟩
  · simp [f2, lf_ap, Par.o]
  · simp [f2, lf_ap, Par.A]
  · simp [f2, lf_ap, Par.B]; nlinarith [S.P2 k]
  · simp only [f2, lf_ap, Par.C]; simp
    have h := S.Pq h2
    have g : S.q ^ 4 ≤ S.q ^ (2 * k + 2) := pow_le_pow_right₀ S.q1 (by omega)
    have g3 : S.q ^ 2 / 2 * S.P k ≤ S.q ^ 2 / 2 * (S.q / 4) := mul_le_mul_of_nonneg_left h (by linarith)
    have g4 : 16 * S.q ^ 3 ≤ S.q ^ 4 := by nlinarith [pow_pos q0 3]
    have g5 : 16 * S.q ^ 2 ≤ S.q ^ 3 := by nlinarith [sq_nonneg S.q]
    nlinarith
  · have e : f2 S (z0 S) = - S.q ^ 2 + (S.q ^ 4 - S.q ^ 2 / 2 * S.P 1 - S.q ^ 2) / S.q ^ 2 := by
      simp only [z0, map_add, map_smul, f2, lf_ap, Par.o, Par.B, Par.C]; simp; field_simp; ring
    have e' : (S.q ^ 4 - S.q ^ 2 / 2 * S.P 1 - S.q ^ 2) / S.q ^ 2 = S.q ^ 2 - S.P 1 / 2 - 1 := by field_simp
    rw [e, e']; linarith [S.P2 1]

/-- the tetrahedron that holds the test vector -/
noncomputable def t0 (S : Par) : T4 := cap S (S.C 0, S.B 0, S.C (0 + 1))

lemma t0_pos (S : Par) : 0 < (t0 S).dt := by
  unfold t0; rw [cap_dt]; dsimp only; rw [D_swap23]; exact neg_pos.mpr (S.Gp_bot 0)

lemma t0_cov (S : Par) : (t0 S).Cov (z0 S) := by
  refine ⟨3, 1, 1, 1 / S.q ^ 2, by norm_num, one_pos, one_pos, by have := S.q0; positivity, ?_⟩
  simp only [t0, cap, z0, one_smul]

lemma T_not {t : T4} (ht : t ∈ R.T) : z0 S ∉ cone t.cs := by
  intro h
  have := cone_nonneg (lf 1 0 0 0) (fun x hx => ?_) h
  · have q0 := S.q0; have q16 := S.q16
    have e : lf 1 0 0 0 (z0 S) = -1 + 1 / S.q ^ 2 := by simp [z0, lf_ap, Par.o, Par.B, Par.C]; ring
    have : 1 / S.q ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  · obtain ⟨j, _, k, _, h⟩ := R.mem_T.mp ht
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [T4.cs, mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl <;> simp [lf_ap, Par.A, Par.B, Par.C]

/-- the test vector is not in the cone over a border triangle without `B 0` or without `C 0` -/
lemma cap_not {g : T3} (h : (∀ x ∈ ({g.1, g.2.1, g.2.2} : Finset V4), (∃ i, x = S.A i) ∨ (∃ k, x = S.C k) ∨ ∃ j, 1 ≤ j ∧ j ≤ S.n ∧ x = S.B j) ∨
    (∀ x ∈ ({g.1, g.2.1, g.2.2} : Finset V4), (∃ i, x = S.A i) ∨ (∃ j, x = S.B j) ∨ ∃ k, 1 ≤ k ∧ k ≤ S.n ∧ x = S.C k)) : z0 S ∉ cone (cap S g).cs := by
  intro hc
  have m : ∀ x ∈ (cap S g).cs, x = S.o ∨ x ∈ ({g.1, g.2.1, g.2.2} : Finset V4) := by
    intro x hx; simp only [cap, T4.cs, mem_insert, mem_singleton] at hx ⊢; tauto
  rcases h with h | h
  · obtain ⟨v0, v1, v2, v3, v4⟩ := f1_vals S
    refine absurd (cone_nonneg (f1 S) (fun x hx => ?_) hc) (not_le.mpr v4)
    rcases m x hx with rfl | hx
    · exact v0.ge
    · rcases h x hx with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨j, h1, h2, rfl⟩
      exacts [v1 i, v2 k, v3 j h1 h2]
  · obtain ⟨v0, v1, v2, v3, v4⟩ := f2_vals S
    refine absurd (cone_nonneg (f2 S) (fun x hx => ?_) hc) (not_le.mpr v4)
    rcases m x hx with rfl | hx
    · exact v0.ge
    · rcases h x hx with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨j, h1, h2, rfl⟩
      exacts [v1 i, v2 k, v3 j h1 h2]

/-- the other triangle on the edge `B 0, C 0` lies on the other side -/
lemma left_not (S : Par) : z0 S ∉ cone (cap S (S.B (0 + 1), S.B 0, S.C 0)).cs := by
  have pos : 0 < (cap S (S.B (0 + 1), S.B 0, S.C 0)).dt := by rw [cap_dt]; dsimp only; rw [D_swap23]; exact neg_pos.mpr (S.Fp_left 0)
  rw [mem_cone_iff pos.ne']
  intro h
  have := h (S.B (0 + 1)) (by simp [cap, T4.cs])
  have e := (co_vals pos.ne' (z0 S)).2.2.1
  change co _ (S.B (0 + 1)) _ = D S.o (S.B 0) (z0 S) (S.C 0) / _ at e
  rw [e] at this
  have k : D S.o (S.B 0) (z0 S) (S.C 0) = (1 / S.q ^ 2) * D S.o (S.B 0) (S.C 1) (S.C 0) := by
    simp only [D_eq, z0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have k2 : D S.o (S.B 0) (S.C 1) (S.C 0) < 0 := by
    have := t0_pos S
    change 0 < D S.o (S.B 0) (S.C 0) (S.C 1) at this
    rw [D_swap34]; linarith
  have : 0 < 1 / S.q ^ 2 := by have := S.q0; positivity
  have : D S.o (S.B 0) (z0 S) (S.C 0) < 0 := by rw [k]; exact mul_neg_of_pos_of_neg this k2
  exact absurd (div_neg_of_neg_of_pos this pos) (not_lt.mpr (by assumption))

/-- the complex without the tetrahedron of the test vector -/
noncomputable def rest : Multiset T4 := R.T + (∑ j ∈ range S.n, {(S.B (j + 1), S.B j, S.C 0)} + ∑ k ∈ range (S.n - 1), {(S.C (k + 1), S.B 0, S.C (k + 1 + 1))} +
  ∑ j ∈ range S.n, R.gR j + ∑ k ∈ range S.n, R.gT k : Multiset T3).map (cap S)

lemma K_eq : R.K = t0 S ::ₘ R.rest := by
  have e : ∑ k ∈ range S.n, ({(S.C k, S.B 0, S.C (k + 1))} : Multiset T3) = ∑ k ∈ range (S.n - 1), {(S.C (k + 1), S.B 0, S.C (k + 1 + 1))} + {(S.C 0, S.B 0, S.C (0 + 1))} := by
    conv_lhs => rw [show S.n = S.n - 1 + 1 by have := S.hn; omega]
    rw [sum_range_succ']
  unfold K rest G t0
  rw [e, ← Multiset.singleton_add]
  simp only [Multiset.map_add, Multiset.map_singleton]
  abel

lemma rest_not : ∀ t ∈ R.rest, z0 S ∉ cone t.cs := by
  classical
  intro t ht
  have hn := S.hn
  rcases Multiset.mem_add.mp ht with h | h
  · exact R.T_not h
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp h
  have side : g ∈ (∑ j ∈ range S.n, R.gR j + ∑ k ∈ range S.n, R.gT k : Multiset T3) → z0 S ∉ cone (cap S g).cs := by
    intro hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := Multiset.mem_sum.mp hg
      have hj := mem_range.mp hj
      refine cap_not (Or.inr ?_)
      unfold gR at hg
      have : g = (S.A (R.st j (S.n - 1)), S.B j, S.B (j + 1)) ∨ g = (S.A (R.st j (S.n - 1)), S.B (j + 1), S.C S.n) ∨ g = (S.A (R.st j (S.n - 1)), S.C S.n, S.B j) ∨ g = (S.B j, S.B (j + 1), S.C S.n) := by
        by_cases a : R.nr j <;> by_cases b : R.nx j <;> by_cases c : R.pv j <;> simp [a, b, c] at hg <;> tauto
      have c : ∃ k, 1 ≤ k ∧ k ≤ S.n ∧ S.C S.n = S.C k := ⟨S.n, by omega, le_rfl, rfl⟩
      rcases this with rfl | rfl | rfl | rfl <;> intro x hx <;> simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr c)
    · obtain ⟨k, hk, hg⟩ := Multiset.mem_sum.mp hg
      refine cap_not (Or.inl ?_)
      unfold gT at hg
      have : g = (S.A (R.st (S.n - 1) k), S.C k, S.C (k + 1)) ∨ g = (S.A (R.st (S.n - 1) k), S.C (k + 1), S.B S.n) ∨ g = (S.A (R.st (S.n - 1) k), S.B S.n, S.C k) ∨ g = (S.B S.n, S.C k, S.C (k + 1)) := by
        by_cases a : R.nt k <;> simp [a] at hg <;> tauto
      have c : ∃ j, 1 ≤ j ∧ j ≤ S.n ∧ S.B S.n = S.B j := ⟨S.n, by omega, le_rfl, rfl⟩
      rcases this with rfl | rfl | rfl | rfl <;> intro x hx <;> simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr c)
  rcases Multiset.mem_add.mp hg with hg | hg
  · rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_add.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := Multiset.mem_sum.mp hg
        have hj := mem_range.mp hj
        rw [Multiset.mem_singleton] at hg; subst hg
        rcases j with _ | j
        · exact left_not S
        · refine cap_not (Or.inl ?_)
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [Or.inr (Or.inr ⟨_, by omega, by omega, rfl⟩), Or.inr (Or.inr ⟨_, by omega, by omega, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩)]
      · obtain ⟨k, hk, hg⟩ := Multiset.mem_sum.mp hg
        have hk := mem_range.mp hk
        rw [Multiset.mem_singleton] at hg; subst hg
        refine cap_not (Or.inr ?_)
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [Or.inr (Or.inr ⟨_, by omega, by omega, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, by omega, by omega, rfl⟩)]
    · exact side (Multiset.mem_add.mpr (Or.inl hg))
  · exact side (Multiset.mem_add.mpr (Or.inr hg))

open Classical in
/-- the tetrahedra as sets of corners -/
noncomputable def cx : Finset (Finset V4) := R.K.toFinset.image T4.cs

/-- **Lemmas 4 and 5: the complex is a straight sphere** -/
theorem straight : StraightSphere R.cx :=
  fan_of_closed R.closed R.K_pos R.K_eq (t0_cov S) R.rest_not

end Rule
end Straight
#print axioms Straight.Rule.straight
