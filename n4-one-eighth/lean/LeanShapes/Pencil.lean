import LeanShapes.Rect

/-!
# Second task (`c* ≤ 1/6`), part 1: sign counts for linear relations
A vector `u` has the representations `u = Σ (c j - s δ j) p j`, `s` real, when `Σ δ j p j = 0`.  The signed number of
representations with one coefficient zero and all others positive depends only on the signs of `δ`.
* four vectors modulo a fifth one: `tri4`; * five vectors in 4-space: `five`.
-/
open Finset TwoPolygons

namespace Shapes

section pencil
variable {ι : Type*} [Fintype ι]

/-- omitting `i` leaves only positive coefficients -/
def PC (δ c : ι → ℝ) (i : ι) : Prop := ∀ j, j ≠ i → 0 < c j - c i / δ i * δ j

lemma PC_neg (δ c : ι → ℝ) (i : ι) : PC (fun k => - δ k) c i ↔ PC δ c i := by
  unfold PC; simp only [div_neg, neg_mul_neg]

lemma PC_iff {δ c : ι → ℝ} (hδ : ∀ i, δ i ≠ 0) (i : ι) :
    PC δ c i ↔ ∀ j, j ≠ i → 0 < (c j / δ j - c i / δ i) * δ j := by
  have : ∀ j, (c j / δ j - c i / δ i) * δ j = c j - c i / δ i * δ j := fun j => by
    rw [sub_mul, div_mul_cancel₀ _ (hδ j)]
  simp only [PC, this]

lemma pc_unique {δ c : ι → ℝ} (hδ : ∀ i, δ i ≠ 0) {i k : ι} (hi : 0 < δ i) (hk : 0 < δ k)
    (h1 : PC δ c i) (h2 : PC δ c k) : i = k := by
  by_contra hne
  have a := (PC_iff hδ i).mp h1 k (Ne.symm hne)
  have b := (PC_iff hδ k).mp h2 i hne
  have a := (mul_pos_iff_of_pos_right hk).mp a
  have b := (mul_pos_iff_of_pos_right hi).mp b
  linarith

lemma pc_exists [Nonempty ι] {δ c : ι → ℝ} (hδ : ∀ i, δ i ≠ 0) (hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0)
    (h : ∀ i, 0 < δ i) : ∃ i, 0 < δ i ∧ PC δ c i := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => c i / δ i) univ_nonempty
  refine ⟨i, h i, fun j hj => lt_of_le_of_ne ?_ (hne i j hj).symm⟩
  have := mul_le_mul_of_nonneg_right (hi j (mem_univ _)) (h j).le
  rw [div_mul_cancel₀ _ (hδ j)] at this
  linarith

lemma pc_switch {δ c : ι → ℝ} (hδ : ∀ i, δ i ≠ 0) (hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0)
    (hN : ∃ k, δ k < 0) (h : ∃ i, 0 < δ i ∧ PC δ c i) : ∃ k, δ k < 0 ∧ PC δ c k := by
  classical
  obtain ⟨i, hi, hc⟩ := h
  obtain ⟨k0, hk0⟩ := hN
  obtain ⟨k, hk, hmax⟩ := exists_max_image (univ.filter fun k => δ k < 0) (fun i => c i / δ i)
    ⟨k0, mem_filter.mpr ⟨mem_univ _, hk0⟩⟩
  have hk := (mem_filter.mp hk).2
  refine ⟨k, hk, fun j hj => ?_⟩
  have hci := (PC_iff hδ i).mp hc
  have hik : c k / δ k < c i / δ i := by
    have := hci k (fun e => by rw [e] at hk; linarith)
    have := neg_of_mul_pos_left this hk.le
    linarith
  have e : c j - c k / δ k * δ j = (c j / δ j - c k / δ k) * δ j := by rw [sub_mul, div_mul_cancel₀ _ (hδ j)]
  rcases lt_or_gt_of_ne (hδ j) with h | h
  · refine lt_of_le_of_ne ?_ (hne k j hj).symm
    rw [e]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmax j (mem_filter.mpr ⟨mem_univ _, h⟩))) h.le
  · rw [e]
    refine mul_pos ?_ h
    by_cases hji : j = i
    · rw [hji]; linarith
    · have := (mul_pos_iff_of_pos_right h).mp (hci j hji)
      linarith

open Classical in
/-- `1` if all `δ i > 0`, `-1` if all `δ i < 0`, else `0` -/
noncomputable def kap (δ : ι → ℝ) : ℤ := (if ∀ i, 0 < δ i then 1 else 0) - (if ∀ i, δ i < 0 then 1 else 0)

open Classical in
/-- **The pencil count.** -/
lemma pencil_count [Nonempty ι] {δ c : ι → ℝ} (hδ : ∀ i, δ i ≠ 0) (hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0) :
    ∑ i, (SignType.sign (δ i) : ℤ) * (if PC δ c i then 1 else 0)
      = kap δ := by
  unfold kap
  have hδ' : ∀ i, - δ i ≠ 0 := fun i => neg_ne_zero.mpr (hδ i)
  have hne' : ∀ i j, j ≠ i → c j - c i / (- δ i) * (- δ j) ≠ 0 := fun i j h => by
    rw [div_neg, neg_mul_neg]; exact hne i j h
  have h1 : ∑ i, (SignType.sign (δ i) : ℤ) * (if PC δ c i then 1 else 0)
      = ((univ.filter fun i => 0 < δ i ∧ PC δ c i).card : ℤ) - (univ.filter fun i => δ i < 0 ∧ PC δ c i).card := by
    rw [card_filter, card_filter]; push_cast; rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_gt_of_ne (hδ i) with h | h
    · rw [sign_neg h]; by_cases p : PC δ c i <;> simp [p, h, not_lt.mpr h.le]
    · rw [sign_pos h]; by_cases p : PC δ c i <;> simp [p, h, not_lt.mpr h.le]
  have p1 : (univ.filter fun i => 0 < δ i ∧ PC δ c i).card = if ∃ i, 0 < δ i ∧ PC δ c i then 1 else 0 := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      rw [card_eq_one]; refine ⟨i, ?_⟩
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hk => pc_unique hδ hk.1 hi.1 hk.2 hi.2, fun e => e ▸ hi⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; exact fun i _ hi => h ⟨i, hi⟩
  have p2 : (univ.filter fun i => δ i < 0 ∧ PC δ c i).card = if ∃ i, δ i < 0 ∧ PC δ c i then 1 else 0 := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      rw [card_eq_one]; refine ⟨i, ?_⟩
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hk => pc_unique hδ' (neg_pos.mpr hk.1) (neg_pos.mpr hi.1) ((PC_neg δ c k).mpr hk.2) ((PC_neg δ c i).mpr hi.2),
        fun e => e ▸ hi⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; exact fun i _ hi => h ⟨i, hi⟩
  rw [h1, p1, p2]
  by_cases a : ∃ k, δ k < 0
  · by_cases b : ∃ k, 0 < δ k
    · have e : (∃ i, 0 < δ i ∧ PC δ c i) ↔ ∃ i, δ i < 0 ∧ PC δ c i := by
        refine ⟨pc_switch hδ hne a, fun ⟨i, h1, h2⟩ => ?_⟩
        obtain ⟨k, hk⟩ := b
        obtain ⟨j, h3, h4⟩ := pc_switch hδ' hne' ⟨k, neg_neg_iff_pos.mpr hk⟩ ⟨i, neg_pos.mpr h1, (PC_neg δ c i).mpr h2⟩
        exact ⟨j, neg_neg_iff_pos.mp h3, (PC_neg δ c j).mp h4⟩
      have n1 : ¬ ∀ i, 0 < δ i := fun h => by obtain ⟨k, hk⟩ := a; linarith [h k]
      have n2 : ¬ ∀ i, δ i < 0 := fun h => by obtain ⟨k, hk⟩ := b; linarith [h k]
      simp only [e, n1, n2, ite_false]; ring
    · have hn : ∀ i, δ i < 0 := fun i => lt_of_le_of_ne (not_lt.mp fun h => b ⟨i, h⟩) (hδ i)
      obtain ⟨i, h2, h3⟩ := pc_exists hδ' hne' fun i => neg_pos.mpr (hn i)
      have e1 : ∃ i, δ i < 0 ∧ PC δ c i := ⟨i, neg_pos.mp h2, (PC_neg δ c i).mp h3⟩
      have e2 : ¬ ∃ i, 0 < δ i ∧ PC δ c i := fun ⟨i, h, _⟩ => b ⟨i, h⟩
      have n1 : ¬ ∀ i, 0 < δ i := fun h => b ⟨i, h i⟩
      have hn' : (∀ i, δ i < 0) ↔ True := iff_true_intro hn
      simp only [e1, e2, n1, hn', ite_true, ite_false]; norm_num
  · have hn : ∀ i, 0 < δ i := fun i => lt_of_le_of_ne (not_lt.mp fun h => a ⟨i, h⟩) (hδ i).symm
    obtain ⟨i, h2⟩ := pc_exists hδ hne hn
    have e1 : ∃ i, 0 < δ i ∧ PC δ c i := ⟨i, h2⟩
    have e2 : ¬ ∃ i, δ i < 0 ∧ PC δ c i := fun ⟨i, h, _⟩ => a ⟨i, h⟩
    have n1 : ¬ ∀ i, δ i < 0 := fun h => a ⟨i, h i⟩
    have hn' : (∀ i, 0 < δ i) ↔ True := iff_true_intro hn
    simp only [e1, e2, n1, hn', ite_true, ite_false]; norm_num

end pencil

/-! ## Coefficients are determinants -/

section
variable {v a b c u : V4} {ω α β γ : ℝ} (h : u = ω • v + α • a + β • b + γ • c)
include h
lemma coef0 : D u a b c = ω * D v a b c := by
  rw [h]; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma coef1 : D v u b c = α * D v a b c := by
  rw [h]; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma coef2 : D v a u c = β * D v a b c := by
  rw [h]; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma coef3 : D v a b u = γ * D v a b c := by
  rw [h]; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
end

/-- `u` lies in the cone of `a, b, c` modulo `v` -/
def Cov3 (v a b c u : V4) : Prop := ∃ ω α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ u = ω • v + α • a + β • b + γ • c

lemma cov3_iff {v a b c u : V4} {ω α β γ : ℝ} (h0 : D v a b c ≠ 0) (h : u = ω • v + α • a + β • b + γ • c) :
    Cov3 v a b c u ↔ 0 < α ∧ 0 < β ∧ 0 < γ := by
  constructor
  · rintro ⟨ω', α', β', γ', h1, h2, h3, h'⟩
    have e1 := mul_right_cancel₀ h0 ((coef1 h).symm.trans (coef1 h'))
    have e2 := mul_right_cancel₀ h0 ((coef2 h).symm.trans (coef2 h'))
    have e3 := mul_right_cancel₀ h0 ((coef3 h).symm.trans (coef3 h'))
    rw [e1, e2, e3]; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨ω, α, β, γ, h1, h2, h3, h⟩

lemma covers_iff' {v a b c u : V4} {ω α β γ : ℝ} (h0 : D v a b c ≠ 0) (h : u = ω • v + α • a + β • b + γ • c) :
    Covers v a b c u ↔ 0 < ω ∧ 0 < α ∧ 0 < β ∧ 0 < γ := by
  constructor
  · rintro ⟨ω', α', β', γ', h4, h1, h2, h3, h'⟩
    have e0 := mul_right_cancel₀ h0 ((coef0 h).symm.trans (coef0 h'))
    have e1 := mul_right_cancel₀ h0 ((coef1 h).symm.trans (coef1 h'))
    have e2 := mul_right_cancel₀ h0 ((coef2 h).symm.trans (coef2 h'))
    have e3 := mul_right_cancel₀ h0 ((coef3 h).symm.trans (coef3 h'))
    rw [e0, e1, e2, e3]; exact ⟨h4, h1, h2, h3⟩
  · rintro ⟨h4, h1, h2, h3⟩; exact ⟨ω, α, β, γ, h4, h1, h2, h3, h⟩

lemma exists_coef {v a b c : V4} (h0 : D v a b c ≠ 0) (u : V4) : ∃ ω α β γ : ℝ, u = ω • v + α • a + β • b + γ • c := by
  refine ⟨D u a b c / D v a b c, D v u b c / D v a b c, D v a u c / D v a b c, D v a b u / D v a b c, ?_⟩
  have k := congrArg (fun x => (D v a b c)⁻¹ • x) (cramer v a b c u)
  simp only [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_add] at k
  simpa only [div_eq_inv_mul] using k

open Classical in
/-- signed indicator of the cone of `a, b, c` modulo `v` -/
noncomputable def phi (v a b c u : V4) : ℤ := (SignType.sign (D v a b c) : ℤ) * if Cov3 v a b c u then 1 else 0

lemma sgn_neg (r : ℝ) : (SignType.sign (-r) : ℤ) = - (SignType.sign r : ℤ) := by
  rw [Left.sign_neg]; exact SignType.coe_neg _

lemma sgn_cases {r : ℝ} (h : r ≠ 0) : (0 < r ∧ (SignType.sign r : ℤ) = 1) ∨ (r < 0 ∧ (SignType.sign r : ℤ) = -1) := by
  rcases lt_or_gt_of_ne h with h | h
  · right; rw [sign_neg h]; exact ⟨h, rfl⟩
  · left; rw [sign_pos h]; exact ⟨h, rfl⟩

/-- **Four vectors modulo `v`.**  The signed number of triangles of `f0 f1 f2 f3` whose cone modulo `v` contains `u` is
`1` if all four boundary signs are `+`, `-1` if all are `-`, and `0` otherwise.  Stated as the inequality
`c ≤ (a-1)/3` (`a` = number of positive triangles) for both orientations `s = ±1`. -/
lemma tri4 {v f0 f1 f2 f3 u : V4} (h : D f0 f1 f2 f3 ≠ 0) (h0 : D v f1 f2 f3 ≠ 0) (h1 : D v f0 f2 f3 ≠ 0)
    (h2 : D v f0 f1 f3 ≠ 0) (h3 : D v f0 f1 f2 ≠ 0) (k01 : D v u f0 f1 ≠ 0) (k02 : D v u f0 f2 ≠ 0)
    (k03 : D v u f0 f3 ≠ 0) (k12 : D v u f1 f2 ≠ 0) (k13 : D v u f1 f3 ≠ 0) (k23 : D v u f2 f3 ≠ 0)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    6 * (s * (phi v f1 f2 f3 u - phi v f0 f2 f3 u + phi v f0 f1 f3 u - phi v f0 f1 f2 u)) ≤
      2 + s * ((SignType.sign (D v f1 f2 f3) : ℤ) - (SignType.sign (D v f0 f2 f3) : ℤ)
        + (SignType.sign (D v f0 f1 f3) : ℤ) - (SignType.sign (D v f0 f1 f2) : ℤ)) := by
  classical
  obtain ⟨c0, c1, c2, c3, hu⟩ := exists_coef h u
  set δ : Fin 4 → ℝ := ![D v f1 f2 f3, - D v f0 f2 f3, D v f0 f1 f3, - D v f0 f1 f2] with hδ
  set c : Fin 4 → ℝ := ![c0, c1, c2, c3] with hc
  have rel : D f0 f1 f2 f3 • v = D v f1 f2 f3 • f0 + (- D v f0 f2 f3) • f1 + D v f0 f1 f3 • f2 + (- D v f0 f1 f2) • f3 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  have d0 : δ 0 ≠ 0 := h0
  have d1 : δ 1 ≠ 0 := neg_ne_zero.mpr h1
  have d2 : δ 2 ≠ 0 := h2
  have d3 : δ 3 ≠ 0 := neg_ne_zero.mpr h3
  -- the four representations of `u`
  have rep : ∀ μ : ℝ, u = (μ * D f0 f1 f2 f3) • v + (c 0 - μ * δ 0) • f0 + (c 1 - μ * δ 1) • f1 + (c 2 - μ * δ 2) • f2
      + (c 3 - μ * δ 3) • f3 := by
    intro μ
    have e : (μ * D f0 f1 f2 f3) • v = μ • (D f0 f1 f2 f3 • v) := by rw [smul_smul]
    rw [e, rel, hu]
    change _ = _ + (c0 - μ * D v f1 f2 f3) • f0 + (c1 - μ * (- D v f0 f2 f3)) • f1 + (c2 - μ * D v f0 f1 f3) • f2
      + (c3 - μ * (- D v f0 f1 f2)) • f3
    module
  have z : ∀ i, δ i ≠ 0 → c i - c i / δ i * δ i = 0 := fun i hi => by rw [div_mul_cancel₀ _ hi, sub_self]
  have r0 := rep (c 0 / δ 0)
  have r1 := rep (c 1 / δ 1)
  have r2 := rep (c 2 / δ 2)
  have r3 := rep (c 3 / δ 3)
  rw [z 0 d0, zero_smul, add_zero] at r0
  rw [z 1 d1, zero_smul, add_zero] at r1
  rw [z 2 d2, zero_smul, add_zero] at r2
  rw [z 3 d3, zero_smul, add_zero] at r3
  have sw : ∀ a b, D v u a b ≠ 0 → D v a u b ≠ 0 ∧ D v a b u ≠ 0 ∧ D v b u a ≠ 0 := by
    intro a b hh
    refine ⟨?_, ?_, ?_⟩
    · rw [show D v a u b = - D v u a b by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
    · rw [show D v a b u = D v u a b by simp only [D_eq]; ring]; exact hh
    · rw [show D v b u a = D v u a b by simp only [D_eq]; ring]; exact hh
  have L : ∀ {x y w : ℝ}, x ≠ 0 → x = y * w → y ≠ 0 := fun hx e hy => hx (by rw [e, hy, zero_mul])
  have hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact L k23 (coef1 r0)
    · exact L (sw _ _ k13).1 (coef2 r0)
    · exact L (sw _ _ k12).2.1 (coef3 r0)
    · exact L k23 (coef1 r1)
    · exact L (sw _ _ k03).1 (coef2 r1)
    · exact L (sw _ _ k02).2.1 (coef3 r1)
    · exact L k13 (coef1 r2)
    · exact L (sw _ _ k03).1 (coef2 r2)
    · exact L (sw _ _ k01).2.1 (coef3 r2)
    · exact L k12 (coef1 r3)
    · exact L (sw _ _ k02).1 (coef2 r3)
    · exact L (sw _ _ k01).2.1 (coef3 r3)
  have hδ0 : ∀ i, δ i ≠ 0 := by intro i; fin_cases i; exacts [d0, d1, d2, d3]
  have key := pencil_count hδ0 hne
  have q0 : PC δ c 0 ↔ Cov3 v f1 f2 f3 u := by
    rw [cov3_iff h0 r0]; simp [PC, Fin.forall_fin_succ]
  have q1 : PC δ c 1 ↔ Cov3 v f0 f2 f3 u := by
    rw [cov3_iff h1 r1]; simp [PC, Fin.forall_fin_succ]
  have q2 : PC δ c 2 ↔ Cov3 v f0 f1 f3 u := by
    rw [cov3_iff h2 r2]; simp [PC, Fin.forall_fin_succ]
  have q3 : PC δ c 3 ↔ Cov3 v f0 f1 f2 u := by
    rw [cov3_iff h3 r3]; simp [PC, Fin.forall_fin_succ]
  rw [Fin.sum_univ_four] at key
  simp only [q0, q1, q2, q3] at key
  have s1 : (SignType.sign (δ 1) : ℤ) = - (SignType.sign (D v f0 f2 f3) : ℤ) := sgn_neg _
  have s3 : (SignType.sign (δ 3) : ℤ) = - (SignType.sign (D v f0 f1 f2) : ℤ) := sgn_neg _
  have e : phi v f1 f2 f3 u - phi v f0 f2 f3 u + phi v f0 f1 f3 u - phi v f0 f1 f2 u = kap δ := by
    rw [← key, s1, s3]
    change _ = (SignType.sign (D v f1 f2 f3) : ℤ) * _ + _ + (SignType.sign (D v f0 f1 f3) : ℤ) * _ + _
    unfold phi; ring
  have ek : kap δ = (if 0 < δ 0 ∧ 0 < δ 1 ∧ 0 < δ 2 ∧ 0 < δ 3 then 1 else 0)
      - (if δ 0 < 0 ∧ δ 1 < 0 ∧ δ 2 < 0 ∧ δ 3 < 0 then 1 else 0) := by
    have f1' : (∀ i, 0 < δ i) ↔ 0 < δ 0 ∧ 0 < δ 1 ∧ 0 < δ 2 ∧ 0 < δ 3 := by simp [Fin.forall_fin_succ]
    have f2' : (∀ i, δ i < 0) ↔ δ 0 < 0 ∧ δ 1 < 0 ∧ δ 2 < 0 ∧ δ 3 < 0 := by simp [Fin.forall_fin_succ]
    unfold kap; simp only [f1', f2']
  rw [e, ek]
  have g0 : (SignType.sign (δ 0) : ℤ) = (SignType.sign (D v f1 f2 f3) : ℤ) := rfl
  have g2 : (SignType.sign (δ 2) : ℤ) = (SignType.sign (D v f0 f1 f3) : ℤ) := rfl
  have t : (SignType.sign (D v f1 f2 f3) : ℤ) - (SignType.sign (D v f0 f2 f3) : ℤ)
        + (SignType.sign (D v f0 f1 f3) : ℤ) - (SignType.sign (D v f0 f1 f2) : ℤ)
      = (SignType.sign (δ 0) : ℤ) + (SignType.sign (δ 1) : ℤ) + (SignType.sign (δ 2) : ℤ) + (SignType.sign (δ 3) : ℤ) := by
    rw [g0, g2, s1, s3]; ring
  rw [t]
  rcases sgn_cases d0 with ⟨x0, y0⟩ | ⟨x0, y0⟩ <;> rcases sgn_cases d1 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
    rcases sgn_cases d2 with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;> rcases sgn_cases d3 with ⟨x3, y3⟩ | ⟨x3, y3⟩ <;>
    rcases hs with rfl | rfl <;>
    simp only [y0, y1, y2, y3, x0, x1, x2, x3, not_lt.mpr x0.le, not_lt.mpr x1.le, not_lt.mpr x2.le, not_lt.mpr x3.le,
      true_and, and_true, false_and, and_false, ite_true, ite_false] <;> norm_num

/-- **Five vectors in 4-space.**  The covering number of `u` by `p0 p1 p2 p3` is the sum of the covering numbers of the
four tetrahedra in which one corner is replaced by `x`, up to a number that does not depend on `u`. -/
lemma five {p0 p1 p2 p3 x : V4} (h : D p0 p1 p2 p3 ≠ 0) (h0 : D x p1 p2 p3 ≠ 0) (h1 : D x p0 p2 p3 ≠ 0)
    (h2 : D x p0 p1 p3 ≠ 0) (h3 : D x p0 p1 p2 ≠ 0) : ∃ κ : ℤ, ∀ u : V4,
    D u p1 p2 p3 ≠ 0 → D u p0 p2 p3 ≠ 0 → D u p0 p1 p3 ≠ 0 → D u p0 p1 p2 ≠ 0 →
    D x u p0 p1 ≠ 0 → D x u p0 p2 ≠ 0 → D x u p0 p3 ≠ 0 → D x u p1 p2 ≠ 0 → D x u p1 p3 ≠ 0 → D x u p2 p3 ≠ 0 →
    cov p0 p1 p2 p3 u = cov x p1 p2 p3 u - cov x p0 p2 p3 u + cov x p0 p1 p3 u - cov x p0 p1 p2 u + κ := by
  classical
  -- `Σ δ k p k = 0` for `p = (x, p0, p1, p2, p3)`
  set δ : Fin 5 → ℝ := ![- D p0 p1 p2 p3, D x p1 p2 p3, - D x p0 p2 p3, D x p0 p1 p3, - D x p0 p1 p2] with hδ
  refine ⟨- kap δ, fun u a0 a1 a2 a3 k01 k02 k03 k12 k13 k23 => ?_⟩
  obtain ⟨c0, c1, c2, c3, hu⟩ := exists_coef h u
  set c : Fin 5 → ℝ := ![0, c0, c1, c2, c3] with hc
  have rel : (0 : V4) = (- D p0 p1 p2 p3) • x + D x p1 p2 p3 • p0 + (- D x p0 p2 p3) • p1 + D x p0 p1 p3 • p2
      + (- D x p0 p1 p2) • p3 := by
    funext i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  have d0 : δ 0 ≠ 0 := neg_ne_zero.mpr h
  have d1 : δ 1 ≠ 0 := h0
  have d2 : δ 2 ≠ 0 := neg_ne_zero.mpr h1
  have d3 : δ 3 ≠ 0 := h2
  have d4 : δ 4 ≠ 0 := neg_ne_zero.mpr h3
  have rep : ∀ μ : ℝ, u = (c 0 - μ * δ 0) • x + (c 1 - μ * δ 1) • p0 + (c 2 - μ * δ 2) • p1 + (c 3 - μ * δ 3) • p2
      + (c 4 - μ * δ 4) • p3 := by
    intro μ
    have e : u = u - μ • (0 : V4) := by rw [smul_zero, sub_zero]
    rw [e, rel]; nth_rewrite 1 [hu]
    change _ = ((0 : ℝ) - μ * (- D p0 p1 p2 p3)) • x + (c0 - μ * D x p1 p2 p3) • p0 + (c1 - μ * (- D x p0 p2 p3)) • p1
      + (c2 - μ * D x p0 p1 p3) • p2 + (c3 - μ * (- D x p0 p1 p2)) • p3
    module
  have z : ∀ i, δ i ≠ 0 → c i - c i / δ i * δ i = 0 := fun i hi => by rw [div_mul_cancel₀ _ hi, sub_self]
  have r0 := rep (c 0 / δ 0)
  have r1 := rep (c 1 / δ 1)
  have r2 := rep (c 2 / δ 2)
  have r3 := rep (c 3 / δ 3)
  have r4 := rep (c 4 / δ 4)
  rw [z 0 d0, zero_smul, zero_add] at r0
  rw [z 1 d1, zero_smul, add_zero] at r1
  rw [z 2 d2, zero_smul, add_zero] at r2
  rw [z 3 d3, zero_smul, add_zero] at r3
  rw [z 4 d4, zero_smul, add_zero] at r4
  have sw : ∀ v a b, D v u a b ≠ 0 → D v a u b ≠ 0 ∧ D v a b u ≠ 0 := by
    intro v a b hh
    refine ⟨?_, ?_⟩
    · rw [show D v a u b = - D v u a b by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
    · rw [show D v a b u = D v u a b by simp only [D_eq]; ring]; exact hh
  have sw2 : ∀ a b e, D u a b e ≠ 0 → D a u b e ≠ 0 ∧ D a b u e ≠ 0 ∧ D a b e u ≠ 0 := by
    intro a b e hh
    refine ⟨?_, ?_, ?_⟩
    · rw [show D a u b e = - D u a b e by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
    · rw [show D a b u e = D u a b e by simp only [D_eq]; ring]; exact hh
    · rw [show D a b e u = - D u a b e by simp only [D_eq]; ring]; exact neg_ne_zero.mpr hh
  have L : ∀ {x y w : ℝ}, x ≠ 0 → x = y * w → y ≠ 0 := fun hx e hy => hx (by rw [e, hy, zero_mul])
  have hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact L a0 (coef0 r0)
    · exact L (sw2 _ _ _ a1).1 (coef1 r0)
    · exact L (sw2 _ _ _ a2).2.1 (coef2 r0)
    · exact L (sw2 _ _ _ a3).2.2 (coef3 r0)
    · exact L a0 (coef0 r1)
    · exact L k23 (coef1 r1)
    · exact L (sw _ _ _ k13).1 (coef2 r1)
    · exact L (sw _ _ _ k12).2 (coef3 r1)
    · exact L a1 (coef0 r2)
    · exact L k23 (coef1 r2)
    · exact L (sw _ _ _ k03).1 (coef2 r2)
    · exact L (sw _ _ _ k02).2 (coef3 r2)
    · exact L a2 (coef0 r3)
    · exact L k13 (coef1 r3)
    · exact L (sw _ _ _ k03).1 (coef2 r3)
    · exact L (sw _ _ _ k01).2 (coef3 r3)
    · exact L a3 (coef0 r4)
    · exact L k12 (coef1 r4)
    · exact L (sw _ _ _ k02).1 (coef2 r4)
    · exact L (sw _ _ _ k01).2 (coef3 r4)
  have hδ0 : ∀ i, δ i ≠ 0 := by intro i; fin_cases i; exacts [d0, d1, d2, d3, d4]
  have key := pencil_count hδ0 hne
  have q0 : PC δ c 0 ↔ Covers p0 p1 p2 p3 u := by
    rw [covers_iff' h r0]; simp [PC, Fin.forall_fin_succ]
  have q1 : PC δ c 1 ↔ Covers x p1 p2 p3 u := by
    rw [covers_iff' h0 r1]; simp [PC, Fin.forall_fin_succ]
  have q2 : PC δ c 2 ↔ Covers x p0 p2 p3 u := by
    rw [covers_iff' h1 r2]; simp [PC, Fin.forall_fin_succ]
  have q3 : PC δ c 3 ↔ Covers x p0 p1 p3 u := by
    rw [covers_iff' h2 r3]; simp [PC, Fin.forall_fin_succ]
  have q4 : PC δ c 4 ↔ Covers x p0 p1 p2 u := by
    rw [covers_iff' h3 r4]; simp [PC, Fin.forall_fin_succ]
  rw [Fin.sum_univ_five] at key
  simp only [q0, q1, q2, q3, q4] at key
  have s0 : (SignType.sign (δ 0) : ℤ) = - (SignType.sign (D p0 p1 p2 p3) : ℤ) := sgn_neg _
  have s2 : (SignType.sign (δ 2) : ℤ) = - (SignType.sign (D x p0 p2 p3) : ℤ) := sgn_neg _
  have s4 : (SignType.sign (δ 4) : ℤ) = - (SignType.sign (D x p0 p1 p2) : ℤ) := sgn_neg _
  have s1 : (SignType.sign (δ 1) : ℤ) = (SignType.sign (D x p1 p2 p3) : ℤ) := rfl
  have s3 : (SignType.sign (δ 3) : ℤ) = (SignType.sign (D x p0 p1 p3) : ℤ) := rfl
  rw [← key, s0, s1, s2, s3, s4]
  have e : ∀ a b c d : V4, cov a b c d u = (SignType.sign (D a b c d) : ℤ) * if Covers a b c d u then 1 else 0 := by
    intro a b c d; unfold cov; split_ifs <;> simp
  rw [e, e, e, e, e]; ring

/-- For four numbers different from 0, at most one of them has a sign opposite to all the others. -/
lemma lone_sign {c0 c1 c2 c3 : ℝ} (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : c3 ≠ 0) :
    (if (c0 < 0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3) ∨ (0 < c0 ∧ c1 < 0 ∧ c2 < 0 ∧ c3 < 0) then 1 else 0)
    + (if (c1 < 0 ∧ 0 < c0 ∧ 0 < c2 ∧ 0 < c3) ∨ (0 < c1 ∧ c0 < 0 ∧ c2 < 0 ∧ c3 < 0) then 1 else 0)
    + (if (c2 < 0 ∧ 0 < c0 ∧ 0 < c1 ∧ 0 < c3) ∨ (0 < c2 ∧ c0 < 0 ∧ c1 < 0 ∧ c3 < 0) then 1 else 0)
    + (if (c3 < 0 ∧ 0 < c0 ∧ 0 < c1 ∧ 0 < c2) ∨ (0 < c3 ∧ c0 < 0 ∧ c1 < 0 ∧ c2 < 0) then 1 else 0) ≤ (1 : ℤ) := by
  rcases lt_or_gt_of_ne h0 with x0 | x0 <;> rcases lt_or_gt_of_ne h1 with x1 | x1 <;>
    rcases lt_or_gt_of_ne h2 with x2 | x2 <;> rcases lt_or_gt_of_ne h3 with x3 | x3 <;>
    simp only [x0, x1, x2, x3, not_lt.mpr x0.le, not_lt.mpr x1.le, not_lt.mpr x2.le, not_lt.mpr x3.le,
      true_and, and_true, false_and, and_false, or_false, false_or, ite_true, ite_false] <;> norm_num

end Shapes
