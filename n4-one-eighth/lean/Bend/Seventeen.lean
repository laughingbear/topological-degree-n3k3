import Bend.Fan5

/-!
# P1066: Theorems 17 and 18
-/
open Finset
namespace Shapes.Bend
variable {A B X : Type}

/-- Lemma 20, the other way round: all but few members have the point `s` near the ray of the hub -/
theorem Vec.clean5 [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {l : E5 →ₗ[ℝ] ℝ} (la : ∀ i, 0 < l (C.a i))
    (lb : ∀ i, 0 < l (C.b i)) (lx : ∀ i, 0 < l (C.x i)) {r : ℕ} {T : Fin r → E5} {c : X → Fin r} (S : Separating C T c) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (H : ∀ m ∈ F, ‖C.a m.1‖ ≤ 1 ∧ 1 / R ≤ inner ℝ (T (c m.2.2)) (C.a m.1))
    {G : ℕ} (hG : 32 * (R + 1) / ρ + 2 ≤ G) {n : ℕ} (hn : AtMost n A B X) {M : ℕ} (hM : 0 < M) :
    ∃ F1 ⊆ F, ((F.card : ℝ) ≤ F1.card + bk G M n r) ∧ ∀ m ∈ F1, ∃ d : ℝ, 0 ≤ d ∧ ‖ss (T (c m.2.2)) (C.a m.1) (C.b m.2.1) - d • C.x m.2.2‖ ≤ ρ := by
  classical
  let p : A × B × X → Prop := fun m => ∃ d : ℝ, 0 ≤ d ∧ ‖ss (T (c m.2.2)) (C.a m.1) (C.b m.2.1) - d • C.x m.2.2‖ ≤ ρ
  refine ⟨F.filter p, filter_subset _ _, ?_, fun m hm => (mem_filter.mp hm).2⟩
  have e : (F.card : ℝ) = (F.filter p).card + (F.filter fun m => ¬ p m).card := by exact_mod_cast (card_filter_add_card_filter_not _).symm
  rw [e]
  refine add_le_add_right (C.cleaned (hF.mono (filter_subset _ _)) la lb lx S hρ (by linarith : 0 < R + 1) (fun m hm => ?_) hG hn hM) _
  obtain ⟨hm, hp⟩ := mem_filter.mp hm
  obtain ⟨h1, h2⟩ := H m hm
  refine ⟨(norm_sub_le _ _).trans ?_, fun d hd => ?_⟩
  · rw [S.1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (S.2.2.1 _ _)]
    have t0 := S.2.2.1 (c m.2.2) m.1
    have : (inner ℝ (T (c m.2.2)) (C.a m.1))⁻¹ ≤ R := by
      rw [inv_le_comm₀ t0 hR, ← one_div]; exact h2
    have := mul_le_mul this h1 (norm_nonneg _) hR.le
    linarith
  · by_contra hc; push Not at hc; exact hp ⟨d, hd, hc⟩

/-- the number `del(c)` -/
noncomputable def dl (c : ℝ) : ℝ := SimpleGraph.triangleRemovalBound (c / 2 / 9) * (c / 2) ^ 3

lemma dl_pos {c : ℝ} (c0 : 0 < c) : 0 < dl c := by
  have := SimpleGraph.triangleRemovalBound_pos (show 0 < c / 2 / 9 by positivity)
  unfold dl; positivity

/-- **the removal step** (Step 3 of section 6): one hub `y` in many triangles -/
theorem one_hub [Fintype A] [Fintype B] [Fintype X] {F : Finset (A × B × X)} (fam : NoShare F) {n : ℕ} (np : 0 < n) (hn : AtMost n A B X) {c : ℝ} (c0 : 0 < c)
    (hF : c / 2 * (n : ℝ) ^ 2 ≤ F.card) : ∃ y : X, ∃ G ⊆ F, dl c * (n : ℝ) ^ 2 ≤ G.card ∧ ∀ m ∈ G, (∃ j, (m.1, j, y) ∈ F) ∧ ∃ i, (i, m.2.1, y) ∈ F := by
  classical
  have rem := removal fam hn.1 hn.2.1 hn.2.2 (by positivity : 0 < c / 2) hF
  have npr : (0 : ℝ) < n := by exact_mod_cast np
  have δ0 := dl_pos c0
  change dl c * _ ≤ _ at rem
  obtain ⟨y, hy⟩ : ∃ y : X, dl c * (n : ℝ) ^ 2 ≤ ((mixed F).filter fun w => w.2.2 = y).card := by
    by_contra hc; push Not at hc
    have e : (mixed F).card = ∑ y : X, ((mixed F).filter fun w => w.2.2 = y).card := card_eq_sum_card_fiberwise fun w _ => mem_univ w.2.2
    have e' : ((mixed F).card : ℝ) = ∑ y : X, (((mixed F).filter fun w => w.2.2 = y).card : ℝ) := by exact_mod_cast e
    have mp : (0 : ℝ) < (mixed F).card := lt_of_lt_of_le (by positivity) rem
    have ne : (univ : Finset X).Nonempty := by
      by_contra hh; rw [not_nonempty_iff_eq_empty] at hh; rw [e', hh] at mp; simp at mp
    have : ((mixed F).card : ℝ) < ∑ _y : X, dl c * (n : ℝ) ^ 2 := by rw [e']; exact sum_lt_sum_of_nonempty ne fun y _ => hc y
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    have h2 : (Fintype.card X : ℝ) * (dl c * (n : ℝ) ^ 2) ≤ n * (dl c * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn.2.2) (by positivity)
    nlinarith
  let Qm : A × B × X → Prop := fun m => ∃ w ∈ (mixed F).filter (fun w => w.2.2 = y), w.1 = m.1 ∧ w.2.1 = m.2.1
  refine ⟨y, F.filter Qm, filter_subset _ _, hy.trans ?_, fun m hm => ?_⟩
  · have : ∀ w ∈ (mixed F).filter (fun w => w.2.2 = y), ∃ m ∈ F, w.1 = m.1 ∧ w.2.1 = m.2.1 := fun w hw => by
      obtain ⟨k, hk⟩ := (mem_filter.mp (mem_filter.mp hw).1).2.1
      exact ⟨_, hk, rfl, rfl⟩
    choose! f hf hf' using this
    have mt : ∀ w ∈ (mixed F).filter (fun w => w.2.2 = y), f w ∈ F.filter Qm := fun w hw => mem_filter.mpr ⟨hf w hw, ⟨w, hw, hf' w hw⟩⟩
    exact_mod_cast card_le_card_of_injOn f mt fun w hw w' hw' e => by
      have e1 := hf' w hw; have e2 := hf' w' hw'
      rw [← e] at e2
      exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext (e1.2.trans e2.2.symm) ((mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm))
  · obtain ⟨hF1, w, hw, w1, w2⟩ := mem_filter.mp hm
    obtain ⟨hw, wy⟩ := mem_filter.mp hw
    obtain ⟨_, _, ⟨j, hj⟩, ⟨i, hi⟩⟩ := mem_filter.mp hw
    rw [w1, wy] at hj; rw [w2, wy] at hi
    exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩

/-- two unit vectors with an angle in `[s, π - s]` -/
lemma Apart.cos {s : ℝ} {u v : E5} (h : Apart s u v) (s0 : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (inner ℝ u v : ℝ) ^ 2 ≤ 1 - Real.sin s ^ 2 := by
  have e : inner ℝ u v = Real.cos (InnerProductGeometry.angle u v) := by rw [InnerProductGeometry.cos_angle, hu, hv]; ring
  have h1 : Real.cos (InnerProductGeometry.angle u v) ≤ Real.cos s := Real.cos_le_cos_of_nonneg_of_le_pi s0.le (InnerProductGeometry.angle_le_pi _ _) h.1
  have h2 : -Real.cos s ≤ Real.cos (InnerProductGeometry.angle u v) := by
    rw [← Real.cos_pi_sub]; exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) (by linarith) h.2
  have h3 := Real.sin_sq_add_cos_sq s
  rw [e]; nlinarith

lemma Apart.comb {s : ℝ} {u v : E5} (h : Apart s u v) (s0 : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (α β : ℝ) : |α| * Real.sin s ≤ ‖α • u + β • v‖ := by
  have c := h.cos s0 hu hv
  have sp : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi s0.le (by have := h.1; have := InnerProductGeometry.angle_le_pi u v; linarith)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have e : ‖α • u + β • v‖ ^ 2 = α ^ 2 + 2 * (α * β * inner ℝ u v) + β ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_one, sq_abs]; simp; ring
  rw [e, mul_pow, sq_abs]
  nlinarith [sq_nonneg (β + α * inner ℝ u v), mul_le_mul_of_nonneg_left c (sq_nonneg α)]

lemma Apart.symm {s : ℝ} {u v : E5} (h : Apart s u v) : Apart s v u := by unfold Apart at *; rw [InnerProductGeometry.angle_comm]; exact h

/-- **Theorem 18 of P1066** -/
theorem eighteen {c : ℝ} (c0 : 0 < c) : Eighteen c (dl c) := by
  classical
  intro s0 r0 hs s1 hr r1
  have σ0 : 0 < Real.sin s0 := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  have σ1 := Real.sin_le_one s0
  set σ := Real.sin s0 with hσ
  set η : ℝ := r0 * σ / 20 with hη
  have η0 : 0 < η := by positivity
  have ησ : η ≤ σ / 20 := by rw [hη]; nlinarith
  have ηr : η ≤ r0 / 20 := by rw [hη]; nlinarith
  obtain ⟨G, hG⟩ := exists_nat_ge (32 * (1 / s0 + 1) / (η / 20) + 2)
  obtain ⟨M, M0, kap, k0, hM⟩ := bk_small G (by positivity : 0 < c / 2)
  obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / c)
  refine ⟨kap, k0, max n1 1, fun n hn A B X _ _ _ C g r T k F cn hr' S hF big H => ?_⟩
  have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have npr : (0 : ℝ) < n := by exact_mod_cast np
  have fD := hF.pic g
  set D := C.pic g with hD
  rcases D.positive fD cn with h | ⟨l, la, lb, lx⟩
  · exfalso
    have : (n1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have h2 : 1 < c * n := by rw [div_lt_iff₀ c0] at hn1; nlinarith
    nlinarith
  have na : ∀ i, ‖D.a i‖ ≤ 1 := fun i => unit_le _
  have nb : ∀ i, ‖D.b i‖ ≤ 1 := fun i => unit_le _
  have nx : ∀ i, ‖D.x i‖ ≤ 1 := fun i => unit_le _
  have na' : ∀ i, D.a i ≠ 0 := fun i e => by have := la i; rw [e, map_zero] at this; exact lt_irrefl _ this
  have nb' : ∀ i, D.b i ≠ 0 := fun i e => by have := lb i; rw [e, map_zero] at this; exact lt_irrefl _ this
  obtain ⟨F1, sF, few, near⟩ := D.clean5 fD la lb lx S (by positivity : 0 < η / 20) (by positivity : 0 < 1 / s0) (fun m hm => ⟨na _, by rw [one_div_one_div]; exact (H m hm).1⟩) hG cn M0
  have big1 : c / 2 * (n : ℝ) ^ 2 ≤ F1.card := by have := hM n r hr'; linarith
  obtain ⟨y, G', sG, hG', tri⟩ := one_hub (fD.2.mono sF) np cn c0 big1
  obtain ⟨P, dP, hP⟩ := D.fan5' (fD.mono sF) la lb lx S η0 y near
  have ta : ∀ i j, inner ℝ (T i) (D.a j) ≤ 1 := fun i j => (real_inner_le_norm _ _).trans (by rw [S.1, one_mul]; exact na j)
  have tb : ∀ i j, -inner ℝ (T i) (D.b j) ≤ 1 := fun i j => by
    have := (abs_le.mp (abs_real_inner_le_norm (T i) (D.b j))).1
    rw [S.1, one_mul] at this; have := nb j; linarith
  -- a vector is at least as near as the longer one
  have red : ∀ {t : ℝ} {v : E5} {e : ℝ}, 0 < t → t ≤ 1 → far (t⁻¹ • v) P ≤ e → far v P ≤ e := fun {t v e} t0 t1 h => by
    rw [far_smul, abs_of_pos (inv_pos.mpr t0)] at h
    refine le_trans ?_ h
    exact le_mul_of_one_le_left (far_nonneg _ _) ((one_le_inv₀ t0).mpr t1)
  have fa : ∀ m ∈ G', far (D.a m.1) P ≤ η := fun m hm => by
    obtain ⟨j, hj⟩ := (tri m hm).1
    exact red (S.2.2.1 _ _) (ta _ _) (hP _ hj rfl).1
  have fb : ∀ m ∈ G', far (D.b m.2.1) P ≤ η + η / 20 := fun m hm => by
    obtain ⟨i, hi⟩ := (tri m hm).2
    exact red (neg_pos.mpr (S.2.2.2 _ _)) (tb _ _) (hP _ hi rfl).2
  refine ⟨P, dP, G', sG.trans sF, hG', fun m hm => ⟨(fa m hm).trans (by linarith), (fb m hm).trans (by linarith), ?_⟩⟩
  have hm1 := sG hm
  obtain ⟨d, d0, hd⟩ := near m hm1
  have ap := (H m (sF hm1)).2
  have ua : ‖D.a m.1‖ = 1 := unit_norm' (na' _)
  have ub : ‖D.b m.2.1‖ = 1 := unit_norm' (nb' _)
  set α := (inner ℝ (T (k m.2.2)) (D.a m.1))⁻¹ with hα
  set β := (-inner ℝ (T (k m.2.2)) (D.b m.2.1))⁻¹ with hβ
  have α1 : 1 ≤ α := (one_le_inv₀ (S.2.2.1 _ _)).mpr (ta _ _)
  have β1 : 1 ≤ β := (one_le_inv₀ (neg_pos.mpr (S.2.2.2 _ _))).mpr (tb _ _)
  have es : ss (T (k m.2.2)) (D.a m.1) (D.b m.2.1) = α • D.a m.1 + β • D.b m.2.1 := rfl
  rw [es] at hd
  have l1 := ap.comb hs ua ub α β
  have l2 := ap.symm.comb hs ub ua β α
  rw [add_comm, ← hσ, abs_of_pos (by linarith : 0 < β)] at l2
  rw [← hσ, abs_of_pos (by linarith : 0 < α)] at l1
  have q1 : ‖α • D.a m.1 + β • D.b m.2.1‖ ≤ d + η / 20 := by
    have h1 := norm_sub_norm_le (α • D.a m.1 + β • D.b m.2.1) (d • D.x m.2.2)
    have h2 : ‖d • D.x m.2.2‖ ≤ d := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg d0]; exact mul_le_of_le_one_right d0 (nx _)
    linarith
  have q2 : d * far (D.x m.2.2) P ≤ (α + β) * (η + η / 20) + η / 20 := by
    have e : d • D.x m.2.2 = (α • D.a m.1 + β • D.b m.2.1) + (-1 : ℝ) • (α • D.a m.1 + β • D.b m.2.1 - d • D.x m.2.2) := by module
    have h0 : far (d • D.x m.2.2) P = d * far (D.x m.2.2) P := by rw [far_smul, abs_of_nonneg d0]
    have h1 := far_add (α • D.a m.1 + β • D.b m.2.1) ((-1 : ℝ) • (α • D.a m.1 + β • D.b m.2.1 - d • D.x m.2.2)) P
    have h2 := far_add (α • D.a m.1) (β • D.b m.2.1) P
    have h3 := far_le_norm ((-1 : ℝ) • (α • D.a m.1 + β • D.b m.2.1 - d • D.x m.2.2)) P
    rw [norm_smul, show ‖(-1 : ℝ)‖ = 1 by norm_num, one_mul] at h3
    rw [far_smul, far_smul, abs_of_pos (by linarith : 0 < α), abs_of_pos (by linarith : 0 < β)] at h2
    have h4 := mul_le_mul_of_nonneg_left (fa m hm) (by linarith : 0 ≤ α)
    have h5 := mul_le_mul_of_nonneg_left (fb m hm) (by linarith : 0 ≤ β)
    rw [← h0, e]; nlinarith
  -- `d` is at least a share of `α + β`
  have q3 : (α + β) * σ / 2 ≤ d + η / 20 := by linarith
  have q4 : (α + β) * σ / 4 ≤ d := by nlinarith
  have dp : 0 < d := lt_of_lt_of_le (by positivity) q4
  refine le_of_mul_le_mul_left (q2.trans ?_) dp
  have q5 := mul_le_mul_of_nonneg_right q4 hr.le
  have q6 : (α + β) * (η + η / 20) + η / 20 ≤ (α + β) * (5 * η) := by nlinarith
  have q7 : (α + β) * (5 * η) = (α + β) * σ / 4 * r0 := by rw [hη]; ring
  linarith

/-- **Theorem 17 of P1066** -/
theorem theorem17 : Theorem17 := by
  classical
  intro A B X _ _ _ C g r T c hc hr hS h1 h2 ε hε
  obtain ⟨R, R0, n1, hR⟩ := h1 (ε / 5) (by linarith)
  obtain ⟨r0, r0p, n2, hr0⟩ := h2 (ε / 5) (by linarith)
  obtain ⟨G, hG⟩ := exists_nat_ge (32 * (R + 1) / (r0 / 20) + 2)
  obtain ⟨M, M0, kap, k0, hM⟩ := bk_small G (by positivity : 0 < ε / 5)
  obtain ⟨n3, hn3⟩ := hr kap k0
  obtain ⟨n4, hn4⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (max n1 n2) (max n3 n4), fun n hn F hF => ?_⟩
  have k1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have k2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have k3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have k4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have fD := hF.pic (g n)
  have S := hS n
  have cn := hc n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set D := (C n).pic (g n) with hD
  rcases D.positive fD cn with h | ⟨l, la, lb, lx⟩
  · refine h.trans ?_
    have : (n4 : ℝ) ≤ n := by exact_mod_cast k4
    rw [div_lt_iff₀ hε] at hn4
    have : 1 ≤ n * ε := by nlinarith
    nlinarith
  have na : ∀ i, ‖D.a i‖ ≤ 1 := fun i => unit_le _
  obtain ⟨J, hJ1, hJ2⟩ := hR n k1
  let p1 : A n × B n × X n → Prop := fun m => c n m.2.2 ∈ J
  let p2 : A n × B n × X n → Prop := fun m => inner ℝ (T n (c n m.2.2)) (D.a m.1) < 1 / R
  let F1 := F.filter p1
  let F2 := (F.filter fun m => ¬ p1 m).filter p2
  let F3 := (F.filter fun m => ¬ p1 m).filter fun m => ¬ p2 m
  have e1 : (F.card : ℝ) = F1.card + (F.filter fun m => ¬ p1 m).card := by exact_mod_cast (card_filter_add_card_filter_not _).symm
  have e2 : ((F.filter fun m => ¬ p1 m).card : ℝ) = F2.card + F3.card := by exact_mod_cast (card_filter_add_card_filter_not _).symm
  have b1 : (F1.card : ℝ) ≤ ε / 5 * n * n := by
    have h1 : F1.card ≤ ((univ : Finset (A n)) ×ˢ (univ.filter fun k => c n k ∈ J)).card :=
      card_le_card_of_injOn (fun m => (m.1, m.2.2)) (fun m hm => mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩⟩) fun m hm m' hm' e => by
        by_contra ne; exact (hF.2 m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1 ne).2.1 (Prod.ext_iff.mp e)
    rw [card_product, card_univ] at h1
    have h2 := hJ1 (univ.filter fun k => c n k ∈ J) fun k hk => (mem_filter.mp hk).2
    have h3 : (F1.card : ℝ) ≤ (Fintype.card (A n) : ℝ) * (univ.filter fun k => c n k ∈ J).card := by exact_mod_cast h1
    have h4 : (Fintype.card (A n) : ℝ) ≤ n := by exact_mod_cast cn.1
    calc _ ≤ _ := h3
      _ ≤ n * (ε / 5 * n) := mul_le_mul h4 h2 (Nat.cast_nonneg _) n0
      _ = _ := by ring
  have b2 : (F2.card : ℝ) ≤ ε / 5 * n * n := by
    refine by_hub (hF.2.mono ((filter_subset _ _).trans (filter_subset _ _))) (fun k => if c n k ∈ J then ∅ else univ.filter fun i => inner ℝ (T n (c n k)) (D.a i) < 1 / R)
      (fun m hm => ?_) (fun k => ?_) cn.2.2 (by positivity)
    · obtain ⟨h1, h2⟩ := mem_filter.mp hm
      rw [if_neg (show ¬ c n m.2.2 ∈ J from (mem_filter.mp h1).2)]
      exact mem_filter.mpr ⟨mem_univ _, h2⟩
    · by_cases hk : c n k ∈ J
      · rw [if_pos hk]; simp; positivity
      · rw [if_neg hk]
        exact hJ2 _ hk _ fun i hi => by rw [abs_of_pos (S.2.2.1 _ _)]; exact (mem_filter.mp hi).2
  have s3 : F3 ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨F4, sF, few, near⟩ := D.clean5 (fD.mono s3) la lb lx S (by positivity : 0 < r0 / 20) R0 (fun m hm => ⟨na _, not_lt.mp (mem_filter.mp hm).2⟩) hG cn M0
  have b3 := hM n (r n) (hn3 n k3)
  have fan := fun y => D.fan5' (fD.mono (sF.trans s3)) la lb lx S r0p y near
  choose P dP hP using fan
  have b4 : (F4.card : ℝ) ≤ ε / 5 * n * n := by
    refine by_hub (hF.2.mono (sF.trans s3)) (fun y => univ.filter fun i => far (D.a i) (P y) ≤ r0) (fun m hm => ?_) (fun y => hr0 n k2 (P y) (dP y) _ fun i hi => (mem_filter.mp hi).2) cn.2.2 (by positivity)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (hP _ m hm rfl).1
    have t0 := S.2.2.1 (c n m.2.2) m.1
    have t1 : inner ℝ (T n (c n m.2.2)) (D.a m.1) ≤ 1 := (real_inner_le_norm _ _).trans (by rw [S.1, one_mul]; exact na _)
    rw [far_smul, abs_of_pos (inv_pos.mpr t0)] at h
    exact (le_mul_of_one_le_left (far_nonneg _ _) ((one_le_inv₀ t0).mpr t1)).trans h
  rw [e1, e2]; nlinarith

/-- `a` and `b` exchanged -/
def Vec.swap (C : Vec A B X) : Vec B A X := ⟨C.b, C.a, C.x⟩

/-- a family with `a` and `b` exchanged -/
def swapF (F : Finset (A × B × X)) : Finset (B × A × X) :=
  F.map ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩

lemma swapF_card (F : Finset (A × B × X)) : (swapF F).card = F.card := card_map _

lemma mem_swapF {F : Finset (A × B × X)} {m : B × A × X} : m ∈ swapF F ↔ (m.2.1, m.1, m.2.2) ∈ F := by
  unfold swapF; rw [mem_map]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun h => ⟨_, h, rfl⟩⟩

lemma Vec.Family.swap {C : Vec A B X} {F : Finset (A × B × X)} (h : C.Family F) : C.swap.Family (swapF F) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' ne => ?_⟩
  · obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h.1 _ (mem_swapF.mp hm)
    exact ⟨y, h2, h1, h3, h5, h4, h6⟩
  · have := h.2 _ (mem_swapF.mp hm) _ (mem_swapF.mp hm') fun e => ne (by simp only [Prod.mk.injEq] at e; exact Prod.ext e.2.1 (Prod.ext e.1 e.2.2))
    exact ⟨fun h => this.1 ⟨h.2, h.1⟩, this.2.2, this.2.1⟩

/-- **Theorem 17 with `a` and `b` exchanged** -/
theorem theorem17b : Theorem17b := by
  intro A B X _ _ _ C g r T c hc hr hS h1 h2 ε hε
  obtain ⟨n0, h⟩ := theorem17 B A X (fun n => (C n).swap) g r (fun n i => -T n i) c (fun n => ⟨(hc n).2.1, (hc n).1, (hc n).2.2⟩) hr
    (fun n => ⟨fun i => by rw [norm_neg]; exact (hS n).1 i, fun k => by rw [inner_neg_left]; exact neg_eq_zero.mpr ((hS n).2.1 k),
      fun i j => by rw [inner_neg_left]; exact neg_pos.mpr ((hS n).2.2.2 i j), fun i j => by rw [inner_neg_left]; exact neg_neg_iff_pos.mpr ((hS n).2.2.1 i j)⟩)
    (fun ε hε => by
      obtain ⟨R, R0, n0, h⟩ := h1 ε hε
      refine ⟨R, R0, n0, fun n hn => ?_⟩
      obtain ⟨J, q1, q2⟩ := h n hn
      exact ⟨J, q1, fun i hi U hU => q2 i hi U fun j hj => by have := hU j hj; rw [inner_neg_left, abs_neg] at this; exact this⟩) h2 ε hε
  exact ⟨n0, fun n hn F hF => by have := h n hn (swapF F) hF.swap; rwa [swapF_card] at this⟩
end Shapes.Bend
#print axioms Shapes.Bend.eighteen
#print axioms Shapes.Bend.theorem17
#print axioms Shapes.Bend.theorem17b
