import Bend.Twenty

/-!
# P1066: Lemma 22 (Theorem J for cuts), Theorem 19, Theorems 18 to 20 together, Corollaries 18.1 and 19.1
-/
open Finset
namespace Shapes.Bend

/-- a vector of `ℝ^5` from five numbers -/
noncomputable def five : JThm.R5 →ₗ[ℝ] E5 where
  toFun v := !₂[v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

lemma five_eq (v : E5) (r s : ℝ) (h0 : v 0 = r) (h1 : v 1 = s) : five (r, s, v 2, v 3, v 4) = v := by
  subst h0 h1; ext i; fin_cases i <;> rfl

variable {A B X : Type}

/-- **Lemma 22**: the class of setting (B) has (UP), by Theorem J -/
lemma oneSide_up : ∃ K : ℝ, Class.UP (fun _ _ _ _ C => C.OneSide) (fun n => K * (n : ℝ) ^ (2 - 1 / 60 : ℝ)) := by
  obtain ⟨K, hK⟩ := JThm.theoremJ
  refine ⟨K, fun n A B X _ _ _ C hC hn hE F hF => ?_⟩
  obtain ⟨E, Ea, Eb, Ex⟩ := hE
  obtain ⟨c1, c2, c3, c4⟩ := hC
  let D : JThm.Conf A B X := ⟨fun i => C.a i 1, fun i => (C.a i 2, C.a i 3, C.a i 4), fun j => (C.b j 2, C.b j 3, C.b j 4), fun k => C.x k 1, fun k => (C.x k 2, C.x k 3, C.x k 4)⟩
  have ea : ∀ i, five (D.va i) = C.a i := fun i => five_eq _ _ _ (c1 i) rfl
  have eb : ∀ i, five (D.vb i) = C.b i := fun i => five_eq _ _ _ (c2 i).1 (c2 i).2
  have ex : ∀ i, five (D.vx i) = C.x i := fun i => five_eq _ _ _ (c3 i) rfl
  refine hK n A B X D F hn.1 hn.2.1 hn.2.2 ⟨fun i k => sub_pos.mpr (c4 i k), (E (five (0, 0, 1, 0, 0)), E (five (0, 0, 0, 1, 0)), E (five (0, 0, 0, 0, 1))), fun i j k => ?_⟩ ⟨fun m hm => ?_, hF.2⟩
  · have h1 : 0 < E (five (D.va i + (D.t k - D.a2 i) • D.vb j - D.vx k)) := by
      simp only [map_sub, map_add, map_smul, smul_eq_mul, ea, eb, ex]
      have := mul_pos (sub_pos.mpr (c4 i k)) (Eb j); have := Ea i; have := Ex k
      show 0 < E (C.a i) + (C.x k 1 - C.a i 1) * E (C.b j) - E (C.x k)
      linarith
    have e : D.va i + (D.t k - D.a2 i) • D.vb j - D.vx k = (D.p i + (D.t k - D.a2 i) • D.q j - D.w k).1 • ((0, 0, 1, 0, 0) : JThm.R5) +
        (D.p i + (D.t k - D.a2 i) • D.q j - D.w k).2.1 • ((0, 0, 0, 1, 0) : JThm.R5) + (D.p i + (D.t k - D.a2 i) • D.q j - D.w k).2.2 • ((0, 0, 0, 0, 1) : JThm.R5) := by
      ext <;> simp [JThm.Conf.va, JThm.Conf.vb, JThm.Conf.vx]
    rw [e] at h1
    simp only [map_add, map_smul, smul_eq_mul] at h1
    unfold JThm.dot; linarith
  · obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := hF.1 m hm
    refine ⟨y ∘ₗ five, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> rw [LinearMap.comp_apply]
    · rw [ea, h1]
    · rw [eb, h2]
    · rw [ex, h3]
    · rw [ea]; exact h4 i hi
    · rw [eb]; exact h5 i hi
    · rw [ex]; exact h6 i hi

lemma root_lt {q u N N0 : ℝ} {k : ℕ} (h0 : q ^ k < N0) (h : N0 ≤ N) (e : N = u ^ k) (u0 : 0 ≤ u) : q < u := lt_of_pow_lt_pow_left₀ k u0 (by rw [← e]; exact h0.trans_le h)

set_option maxRecDepth 8000 in
lemma pow_small (K : ℝ) : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, K * (n : ℝ) ^ (2 - 1 / 60 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨n0, h0⟩ := exists_nat_gt ((|K| / ε) ^ 60)
  refine ⟨max n0 1, fun n hn => ?_⟩
  have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  obtain ⟨u, u1, u2, u3, _⟩ := JThm.root np
  have : (n0 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have h1 : |K| / ε < u := root_lt h0 this u2 (le_trans zero_le_one u1)
  rw [div_lt_iff₀ hε] at h1
  have u4 : (n : ℝ) ^ 2 = u * u ^ 119 := by rw [u2, ← pow_mul, ← pow_succ']
  have p : 0 ≤ u ^ 119 := pow_nonneg (le_trans zero_le_one u1) _
  rw [u3, u4]
  generalize u ^ 119 = w at p
  have := mul_le_mul_of_nonneg_right ((le_abs_self K).trans h1.le) p
  linarith

/-- **Theorem 19 of P1066** -/
theorem nineteen {c : ℝ} (c0 : 0 < c) : Nineteen c (dl c) := by
  intro s0 r0 hs s1 hr r1
  obtain ⟨K, hK⟩ := oneSide_up
  obtain ⟨n0, h⟩ := twenty c0 _ (pow_small K) s0 r0 hs s1 hr r1
  refine ⟨n0, fun n hn A B X _ _ _ C g F cn hC hF big W => ?_⟩
  exact h (fun _ _ _ _ C => C.OneSide) (fun _ _ _ _ C hC p q r => ⟨fun i => hC.1 i, fun j => hC.2.1 j, fun k => hC.2.2.1 k, fun i k => hC.2.2.2 i k⟩) hK n hn A B X C g F cn hC hF big W

/-- **Theorems 18, 19 and 20 of P1066** -/
theorem theorem18to20 : Theorem18to20 := fun _ c0 _ => ⟨_, dl_pos c0, eighteen c0, nineteen c0, twenty c0⟩

/-! ### the corollaries -/

/-- pairs of vectors in a compact set, never parallel, have angles in one interval `[s, π - s]` -/
lemma compact_apart {S : Set (E5 × E5)} (hS : IsCompact S) (h0 : ∀ w ∈ S, w.1 ≠ 0 ∧ w.2 ≠ 0) (h1 : ∀ w ∈ S, ∀ k : ℝ, k ≠ 0 → w.2 ≠ k • w.1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w ∈ S, Apart s w.1 w.2 := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun w hw => hw.elim⟩
  have cont : ContinuousOn (fun w : E5 × E5 => InnerProductGeometry.angle w.1 w.2) S := fun w hw =>
    (InnerProductGeometry.continuousAt_angle (h0 w hw).1 (h0 w hw).2).continuousWithinAt
  obtain ⟨u, hu, mn⟩ := hS.exists_isMinOn ne cont
  obtain ⟨v, hv, mx⟩ := hS.exists_isMaxOn ne cont
  have p1 : 0 < InnerProductGeometry.angle u.1 u.2 := (InnerProductGeometry.angle_nonneg _ _).lt_of_ne fun e => by
    obtain ⟨_, k, hk, e⟩ := InnerProductGeometry.angle_eq_zero_iff.mp e.symm
    exact h1 u hu k hk.ne' e
  have p2 : InnerProductGeometry.angle v.1 v.2 < Real.pi := (InnerProductGeometry.angle_le_pi _ _).lt_of_ne fun e => by
    obtain ⟨_, k, hk, e⟩ := InnerProductGeometry.angle_eq_pi_iff.mp e
    exact h1 v hv k hk.ne e
  refine ⟨min (min (InnerProductGeometry.angle u.1 u.2) (Real.pi - InnerProductGeometry.angle v.1 v.2)) (1 / 2), by have := sub_pos.mpr p2; positivity,
    (min_le_right _ _).trans_lt (by norm_num), fun w hw => ⟨?_, ?_⟩⟩
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (mn hw)
  · have := (min_le_left _ (1 / 2)).trans (min_le_right (InnerProductGeometry.angle u.1 u.2) (Real.pi - InnerProductGeometry.angle v.1 v.2))
    have h2 : InnerProductGeometry.angle w.1 w.2 ≤ InnerProductGeometry.angle v.1 v.2 := mx hw
    linarith

lemma apart_unit {s : ℝ} {u v : E5} (hu : u ≠ 0) (hv : v ≠ 0) (h : Apart s u v) : Apart s (unit u) (unit v) := by
  unfold Apart unit at *
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hu)), InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hv))]
  exact h

/-- the vectors with coordinates at most `R` -/
lemma compact_box (R : ℝ) : IsCompact {v : E5 | ∀ l, |v l| ≤ R} := by
  have cl : IsClosed {v : E5 | ∀ l, |v l| ≤ R} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded cl ((Metric.isBounded_closedBall (x := (0 : E5)) (r := Real.sqrt (5 * R ^ 2))).subset fun v hv => ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ ∑ _l : Fin 5, R ^ 2 := sum_le_sum fun l _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv l) 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **from a share near one subspace to the corollaries** -/
lemma to_few (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)) (hn : ∀ n, AtMost n (A n) (B n) (X n))
    (h : OneNotNear A B X C) (H : ∀ c : ℝ, 0 < c → c < 1 → ∃ del : ℝ, 0 < del ∧ ∀ r0 : ℝ, 0 < r0 → r0 < 1 → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ F, (C n).Family F → c * (n : ℝ) ^ 2 ≤ F.card →
      Share ((C n).pic (LinearEquiv.refl ℝ E5)) F n del r0) : Few A B X C := by
  classical
  intro ε hε
  obtain ⟨del, d0, hd⟩ := H (min ε (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  -- a group near the subspace gives a contradiction
  have key : ∃ r0 : ℝ, 0 < r0 ∧ ∃ n1 : ℕ, ∀ n ≥ n1, ∀ F, (C n).Family F → ¬ Share ((C n).pic (LinearEquiv.refl ℝ E5)) F n del r0 := by
    have cnt : ∀ {n : ℕ} {V W : Type} [Fintype W] {G : Finset (A n × B n × X n)} (v : A n × B n × X n → V) (w : A n × B n × X n → W), Fintype.card W ≤ n → 0 < n →
        (∀ m ∈ G, ∀ m' ∈ G, v m = v m' → w m = w m' → m = m') → del * (n : ℝ) ^ 2 ≤ G.card → ∀ [DecidableEq V], ((G.image v).card : ℝ) ≤ del / 2 * n → False := by
      intro n V W _ G v w hW np inj big _ sm
      have h1 : G.card ≤ (G.image v ×ˢ (univ : Finset W)).card := card_le_card_of_injOn (fun m => (v m, w m)) (fun m hm => mem_product.mpr ⟨mem_image_of_mem _ hm, mem_univ _⟩)
        fun m hm m' hm' e => inj m hm m' hm' (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2
      rw [card_product, card_univ] at h1
      have h2 : (G.card : ℝ) ≤ (G.image v).card * (Fintype.card W : ℝ) := by exact_mod_cast h1
      have h3 : (Fintype.card W : ℝ) ≤ n := by exact_mod_cast hW
      have h4 : (0 : ℝ) < n := by exact_mod_cast np
      have h5 := mul_le_mul sm h3 (Nat.cast_nonneg _) (by positivity)
      have h6 : 0 < del * (n : ℝ) ^ 2 := by positivity
      nlinarith
    rcases h with h | h | h
    all_goals
      obtain ⟨r0, r1, n1, h⟩ := h (del / 2) (by positivity)
      refine ⟨r0, r1, max n1 1, fun n hn' F hF ⟨P, dP, G, sG, big, near⟩ => ?_⟩
      have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn')
      have k1 := (le_max_left _ _).trans hn'
    · exact cnt (fun m => m.1) (fun m => m.2.1) (hn n).2.1 np (fun m hm m' hm' e e' => by by_contra ne; exact (hF.2 m (sG hm) m' (sG hm') ne).1 ⟨e, e'⟩) big
        (h n k1 P dP _ fun i hi => by obtain ⟨m, hm, rfl⟩ := mem_image.mp hi; exact (near m hm).1)
    · exact cnt (fun m => m.2.1) (fun m => m.1) (hn n).1 np (fun m hm m' hm' e e' => by by_contra ne; exact (hF.2 m (sG hm) m' (sG hm') ne).1 ⟨e', e⟩) big
        (h n k1 P dP _ fun i hi => by obtain ⟨m, hm, rfl⟩ := mem_image.mp hi; exact (near m hm).2.1)
    · exact cnt (fun m => m.2.2) (fun m => m.1) (hn n).1 np (fun m hm m' hm' e e' => by by_contra ne; exact (hF.2 m (sG hm) m' (sG hm') ne).2.1 ⟨e', e⟩) big
        (h n k1 P dP _ fun i hi => by obtain ⟨m, hm, rfl⟩ := mem_image.mp hi; exact (near m hm).2.2)
  obtain ⟨r0, r1, n1, h1⟩ := key
  obtain ⟨n2, h2⟩ := hd (min r0 (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨max n1 n2, fun n hn' F hF => ?_⟩
  by_contra hc; push Not at hc
  obtain ⟨P, dP, G, sG, big, near⟩ := h2 n ((le_max_right _ _).trans hn') F hF ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hc.le)
  have mr := min_le_left r0 (1 / 2)
  exact h1 n ((le_max_left _ _).trans hn') F hF ⟨P, dP, G, sG, big, fun m hm => ⟨(near m hm).1.trans mr, (near m hm).2.1.trans mr, (near m hm).2.2.trans mr⟩⟩

lemma ne_zero_of {v : E5} {l : Fin 5} {r : ℝ} (h : v l = r) (hr : r ≠ 0) : v ≠ 0 := fun e => hr (by rw [← h, e]; rfl)

/-- **Corollary 19.1 of P1066** -/
theorem corollary191 : Corollary191 := by
  intro R R0 A B X _ _ _ C hn bd os gap one
  have cl : ∀ l, Continuous fun v : E5 => v l := fun l => by fun_prop
  -- three compact sets of pairs
  have K := (compact_box R).prod (compact_box R)
  obtain ⟨s1, p1, q1, h1⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 0 = 0 ∧ w.2 1 = 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter (isClosed_eq ((cl 1).comp continuous_snd) continuous_const))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.2 one_ne_zero⟩) (fun w hw k hk e => hk (by
      have := congrArg (fun v : E5 => v 0) e; simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at this; linarith))
  obtain ⟨s2, p2, q2, h2⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 0 = 1 ∧ 1 / R ≤ w.2 1 - w.1 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (((cl 1).comp continuous_snd).sub ((cl 1).comp continuous_fst))))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at e0 e1
      have := hw.2.2.2; have r := one_div_pos.mpr R0
      rw [e1, show k = 1 by linarith] at this; linarith)
  obtain ⟨s3, p3, q3, h3⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.2 0 = 1 ∧ w.1 0 = 0 ∧ w.1 1 = 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter (isClosed_eq ((cl 1).comp continuous_fst) continuous_const))))
    (fun w hw => ⟨ne_zero_of hw.2.2.2 one_ne_zero, ne_zero_of hw.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have := congrArg (fun v : E5 => v 0) e; simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at this; linarith)
  refine to_few A B X C hn one fun c c0 c1 => ⟨dl c, dl_pos c0, fun r0 hr r1 => ?_⟩
  obtain ⟨n0, h⟩ := nineteen c0 (min s1 (min s2 s3)) r0 (by positivity) ((min_le_left _ _).trans_lt q1) hr r1
  refine ⟨n0, fun n hn' F hF big => h n hn' _ _ _ (C n) _ F (hn n) (os n) hF big fun m _ => ?_⟩
  obtain ⟨o1, o2, o3, o4⟩ := os n
  obtain ⟨b1, b2, b3⟩ := bd n
  have za := ne_zero_of (o1 m.1) one_ne_zero
  have zb := ne_zero_of (o2 m.2.1).2 one_ne_zero
  have zx := ne_zero_of (o3 m.2.2) one_ne_zero
  have mn : ∀ {s t : ℝ} {u v : E5}, s ≤ t → Apart t u v → Apart s u v := fun h h' => ⟨h.trans h'.1, h'.2.trans (by linarith)⟩
  exact ⟨mn (min_le_left _ _) (apart_unit za zb (h1 (C n |>.a m.1, C n |>.b m.2.1) ⟨⟨b1 _, b2 _⟩, o1 _, (o2 _).1, (o2 _).2⟩)),
    mn ((min_le_right _ _).trans (min_le_left _ _)) (apart_unit za zx (h2 (C n |>.a m.1, C n |>.x m.2.2) ⟨⟨b1 _, b3 _⟩, o1 _, o3 _, gap n _ _⟩)),
    mn ((min_le_right _ _).trans (min_le_right _ _)) (apart_unit zb zx (h3 (C n |>.b m.2.1, C n |>.x m.2.2) ⟨⟨b2 _, b3 _⟩, o3 _, (o2 _).1, (o2 _).2⟩))⟩
end Shapes.Bend
#print axioms Shapes.Bend.theorem18to20
#print axioms Shapes.Bend.corollary191
