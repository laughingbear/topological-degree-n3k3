import Bend.Loeb
import Bend.StatementS

/-!
# From the limit back to sequences: limit laws along a subsequence
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
open Shapes.Bend

/-- one subsequence for countably many limits along the ultrafilter -/
lemma diag (a : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (h : ∀ j, Tendsto (a j) U (𝓝 (L j))) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, Tendsto (fun k => a j (ψ k)) atTop (𝓝 (L j)) := by
  have ex : ∀ k n0 : ℕ, ∃ n > n0, ∀ j ≤ k, |a j n - L j| < 1 / ((k : ℝ) + 1) := fun k n0 => by
    have h1 : ∀ j ∈ range (k + 1), ∀ᶠ n in (U : Filter ℕ), |a j n - L j| < 1 / ((k : ℝ) + 1) := fun j _ => by
      have := (Metric.tendsto_nhds.mp (h j)) (1 / ((k : ℝ) + 1)) (by positivity)
      simpa only [Real.dist_eq] using this
    obtain ⟨n, h2, h3⟩ := (((Filter.eventually_all_finset _).mpr h1).and (U_le (eventually_gt_atTop n0))).exists
    exact ⟨n, h3, fun j hj => h2 j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose g g1 g2 using ex
  let ψ : ℕ → ℕ := fun k => Nat.rec (g 0 0) (fun k r => g (k + 1) r) k
  have ψs : ∀ k, ψ (k + 1) = g (k + 1) (ψ k) := fun k => rfl
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k => by rw [ψs]; exact g1 _ _, fun j => ?_⟩
  have key : ∀ k, j ≤ k → |a j (ψ k) - L j| < 1 / ((k : ℝ) + 1) := fun k hk => by
    cases k with
    | zero => exact g2 0 0 j hk
    | succ k => rw [ψs]; exact g2 (k + 1) _ j hk
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop j] with k hk
  rw [Real.dist_eq]; exact (key k hk).le

/-- the cut-off function: `1` on `[-R, R]`, `0` outside `[-R-1, R+1]` -/
noncomputable def cut (R : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (R + 1 - |t|))
lemma cut_cont (R : ℕ) : Continuous (cut R) := by unfold cut; fun_prop
lemma cut_nn (R t) : 0 ≤ cut R t := le_max_left _ _
lemma cut_le (R t) : cut R t ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cut_one {R : ℕ} {t : ℝ} (h : |t| ≤ R) : cut R t = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma cut_zero {R : ℕ} {t : ℝ} (h : (R : ℝ) + 1 ≤ |t|) : cut R t = 0 := by
  unfold cut; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- a countable list of test functions, dense enough -/
lemma tests : ∃ p : ℕ → ℝ → ℝ, (∀ j, Continuous (p j) ∧ HasCompactSupport (p j)) ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ e > (0 : ℝ), ∃ j, ∀ t, |f t - p j t| ≤ e := by
  let q := TopologicalSpace.denseSeq C(ℝ, ℝ)
  refine ⟨fun i t => q i.unpair.1 t * cut i.unpair.2 t, fun i => ⟨(q _).continuous.mul (cut_cont _), ?_⟩, fun f hf hs e e0 => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -((i.unpair.2 : ℝ) + 1)) (b := (i.unpair.2 : ℝ) + 1)) fun t ht => ?_
    by_contra hc
    refine ht ?_
    show _ * cut _ t = 0
    rw [cut_zero, mul_zero]
    by_contra h
    exact hc (abs_le.mp (not_le.mp h).le)
  · obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ t, (R : ℝ) < |t| → f t = 0 := by
      obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
      obtain ⟨R, hR⟩ := exists_nat_ge r
      refine ⟨R, fun t ht => ?_⟩
      by_contra h
      have := hr (subset_tsupport f h)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith
    let O : Set C(ℝ, ℝ) := {g | Set.MapsTo (⇑((⟨f, hf⟩ : C(ℝ, ℝ)) - g)) (Set.Icc (-((R : ℝ) + 1)) (R + 1)) (Metric.ball 0 e)}
    have hO : IsOpen O := (ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc Metric.isOpen_ball).preimage (continuous_const.sub continuous_id)
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq C(ℝ, ℝ)).exists_mem_open hO ⟨⟨f, hf⟩, fun t _ => by simp [e0]⟩
    refine ⟨Nat.pair j R, fun t => ?_⟩
    simp only [Nat.unpair_pair]
    have e1 : f t = f t * cut R t := by
      by_cases h : |t| ≤ R
      · rw [cut_one h, mul_one]
      · rw [hR t (not_le.mp h), zero_mul]
    rw [e1, ← sub_mul, abs_mul, abs_of_nonneg (cut_nn R t)]
    by_cases h : (R : ℝ) + 1 ≤ |t|
    · rw [cut_zero h, mul_zero]; exact e0.le
    · have := hj (abs_le.mp (not_le.mp h).le)
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
      exact (mul_le_of_le_one_right (abs_nonneg _) (cut_le _ _)).trans (by simpa using this.le)

variable {P : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)]

/-- means of a test function -/
noncomputable def mean (N : ℕ → ℕ) (T : ∀ n, P n → ℝ) (F : ℝ → ℝ) (n : ℕ) : ℝ := 1 / (N n : ℝ) * ∑ y, F (T n y)

omit [∀ n, Nonempty (P n)] in
lemma mean_near {N : ℕ → ℕ} (hN : ∀ n, 0 < N n ∧ Fintype.card (P n) ≤ N n) (T : ∀ n, P n → ℝ) {F G : ℝ → ℝ} {e : ℝ} (e0 : 0 ≤ e) (h : ∀ t, |F t - G t| ≤ e) (n) : |mean N T F n - mean N T G n| ≤ e := by
  have p : (0 : ℝ) < N n := by exact_mod_cast (hN n).1
  unfold mean
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N n : ℝ))]
  have : |∑ y, (F (T n y) - G (T n y))| ≤ N n * e := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ e fun y _ => h _).trans ?_)
    rw [nsmul_eq_mul, card_univ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hN n).2) e0
  calc _ ≤ 1 / (N n : ℝ) * (N n * e) := by gcongr
    _ = e := by field_simp

/-- limits for the list give limits for all test functions -/
lemma extend {N : ℕ → ℕ} (hN : ∀ n, 0 < N n ∧ Fintype.card (P n) ≤ N n) (T : ∀ n, P n → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] {p : ℕ → ℝ → ℝ} (h1 : ∀ j, Continuous (p j) ∧ HasCompactSupport (p j))
    (h2 : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ e > (0 : ℝ), ∃ j, ∀ t, |f t - p j t| ≤ e) {ψ : ℕ → ℕ}
    (h : ∀ j, Tendsto (fun k => mean N T (p j) (ψ k)) atTop (𝓝 (∫ t, p j t ∂μ))) (f : ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun k => mean N T f (ψ k)) atTop (𝓝 (∫ t, f t ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro e e0
  set M := μ.real Set.univ
  have M0 : 0 ≤ M := measureReal_nonneg
  obtain ⟨j, hj⟩ := h2 f hf hs (e / (3 * (M + 1))) (by positivity)
  obtain ⟨k0, hk⟩ := (Metric.tendsto_atTop.mp (h j)) (e / 3) (by positivity)
  refine ⟨k0, fun k hk' => ?_⟩
  have a1 := mean_near hN T (by positivity) hj (ψ k)
  have a2 := hk k hk'
  have a3 : |∫ t, f t ∂μ - ∫ t, p j t ∂μ| ≤ e / (3 * (M + 1)) * M := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport hs) ((h1 j).1.integrable_of_hasCompactSupport (h1 j).2)]
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => f t - p j t) (C := e / (3 * (M + 1))) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hj t)
    rwa [Real.norm_eq_abs] at this
  have a4 : e / (3 * (M + 1)) ≤ e / 3 := div_le_div_of_nonneg_left e0.le (by norm_num) (by linarith)
  have a5 : e / (3 * (M + 1)) * M < e / 3 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Real.dist_eq] at a2 ⊢
  have e1 := abs_le.mp a1; have e2 := abs_lt.mp a2; have e3 := abs_le.mp a3
  exact abs_lt.mpr ⟨by linarith [e1.1, e2.1, e3.2], by linarith [e1.2, e2.2, e3.1]⟩

/-- **the law of the standard parts** -/
theorem law (w : Wt P) (T : ∀ n, P n → ℝ) {W : Set (Pt P)} (hW : loeb w W ≠ 0) (fin : ∀ x ∈ W, ∃ R : ℕ, ∀ᶠ n in (U : Filter ℕ), |T n (x n)| ≤ R)
    (cl : ∀ x ∈ W, loeb w {y | ∀ R : ℕ, ∀ᶠ n in (U : Filter ℕ), R * |T n (y n) - T n (x n)| < 1} = 0) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ PointMasses μ ∧ ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → Tendsto (fun n => ∑ a, w.v n a * F (T n a)) U (𝓝 (∫ t, F t ∂μ)) := by
  classical
  let FR : ℕ → Set (Pt P) := fun R => int fun n => {a | |T n a| ≤ R}
  let Fi : Set (Pt P) := ⋃ R, FR R
  have mFR : ∀ R, MeasurableSet (FR R) := fun R => meas_int _
  have mFi : MeasurableSet Fi := MeasurableSet.iUnion mFR
  let h : Pt P → ℝ := fun x => if x ∈ Fi then ulim fun n => T n (x n) else 0
  have hh : ∀ x ∈ Fi, Tendsto (fun n => T n (x n)) U (𝓝 (h x)) := fun x hx => by
    obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hx
    simp only [h, if_pos hx]
    exact ulim_spec (C := R) hR
  have mh : Measurable h := by
    let g : ℕ → Pt P → ℝ := fun R x => ulim fun n => (max (-(R + 1 : ℝ)) (min (R + 1 : ℝ) (T n (x n))) + (R + 1)) / (2 * (R + 1))
    have mg : ∀ R, Measurable (g R) := fun R => by
      have R0 : (0 : ℝ) < R + 1 := by positivity
      refine ulim_meas (fun n a => (max (-(R + 1 : ℝ)) (min (R + 1 : ℝ) (T n a)) + (R + 1)) / (2 * (R + 1))) (fun n a => ?_) fun n a => ?_
      · have := le_max_left (-(R + 1 : ℝ)) (min (R + 1 : ℝ) (T n a))
        exact div_nonneg (by linarith) (by positivity)
      · have : max (-(R + 1 : ℝ)) (min (R + 1 : ℝ) (T n a)) ≤ R + 1 := max_le (by linarith) (min_le_left _ _)
        rw [div_le_one (by positivity)]; linarith
    refine measurable_of_tendsto_metrizable (f := fun R => (FR R).indicator fun x => g R x * (2 * (R + 1)) - (R + 1)) (fun R => (((mg R).mul_const _).sub_const _).indicator (mFR R)) ?_
    rw [tendsto_pi_nhds]
    intro x
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ Fi
    · obtain ⟨R0, hR⟩ := Set.mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop R0] with R hR'
      have hxR : x ∈ FR R := Eventually.mono (show ∀ᶠ n in (U : Filter ℕ), |T n (x n)| ≤ R0 from hR) fun n hn => hn.trans (by exact_mod_cast hR')
      rw [Set.indicator_of_mem hxR]
      have : g R x = (h x + (R + 1)) / (2 * (R + 1)) := by
        refine ulim_eq ((((hh x hx).add_const ((R : ℝ) + 1)).div_const (2 * ((R : ℝ) + 1))).congr' ?_)
        filter_upwards [show ∀ᶠ n in (U : Filter ℕ), |T n (x n)| ≤ R from hxR] with n hn
        obtain ⟨h1, h2⟩ := abs_le.mp hn
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [this]; field_simp; ring
    · refine Eventually.of_forall fun R => ?_
      show h x = (FR R).indicator (fun x => g R x * (2 * (R + 1)) - (R + 1)) x
      rw [Set.indicator_of_notMem fun h' => hx (Set.mem_iUnion.mpr ⟨R, h'⟩)]
      simp only [h, if_neg hx]
  let μ : Measure ℝ := ((loeb w).restrict Fi).map h
  have base : ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) → Tendsto (fun n => ∑ a, w.v n a * F (T n a)) U (𝓝 (∫ t, F t ∂μ)) := fun F hF hs h0 h1 => by
    have e1 : ∫ t, F t ∂μ = ∫ x : Pt P, (ulim fun n => F (T n (x n))) ∂(loeb w) := by
      rw [integral_map mh.aemeasurable hF.aestronglyMeasurable, ← integral_indicator mFi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Fi
      · simp only [Set.indicator_of_mem hx]
        exact (ulim_eq ((hF.tendsto _).comp (hh x hx))).symm
      · simp only [Set.indicator_of_notMem hx]
        obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
        obtain ⟨R, hR⟩ := exists_nat_ge r
        refine (ulim_eq (tendsto_const_nhds.congr' ?_)).symm
        have : ∀ᶠ n in (U : Filter ℕ), ¬ |T n (x n)| ≤ R := Ultrafilter.eventually_not.mpr fun h' => hx (Set.mem_iUnion.mpr ⟨R, h'⟩)
        filter_upwards [this] with n hn
        by_contra hc
        have := hr (subset_tsupport F (Ne.symm hc))
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
        exact hn (this.trans hR)
    rw [e1, ulim_integral w (fun n a => F (T n a)) (fun _ _ => h0 _) fun _ _ => h1 _]
    refine ulim_spec (C := 1) (Eventually.of_forall fun n => ?_)
    rw [abs_of_nonneg (sum_nonneg fun a _ => mul_nonneg (w.nn n a) (h0 _))]
    exact (sum_le_sum fun a _ => mul_le_of_le_one_right (w.nn n a) (h1 _)).trans (w.le n)
  refine ⟨μ, by simp only [μ]; infer_instance, ?_, fun F hF hs => ?_⟩
  · rintro ⟨Q, cQ, hQ⟩
    haveI : Countable Q := cQ.to_subtype
    refine hW (measure_mono_null (t := Fi ∩ h ⁻¹' Qᶜ ∪ ⋃ q : Q, W ∩ h ⁻¹' {q.1} ∩ Fi) (fun x hx => ?_) (measure_union_null ?_ (measure_iUnion_null fun q => ?_)))
    · have hxF : x ∈ Fi := by obtain ⟨R, hR⟩ := fin x hx; exact Set.mem_iUnion.mpr ⟨R, hR⟩
      by_cases h' : h x ∈ Q
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨h x, h'⟩, ⟨hx, rfl⟩, hxF⟩)
      · exact Or.inl ⟨hxF, h'⟩
    · have : μ Qᶜ = loeb w (h ⁻¹' Qᶜ ∩ Fi) := by
        simp only [μ]
        rw [Measure.map_apply mh cQ.measurableSet.compl, Measure.restrict_apply (mh cQ.measurableSet.compl)]
      rw [Set.inter_comm, ← this]; exact hQ
    · by_cases ne : (W ∩ h ⁻¹' {q.1} ∩ Fi).Nonempty
      · obtain ⟨x, ⟨hx, hxq⟩, hxF⟩ := ne
        refine measure_mono_null (t := {y | ∀ R : ℕ, ∀ᶠ n in (U : Filter ℕ), R * |T n (y n) - T n (x n)| < 1}) (fun y hy R => ?_) (cl x hx)
        have e : h y = h x := hy.1.2.trans (hxq : h x = q.1).symm
        have t1 := ((hh y hy.2).sub (hh x hxF)).abs
        rw [e, sub_self, abs_zero] at t1
        have t2 := t1.const_mul (R : ℝ)
        rw [mul_zero] at t2
        exact t2.eventually (gt_mem_nhds one_pos)
      · rw [Set.not_nonempty_iff_eq_empty.mp ne]; exact measure_empty
  · obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hF
    set M' := |M| + 1 with hM'
    have M0 : 0 < M' := by positivity
    have hM1 : ∀ t, |F t| ≤ M' := fun t => by have := hM t; rw [Real.norm_eq_abs] at this; have := le_abs_self M; linarith
    have b1 := base (fun t => max (F t) 0 / M') (by fun_prop) (hs.comp_left (g := fun z => max z 0 / M') (by simp)) (fun t => by positivity) fun t => by
      rw [div_le_one M0]; exact max_le ((le_abs_self _).trans (hM1 t)) M0.le
    have b2 := base (fun t => max (-F t) 0 / M') (by fun_prop) (hs.comp_left (g := fun z => max (-z) 0 / M') (by simp)) (fun t => by positivity) fun t => by
      rw [div_le_one M0]; exact max_le ((neg_le_abs _).trans (hM1 t)) M0.le
    haveI : IsFiniteMeasure μ := by simp only [μ]; infer_instance
    have e0 : ∀ z : ℝ, z = M' * (max z 0 / M') - M' * (max (-z) 0 / M') := fun z => by
      rw [mul_div_cancel₀ _ M0.ne', mul_div_cancel₀ _ M0.ne']
      rcases le_total z 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    have i1 : Integrable (fun t => max (F t) 0 / M') μ := Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.comp_left (g := fun z => max z 0 / M') (by simp))
    have i2 : Integrable (fun t => max (-F t) 0 / M') μ := Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.comp_left (g := fun z => max (-z) 0 / M') (by simp))
    have e1 : ∫ t, F t ∂μ = M' * ∫ t, max (F t) 0 / M' ∂μ - M' * ∫ t, max (-F t) 0 / M' ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (i2.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun t => e0 (F t))
    rw [e1]
    refine ((b1.const_mul M').sub (b2.const_mul M')).congr fun n => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [e0 (F (T n a))]
    ring
end Shapes.Loeb
#print axioms Shapes.Loeb.law
