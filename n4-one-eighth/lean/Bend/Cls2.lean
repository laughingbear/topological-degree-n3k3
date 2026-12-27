import Bend.Edge2
import Bend.Four

/-!
# P1099, section 8: a form is, on almost all `b`, one constant or one multiple of `y`; or on almost all `a` it is one constant
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- the class of the value of `f` at `u` in `W` is not null -/
def Kap {α : Type*} [MeasurableSpace α] (μ : Measure α) (W : Set α) (f : α → K) (u : α) : Prop := μ (W ∩ {u' | ap (f u') (f u)}) ≠ 0
/-- two points of the same kind: the same constant, or the same multiple of `y` -/
def Cl {α : Type*} [MeasurableSpace α] (μ : Measure α) (W : Set α) (f y : α → K) (u u' : α) : Prop :=
  (Kap μ W f u → Kap μ W f u' → ap (f u) (f u')) ∧ (¬ Kap μ W f u → ¬ Kap μ W f u' → ap (f u / y u) (f u' / y u'))

lemma ap_two {x y z : K} (h : ap x y) (h1 : s y < s z) : ap (x + z) y := h.addr h1

theorem cls_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μA : Measure α} {μB : Measure β} [IsFiniteMeasure μA] [IsFiniteMeasure μB]
    {WA : Set α} {WB : Set β} {p yA vA : α → K} {q yB vB : β → K} {τ ε lam : K} (ε0 : ε ≠ 0) (te : s (1 : K) < s (τ * ε))
    (hp : ∀ a ∈ WA, |p a| ≤ τ) (hyA : ∀ a ∈ WA, s lam ≤ s (yA a)) (hq : ∀ b ∈ WB, |q b| ≤ ε) (hyB : ∀ b ∈ WB, s (yB b) < s (ε * lam))
    (hn : ∀ b ∈ WB, μB (WB ∩ {b' | s (yB b') = s (yB b)}) = 0)
    (R : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ k l c : K, c ≠ 0 ∧ μB (WB ∩ {b | ¬ ap (vB b - k - l * q b) (c * yB b)}) ≤ δ ∧ μA (WA ∩ {a | ¬ ap (vA a - l - k * p a) (c * yA a)}) ≤ δ) :
    (∀ᵐ a ∂μA, ∀ᵐ a' ∂μA, a ∈ WA → a' ∈ WA → ap (vA a) (vA a')) ∨ ∀ᵐ u ∂μB, ∀ᵐ u' ∂μB, u ∈ WB → u' ∈ WB → Cl μB WB vB yB u u' := by
  classical
  choose k l c c0 hB hA using fun j : ℕ => R ((2 : ℝ≥0∞)⁻¹ ^ j) (pow_ne_zero _ (by simp))
  have sum : ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j ≠ ∞ := by rw [ENNReal.tsum_geometric]; simp
  have eB : ∀ᵐ b ∂μB, ∀ᶠ j in atTop, b ∉ WB ∩ {b | ¬ ap (vB b - k j - l j * q b) (c j * yB b)} := ae_eventually_notMem (ne_top_of_le_ne_top sum (ENNReal.tsum_le_tsum hB))
  have eA : ∀ᵐ a ∂μA, ∀ᶠ j in atTop, a ∉ WA ∩ {a | ¬ ap (vA a - l j - k j * p a) (c j * yA a)} := ae_eventually_notMem (ne_top_of_le_ne_top sum (ENNReal.tsum_le_tsum hA))
  -- the bend counts for some `b`
  let D : ℕ → Prop := fun j => ∃ b ∈ WB, s (l j * q b) ≤ s (k j) ∧ s (l j * q b) ≤ s (c j * yB b)
  by_cases hD : ∃ᶠ j in atTop, D j
  · left
    have cA : ∀ j, D j → ∀ a ∈ WA, ap (vA a - l j - k j * p a) (c j * yA a) → ap (vA a) (l j) := fun j ⟨b, hb, h1, h2⟩ a ha h3 => by
      have y0 : c j * yB b ≠ 0 := mul_ne_zero (c0 j) (Two.ntop (hyB b hb))
      have l0 : l j ≠ 0 := fun e => by
        rw [e, zero_mul, s_top.mpr rfl, top_le_iff, s_top] at h2; exact y0 h2
      have g1 : s (l j * ε) ≤ s (l j * q b) := s_le_of_abs (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left ((hq b hb).trans (le_abs_self _)) (abs_nonneg _))
      have g2 : s (l j) < s (k j * p a) := by
        have e1 : s (l j * ε * τ) ≤ s (k j * τ) := by rw [s_mul, s_mul (k j)]; exact add_le_add_left (g1.trans h1) _
        have e2 : s (k j * τ) ≤ s (k j * p a) := s_le_of_abs (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left ((hp a ha).trans (le_abs_self _)) (abs_nonneg _))
        have e3 : s (1 * l j) < s (τ * ε * l j) := (s_mul_lt l0).mpr te
        rw [one_mul, show τ * ε * l j = l j * ε * τ by ring] at e3
        exact e3.trans_le (e1.trans e2)
      have g3 : s (l j) < s (c j * yA a) := by
        have e1 : s (l j * ε) < s (c j * (ε * lam)) := by
          refine (g1.trans h2).trans_lt ?_
          rw [mul_comm (c j), mul_comm (c j)]; exact (s_mul_lt (c0 j)).mpr (hyB b hb)
        rw [show c j * (ε * lam) = c j * lam * ε by ring, s_mul_lt ε0] at e1
        refine e1.trans_le ?_
        rw [s_mul, s_mul]; exact add_le_add_right (hyA a ha) _
      have g4 : s (l j) < s (vA a - l j - k j * p a) := by rw [h3.size]; exact g3
      have e : vA a = (l j + (vA a - l j - k j * p a)) + k j * p a := by ring
      rw [e]; exact (ap_of_lt g4).addr g2
    filter_upwards [eA] with a h1
    filter_upwards [eA] with a' h2 ha ha'
    obtain ⟨j, h3, h4, h5⟩ := (hD.and_eventually (h1.and h2)).exists
    have g1 := cA j h3 a ha (by by_contra hc; exact h4 ⟨ha, hc⟩)
    have g2 := cA j h3 a' ha' (by by_contra hc; exact h5 ⟨ha', hc⟩)
    exact g1.trans g2.symm
  · right
    rw [not_frequently] at hD
    -- one constant or one multiple
    have ty : ∀ j, ¬ D j → ∀ᵐ b ∂μB, b ∈ WB → ap (vB b - k j - l j * q b) (c j * yB b) → ap (vB b) (k j) ∨ ap (vB b) (c j * yB b) := fun j hj => by
      have nk : μB (WB ∩ {b | s (c j * yB b) = s (k j)}) = 0 := by
        by_contra h0
        obtain ⟨b0, hb0⟩ : ∃ b, b ∈ WB ∩ {b | s (c j * yB b) = s (k j)} := by
          by_contra hc; push Not at hc
          exact h0 (by rw [Set.eq_empty_iff_forall_notMem.mpr hc]; exact measure_empty)
        refine h0 (measure_mono_null (t := WB ∩ {b' | s (yB b') = s (yB b0)}) (fun b hb => ⟨hb.1, ?_⟩) (hn b0 hb0.1))
        have : s (c j * yB b) = s (c j * yB b0) := hb.2.trans hb0.2.symm
        rw [mul_comm (c j), mul_comm (c j)] at this; exact (s_mul_eq (c0 j)).mp this
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp nk] with b h1 hb h2
      have h3 : ¬ (s (l j * q b) ≤ s (k j) ∧ s (l j * q b) ≤ s (c j * yB b)) := fun h => hj ⟨b, hb, h⟩
      have h4 : s (c j * yB b) ≠ s (k j) := fun h => h1 ⟨hb, h⟩
      have e : vB b = (k j + (vB b - k j - l j * q b)) + l j * q b := by ring
      rcases lt_or_gt_of_ne h4 with h5 | h5
      · right
        have h6 : s (c j * yB b) < s (l j * q b) := by
          by_contra h7; rw [not_lt] at h7; exact h3 ⟨h7.trans h5.le, h7⟩
        have e' : vB b = ((vB b - k j - l j * q b) + k j) + l j * q b := by ring
        rw [e']; exact (h2.addr h5).addr h6
      · left
        have h6 : s (k j) < s (l j * q b) := by
          by_contra h7; rw [not_lt] at h7; exact h3 ⟨h7, h7.trans h5.le⟩
        rw [e]; exact (ap_of_lt (by rw [h2.size]; exact h5)).addr h6
    have ty' : ∀ᵐ b ∂μB, ∀ j, ¬ D j → b ∈ WB → ap (vB b - k j - l j * q b) (c j * yB b) → ap (vB b) (k j) ∨ ap (vB b) (c j * yB b) := ae_all_iff.mpr fun j => by
      by_cases h : D j
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [ty j h] with b hb _ using hb
    -- a constant class is seen
    have kc : ∀ᵐ u ∂μB, ∀ j, u ∈ WB → ap (vB u) (k j) → Kap μB WB vB u := ae_all_iff.mpr fun j => by
      by_cases h1 : μB (WB ∩ {u | ap (vB u) (k j)}) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with u h2 h3 h4 using absurd ⟨h3, h4⟩ h2
      · exact ae_of_all _ fun u _ h2 hz => h1 (measure_mono_null (t := WB ∩ {u' | ap (vB u') (vB u)}) (fun u' hu' => ⟨hu'.1, ap.trans hu'.2 h2.symm⟩) hz)
    have co : ∀ u ∈ WB, Kap μB WB vB u → ∀ᶠ j in atTop, ap (vB u) (k j) := fun u hu h1 => by
      have lim : Tendsto (fun j : ℕ => (2 : ℝ≥0∞)⁻¹ ^ j) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
      filter_upwards [lim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h1)), hD] with j h2 h3
      by_contra h4
      have h5 : μB (WB ∩ {u' | ap (vB u') (vB u)} ∩ {b | ap (vB b - k j - l j * q b) (c j * yB b)}) ≠ 0 := fun hz => by
        refine absurd h2 (not_lt.mpr (le_trans ?_ (hB j)))
        refine measure_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with u' g1 g2
        exact ⟨g2.1, fun g3 => g1 ⟨g2, g3⟩⟩
      -- then `y` has one size there
      have lin : ∀ᵐ u' ∂μB, u' ∈ WB ∩ {u' | ap (vB u') (vB u)} ∩ {b | ap (vB b - k j - l j * q b) (c j * yB b)} → ap (vB u') (c j * yB u') := by
        filter_upwards [ty j h3] with u' g1 hu'
        exact (g1 hu'.1.1 hu'.2).resolve_left fun g3 => h4 (ap.trans (ap.symm hu'.1.2) g3)
      obtain ⟨u0, hu0, g0⟩ : ∃ u0, u0 ∈ WB ∩ {u' | ap (vB u') (vB u)} ∩ {b | ap (vB b - k j - l j * q b) (c j * yB b)} ∧ ap (vB u0) (c j * yB u0) := by
        by_contra hc; push Not at hc
        exact h5 (null_ae lin fun u' hu' g1 => hc u' hu' (g1 hu'))
      refine h5 (null_ae (lin.and (measure_eq_zero_iff_ae_notMem.mp (hn u0 hu0.1.1))) fun u' hu' ⟨g1, g2⟩ => g2 ⟨hu'.1.1, ?_⟩)
      have : ap (c j * yB u') (c j * yB u0) := (g1 hu').symm.trans ((ap.trans hu'.1.2 (ap.symm hu0.1.2)).trans g0)
      have := this.size
      rw [mul_comm (c j), mul_comm (c j)] at this; exact (s_mul_eq (c0 j)).mp this
    filter_upwards [eB, ty', kc] with u a1 a2 a3
    filter_upwards [eB, ty', kc] with u' b1 b2 b3 hu hu'
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · obtain ⟨j, h3, h4⟩ := ((co u hu h1).and (co u' hu' h2)).exists
      exact h3.trans h4.symm
    · obtain ⟨j, h3, h4, h5⟩ := (hD.and (a1.and b1)).exists
      have g1 := (a2 j h3 hu (by by_contra hc; exact h4 ⟨hu, hc⟩)).resolve_left fun g => h1 (a3 j hu g)
      have g2 := (b2 j h3 hu' (by by_contra hc; exact h5 ⟨hu', hc⟩)).resolve_left fun g => h2 (b3 j hu' g)
      have y1 := Two.ntop (hyB u hu); have y2 := Two.ntop (hyB u' hu')
      have q1 := g1.div (ap.rfl' y1); have q2 := g2.div (ap.rfl' y2)
      rw [mul_div_cancel_right₀ _ y1] at q1; rw [mul_div_cancel_right₀ _ y2] at q2
      exact q1.trans q2.symm
end Shapes.Loeb
