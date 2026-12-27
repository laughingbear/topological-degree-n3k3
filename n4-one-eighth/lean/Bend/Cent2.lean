import Bend.Cen2

/-!
# P1088, P1099: one centre for each hub (Lemma 6 of P1099), without order and without a third member
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-! ### a measure lemma -/
section atoms
variable {M : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]

/-- sets that are nested or disjoint and separate almost all pairs: one of them is as small as we like -/
lemma atoms (W : Wt M) {G : Set (Pt M)} (mG : MeasurableSet G) (I : ℕ → Set (Pt M)) (mI : ∀ i, MeasurableSet (I i)) (IG : ∀ i, I i ⊆ G)
    (lam : ∀ i j, loeb W (I i ∩ I j) = 0 ∨ loeb W (I i \ I j) = 0 ∨ loeb W (I j \ I i) = 0)
    (sep : ∀ᵐ m ∂(loeb W), ∀ᵐ m' ∂(loeb W), m ∈ G → m' ∈ G → ∃ i, ¬ (m ∈ I i ↔ m' ∈ I i)) {δ : ℝ≥0∞} (δ0 : δ ≠ 0) : ∃ i, loeb W (I i) ≤ δ := by
  classical
  by_contra hc; push Not at hc
  have m1 : ∀ i, MeasurableSet {p : Pt fun n => M n × M n | mp (fun _ q => q.1) p ∈ I i} := fun i => meas_mp (fun n (q : M n × M n) => q.1) (mI i)
  have m2 : ∀ i, MeasurableSet {p : Pt fun n => M n × M n | mp (fun _ q => q.2) p ∈ I i} := fun i => meas_mp (fun n (q : M n × M n) => q.2) (mI i)
  let G2 : Set (Pt fun n => M n × M n) := {p | mp (fun _ q => q.1) p ∈ G} ∩ {p | mp (fun _ q => q.2) p ∈ G}
  have mG2 : MeasurableSet G2 := (meas_mp (fun n (q : M n × M n) => q.1) mG).inter (meas_mp (fun n (q : M n × M n) => q.2) mG)
  let E : ℕ → Set (Pt fun n => M n × M n) := fun i => {p | mp (fun _ q => q.1) p ∈ I i ↔ mp (fun _ q => q.2) p ∈ I i}
  have mE : ∀ i, MeasurableSet (E i) := fun i => (m1 i).iff (m2 i)
  let V : ℕ → Set (Pt fun n => M n × M n) := fun J => G2 ∩ ⋂ i ∈ Finset.range (J + 1), E i
  have mV : ∀ J, MeasurableSet (V J) := fun J => mG2.inter (Finset.measurableSet_biInter _ fun i _ => mE i)
  have anti : Antitone V := fun a b hab => Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left fun i hi => by
    simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢; omega)
  have nul : loeb (prW W W) (⋂ J, V J) = 0 := by
    refine ((sl1 W W).null (MeasurableSet.iInter mV)).mpr ?_
    filter_upwards [sep] with m hm
    rw [sl1_at W W m (MeasurableSet.iInter mV)]
    refine null_ae hm fun m' h1 h2 => ?_
    have h3 := fun J => Set.mem_iInter.mp h1 J
    obtain ⟨i, hi⟩ := h2 (h3 0).1.1 (h3 0).1.2
    exact hi (Set.mem_iInter₂.mp (h3 i).2 i (Finset.mem_range.mpr (Nat.lt_succ_self i)))
  have lim := tendsto_measure_iInter_atTop (μ := loeb (prW W W)) (fun J => (mV J).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [nul] at lim
  obtain ⟨J, hJ⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < δ * δ from pos_iff_ne_zero.mpr (mul_ne_zero δ0 δ0)))).exists
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (J + 1)) (fun i => loeb W (I i)) ⟨0, by simp⟩
  -- the smallest set is not cut
  have pat : ∀ i ∈ Finset.range (J + 1), (∀ᵐ m ∂(loeb W), m ∈ I j → m ∉ I i) ∨ ∀ᵐ m ∂(loeb W), m ∈ I j → m ∈ I i := fun i hi => by
    rcases lam j i with h | h | h
    · left; filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with m h1 h2 h3 using h1 ⟨h2, h3⟩
    · right; filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with m h1 h2; by_contra h3; exact h1 ⟨h2, h3⟩
    · right
      have e : loeb W (I j \ I i) = 0 := by
        have h1 : loeb W (I i) = loeb W (I i ∩ I j) := by rw [← measure_inter_add_sdiff (I i) (mI j), h, add_zero]
        have h2 := measure_inter_add_sdiff (μ := loeb W) (I j) (mI i)
        have h3 : loeb W (I j) ≤ loeb W (I j ∩ I i) := (hmin i hi).trans (by rw [h1, Set.inter_comm])
        by_contra h4
        have : loeb W (I j ∩ I i) < loeb W (I j ∩ I i) + loeb W (I j \ I i) := ENNReal.lt_add_right (measure_ne_top _ _) h4
        rw [h2] at this; exact absurd h3 (not_le.mpr this)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with m h1 h2; by_contra h3; exact h1 ⟨h2, h3⟩
  have same : ∀ᵐ m ∂(loeb W), ∀ i ∈ Finset.range (J + 1), m ∈ I j → (m ∈ I i ↔ (∀ᵐ m ∂(loeb W), m ∈ I j → m ∈ I i)) := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    rcases pat i hi with h | h
    · filter_upwards [h] with m h1 h2
      refine ⟨fun h3 => absurd h3 (h1 h2), fun h3 => absurd ?_ (hc j).ne_bot⟩
      exact null_ae (h.and h3) fun m hm h4 => h4.1 hm (h4.2 hm)
    · filter_upwards [h] with m h1 h2 using ⟨fun _ => h, fun _ => h1 h2⟩
  have big : δ * δ ≤ loeb (prW W W) (V J) := by
    rw [← ((sl1 W W).fub (mV J)).2]
    calc δ * δ ≤ loeb W (I j) * loeb W (I j) := mul_le_mul' (hc j).le (hc j).le
      _ = ∫⁻ m, (I j).indicator (fun _ => loeb W (I j)) m ∂(loeb W) := by rw [lintegral_indicator (mI j), lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [same] with m hm
        by_cases h1 : m ∈ I j
        · rw [Set.indicator_of_mem h1, sl1_at W W m (mV J)]
          refine measure_mono_ae ?_
          filter_upwards [same] with m' hm' h2
          refine ⟨⟨IG j h1, IG j h2⟩, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          exact (hm i hi h1).trans (hm' i hi h2).symm
        · rw [Set.indicator_of_notMem h1]; exact zero_le)
  exact absurd hJ (not_lt.mpr big)
end atoms

namespace Two
variable {Y : Two} {v : Fin 5 → K} {Λ : Subfield K} {x : Pt Y.X} {k l : K}

/-- **near**: at the point `(k, l)` two members are not farther than their distance -/
def Nr (Y : Two) (v : Fin 5 → K) (x : Pt Y.X) (k l : K) (m m' : Pt Y.M) : Prop :=
  let d := min (s (Y.eA v k l (Y.pA m) - Y.eA v k l (Y.pA m'))) (s (Y.t x * (Y.eB v k l (Y.pB m) - Y.eB v k l (Y.pB m'))))
  d ≤ s (Y.eA v k l (Y.pA m)) ∧ d ≤ s (Y.eA v k l (Y.pA m')) ∧ d ≤ s (Y.t x * Y.eB v k l (Y.pB m)) ∧ d ≤ s (Y.t x * Y.eB v k l (Y.pB m'))

/-- the form does not vanish at two `a` and one `b`, after any shift -/
def ND (Y : Two) (v : Fin 5 → K) : Prop := ∀ (y y' : Pt Y.A) (z : Pt Y.B), ¬ eqv y y' → ∀ k l, ¬ (Y.eA v k l y = 0 ∧ Y.eA v k l y' = 0 ∧ Y.eB v k l z = 0)

/-- the members near the centre `(k, l)` -/
def In (Y : Two) (v : Fin 5 → K) (x : Pt Y.X) (k l : K) : Set (Pt Y.M) := Y.G ∩ {m | s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m))}
lemma mIn (v x k l) : MeasurableSet (Y.In v x k l) := Y.mG.inter (meas_sle (Int.const _) ((Y.iA v k l).comp Y.a))

lemma ne_ae (y : Pt Y.A) (x : Pt Y.X) : ∀ᵐ m ∂Y.kx x, ¬ eqv y (Y.pA m) := by
  have h := (Y.kx_a x {z | ∀ᶠ n in (U : Filter ℕ), z n = y n}).trans_eq (uni_point Y.Z Y.cA y)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)] with m hm h1 using hm h1.symm

/-- **two members are separated** -/
theorem At.sep (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (nd : Y.ND v) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, ∀ᵐ m' ∂Y.kx x, m ∈ Y.G → m' ∈ Y.G → Y.Nr v x k l m m' → ∃ k' ∈ Λ, ∃ l' ∈ Λ, ¬ (m ∈ Y.In v x k' l' ↔ m' ∈ Y.In v x k' l') := by
  classical
  haveI := hΛ.ct.to_subtype
  -- both far
  let S : Set (Pt fun n => Y.M n × Y.M n) := ⋃ k' : Λ, ⋃ l' : Λ, {p | ¬ (mp (fun _ q => q.1) p ∈ Y.In v x k' l' ↔ mp (fun _ q => q.2) p ∈ Y.In v x k' l')}
  have m1 : ∀ {T : Set (Pt Y.M)}, MeasurableSet T → MeasurableSet {p : Pt fun n => Y.M n × Y.M n | mp (fun _ q => q.1) p ∈ T} := fun hT => meas_mp (fun n (q : Y.M n × Y.M n) => q.1) hT
  have m2 : ∀ {T : Set (Pt Y.M)}, MeasurableSet T → MeasurableSet {p : Pt fun n => Y.M n × Y.M n | mp (fun _ q => q.2) p ∈ T} := fun hT => meas_mp (fun n (q : Y.M n × Y.M n) => q.2) hT
  have mS : MeasurableSet S := MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun l' => ((m1 (mIn _ _ _ _)).iff (m2 (mIn _ _ _ _))).compl
  let O : Set (Pt Y.M) := Y.G ∩ {m | s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x)}
  have mO : MeasurableSet O := Y.mG.inter (meas_slt ((Y.iA v k l).comp Y.a) (Int.const _))
  let E : Set (Pt fun n => Y.M n × Y.M n) := ({p | mp (fun _ q => q.1) p ∈ O} ∩ {p | mp (fun _ q => q.2) p ∈ O} ∩
    {p | s (Y.eA v k l (Y.pA (mp (fun _ q => q.2) p))) < s (Y.eA v k l (Y.pA (mp (fun _ q => q.1) p)))})ᶜ ∪ S
  have mE : MeasurableSet E := (((m1 mO).inter (m2 mO)).inter (meas_slt (((Y.iA v k l).comp Y.a).comp (fun n (q : Y.M n × Y.M n) => q.2)) (((Y.iA v k l).comp Y.a).comp (fun n (q : Y.M n × Y.M n) => q.1)))).compl.union mS
  have half : ∀ m : Pt Y.M, ∀ᵐ m' ∂Y.kx x, pr m m' ∈ E := fun m => by
    filter_upwards [h.betw hΛ hk hl (Y.eA v k l (Y.pA m))] with m' h1
    by_cases h2 : (m ∈ O ∧ m' ∈ O) ∧ s (Y.eA v k l (Y.pA m')) < s (Y.eA v k l (Y.pA m))
    · right
      obtain ⟨c, hc, h3, h4⟩ := (h1 h2.1.2.1 h2.1.2.2).2 h2.2
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Set.mem_iUnion.mpr ⟨⟨l + c, add_mem hl hc⟩, ?_⟩⟩
      have eX' : s (Y.eX v k (l + c) x) = s c := by
        have : Y.eX v k (l + c) x = -c + Y.eX v k l x := by unfold eX; ring
        rw [this]; exact (ap_of_lt (by rw [s_neg]; exact h3.trans h2.1.1.2)).size.trans (s_neg c)
      have ea : ∀ y, Y.eA v k (l + c) y = -c + Y.eA v k l y := fun y => by unfold eA; ring
      intro h5
      have i1 : m ∈ Y.In v x k (l + c) := ⟨h2.1.1.1, by
        show s (Y.eX v k (l + c) x) ≤ s (Y.eA v k (l + c) (Y.pA m))
        rw [eX', ea]; exact s_add (s_neg c).ge h3.le⟩
      have i2 : s (Y.eX v k (l + c) x) ≤ s (Y.eA v k (l + c) (Y.pA m')) := (h5.mp i1).2
      rw [eX', ea, add_comm, (ap_of_lt (by rw [s_neg]; exact h4)).size] at i2
      exact absurd h4 (not_lt.mpr i2)
    · exact Or.inl h2
  have half' := ae_swap (Y.H.at x) (Y.H.at x) mE (ae_of_all _ half)
  -- both near
  have near : ∀ᵐ m ∂Y.kx x, ∀ᵐ m' ∂Y.kx x, m ∈ Y.In v x k l → m' ∈ Y.In v x k l → ¬ Y.Nr v x k l m m' := by
    by_cases x0 : Y.eX v k l x = 0
    · filter_upwards [h.out_a hΛ hk hl] with m h1
      filter_upwards [ne_ae (Y.pA m) x] with m' h2 h3 h4 _
      have z : ∀ {y : K}, s (Y.eX v k l x) ≤ s y → y = 0 := fun hy => by rw [x0, s_top.mpr rfl, top_le_iff, s_top] at hy; exact hy
      have b0 : Y.t x * Y.eB v k l (Y.pB m) = 0 := z (not_lt.mp fun h5 => absurd (h1 h3.1 h5) (not_lt.mpr h3.2))
      exact nd _ _ (Y.pB m) h2 k l ⟨z h3.2, z h4.2, (mul_eq_zero.mp b0).resolve_left (Y.tp x).ne'⟩
    · have fin : ∀ m m', m ∈ Y.G → min (s (Y.eA v k l (Y.pA m))) (s (Y.t x * Y.eB v k l (Y.pB m))) ≤ s (Y.eX v k l x) →
          s (Y.eX v k l x) < s (Y.eA v k l (Y.pA m) - Y.eA v k l (Y.pA m')) → s (Y.eX v k l x) < s (Y.t x * (Y.eB v k l (Y.pB m) - Y.eB v k l (Y.pB m'))) → ¬ Y.Nr v x k l m m' := fun m m' _ h1 h2 h3 h4 => by
        have h5 := (lt_min h2 h3).trans_le (le_min h4.1 h4.2.2.1)
        exact absurd h5 (not_lt.mpr h1)
      rcases h.flat hΛ hk hl x0 with h1 | h1
      · filter_upwards [h1, h.f1 hΛ hk hl] with m h2 h3
        filter_upwards [h1] with m' h4 h5 h6
        obtain ⟨p1, p2⟩ := h2 h5.1 h5.2; obtain ⟨p3, p4⟩ := h4 h6.1 h6.2
        refine fin m m' h5.1 (h3 h5.1) ?_ ?_
        · rw [← sub_sub_sub_cancel_right _ _ (Y.eX v k l x)]; exact s_sub' p2 p4
        · rw [mul_sub]; exact s_sub' p1 p3
      · filter_upwards [h1, h.f1 hΛ hk hl] with m h2 h3
        filter_upwards [h1] with m' h4 h5 h6
        obtain ⟨p1, p2⟩ := h2 h5.1 h5.2; obtain ⟨p3, p4⟩ := h4 h6.1 h6.2
        refine fin m m' h5.1 (h3 h5.1) ?_ ?_
        · exact s_sub' p1 p3
        · rw [mul_sub, ← sub_sub_sub_cancel_right _ _ (Y.eX v k l x)]; exact s_sub' p2 p4
  have half2 : ∀ᵐ m ∂Y.kx x, ∀ᵐ m' ∂Y.kx x, pr m' m ∈ E := half'
  filter_upwards [half2, near] with m h1 h2
  filter_upwards [h1, half m, h2, h.betw hΛ hk hl (Y.eA v k l (Y.pA m))] with m' h1 h3 h2 h4 g g' hN
  by_contra hc
  have nS : ∀ p : Pt fun n => Y.M n × Y.M n, (p = pr m m' ∨ p = pr m' m) → p ∉ S := fun p hp h5 => by
    obtain ⟨k', h6⟩ := Set.mem_iUnion.mp h5; obtain ⟨l', h6⟩ := Set.mem_iUnion.mp h6
    rcases hp with rfl | rfl
    · exact hc ⟨k', k'.2, l', l'.2, h6⟩
    · exact hc ⟨k', k'.2, l', l'.2, fun h7 => h6 h7.symm⟩
  by_cases i1 : m ∈ Y.In v x k l <;> by_cases i2 : m' ∈ Y.In v x k l
  · exact h2 i1 i2 hN
  · exact hc ⟨k, hk, l, hl, fun h5 => i2 (h5.mp i1)⟩
  · exact hc ⟨k, hk, l, hl, fun h5 => i1 (h5.mpr i2)⟩
  · have o1 : m ∈ O := ⟨g, show s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) from lt_of_not_ge fun h5 => i1 ⟨g, h5⟩⟩
    have o2 : m' ∈ O := ⟨g', show s (Y.eA v k l (Y.pA m')) < s (Y.eX v k l x) from lt_of_not_ge fun h5 => i2 ⟨g', h5⟩⟩
    rcases lt_or_gt_of_ne (h4 g' o2.2).1 with h5 | h5
    · exact (h3.resolve_right (nS _ (Or.inl rfl))) ⟨⟨o1, o2⟩, h5⟩
    · exact (h1.resolve_right (nS _ (Or.inr rfl))) ⟨⟨o2, o1⟩, h5⟩

/-- **nested or disjoint** -/
lemma At.lam (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) {k' l' : K} (hk : k ∈ Λ) (hl : l ∈ Λ) (hk' : k' ∈ Λ) (hl' : l' ∈ Λ) :
    Y.kx x (Y.In v x k l ∩ Y.In v x k' l') = 0 ∨ Y.kx x (Y.In v x k l \ Y.In v x k' l') = 0 ∨ Y.kx x (Y.In v x k' l' \ Y.In v x k l) = 0 := by
  -- one common member gives the inclusion
  have key : ∀ {k l k' l' : K}, k ∈ Λ → l ∈ Λ → k' ∈ Λ → l' ∈ Λ → s (Y.eX v k' l' x) ≤ s (Y.eX v k l x) → Y.kx x (Y.In v x k l ∩ Y.In v x k' l') ≠ 0 → Y.kx x (Y.In v x k l \ Y.In v x k' l') = 0 :=
      fun {k l k' l'} hk hl hk' hl' le h0 => by
    obtain ⟨m, ⟨hm1, hm2⟩, p1, p2, p3⟩ : ∃ m, m ∈ Y.In v x k l ∩ Y.In v x k' l' ∧ m ∈ Y.R v Λ x ∧ s (Y.eX v k l x) ≤ s (Y.t x * Y.eB v k l (Y.pB m)) ∧ s (Y.eX v k' l' x) ≤ s (Y.t x * Y.eB v k' l' (Y.pB m)) := by
      by_contra hc
      refine h0 (null_ae (h.ae.and ((h.out_a hΛ hk hl).and (h.out_a hΛ hk' hl'))) fun m hm ⟨h1, h2, h3⟩ => hc ⟨m, hm, h1 hm.1.1, ?_, ?_⟩)
      · exact not_lt.mp fun h4 => absurd (h2 hm.1.1 h4) (not_lt.mpr hm.1.2)
      · exact not_lt.mp fun h4 => absurd (h3 hm.1.1 h4) (not_lt.mpr hm.2.2)
    obtain ⟨t0, q2, q3, q4, q5⟩ := R.bd p1
    set σ := s (Y.eX v k' l' x) with hσ
    have at' : ∀ y, |Y.a2 y| ≤ Y.τ → |Y.a2 y| ≤ |Y.t x| := fun y hy => hy.trans (by rw [abs_of_pos t0]; linarith [Y.τ0])
    have r1 : σ ≤ s ((l' - l) + (k' - k) * Y.a2 (Y.pA m)) := by
      rw [show (l' - l) + (k' - k) * Y.a2 (Y.pA m) = Y.eA v k l (Y.pA m) - Y.eA v k' l' (Y.pA m) by unfold eA; ring]
      exact s_sub (le.trans hm1.2) hm2.2
    have r2 : σ ≤ s (Y.t x * ((k' - k) + (l' - l) * Y.b1 (Y.pB m))) := by
      rw [show Y.t x * ((k' - k) + (l' - l) * Y.b1 (Y.pB m)) = Y.t x * Y.eB v k l (Y.pB m) - Y.t x * Y.eB v k' l' (Y.pB m) by unfold eB; ring]
      exact s_sub (le.trans p2) p3
    have r3 : σ ≤ s (Y.a2 (Y.pA m) * ((k' - k) + (l' - l) * Y.b1 (Y.pB m))) := r2.trans (s_le_of_abs (by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (at' _ q4) (abs_nonneg _)))
    have ab : |Y.a2 (Y.pA m) * Y.b1 (Y.pB m)| ≤ 1 / 2 := by
      rw [abs_mul]
      calc _ ≤ Y.τ * Y.ε := mul_le_mul q4 q5 (abs_nonneg _) Y.τ0.le
        _ ≤ 1 / 2 := by have := te_small t0 q2 q3 Y.ε0; linarith
    have r4 : σ ≤ s (l' - l) := by
      have e : (l' - l) * (1 - Y.a2 (Y.pA m) * Y.b1 (Y.pB m)) = ((l' - l) + (k' - k) * Y.a2 (Y.pA m)) - Y.a2 (Y.pA m) * ((k' - k) + (l' - l) * Y.b1 (Y.pB m)) := by ring
      have h1 : σ ≤ s ((l' - l) * (1 - Y.a2 (Y.pA m) * Y.b1 (Y.pB m))) := by rw [e]; exact s_sub r1 r3
      have h2 : s ((l' - l) * (1 - Y.a2 (Y.pA m) * Y.b1 (Y.pB m))) ≤ s ((l' - l) / 2) := s_le_of_abs (by
        rw [abs_mul, abs_div, abs_two, div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact le_trans (by linarith [(abs_le.mp ab).2]) (le_abs_self _))
      have h3 : σ ≤ s ((l' - l) / 2 + (l' - l) / 2) := s_add (h1.trans h2) (h1.trans h2)
      rwa [add_halves] at h3
    have r5 : ∀ y, |Y.a2 y| ≤ Y.τ → σ ≤ s ((k' - k) * Y.a2 y) := fun y hy => by
      have h1 : σ ≤ s ((l' - l) * (Y.t x * Y.b1 (Y.pB m))) := r4.trans (s_le_of_abs (by
        rw [abs_mul, abs_mul, abs_of_pos t0]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        nlinarith [abs_nonneg (Y.b1 (Y.pB m))]))
      have h2 : σ ≤ s ((k' - k) * Y.t x) := by
        rw [show (k' - k) * Y.t x = Y.t x * ((k' - k) + (l' - l) * Y.b1 (Y.pB m)) - (l' - l) * (Y.t x * Y.b1 (Y.pB m)) by ring]; exact s_sub r2 h1
      exact h2.trans (s_le_of_abs (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (at' y hy) (abs_nonneg _)))
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro m' ⟨h1, h2⟩
    refine h2 ⟨h1.1, ?_⟩
    show σ ≤ s (Y.eA v k' l' (Y.pA m'))
    rw [show Y.eA v k' l' (Y.pA m') = Y.eA v k l (Y.pA m') - (l' - l) - (k' - k) * Y.a2 (Y.pA m') by unfold eA; ring]
    exact s_sub (s_sub (le.trans h1.2) r4) (r5 _ (Y.aτ m' h1.1))
  by_cases h0 : Y.kx x (Y.In v x k l ∩ Y.In v x k' l') = 0
  · exact Or.inl h0
  rcases le_total (s (Y.eX v k' l' x)) (s (Y.eX v k l x)) with h1 | h1
  · exact Or.inr (Or.inl (key hk hl hk' hl' h1 h0))
  · exact Or.inr (Or.inr (key hk' hl' hk hl h1 (by rwa [Set.inter_comm])))

/-- **one centre for the hub** -/
theorem At.centre (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (nd : Y.ND v)
    (hN : ∀ᵐ m ∂Y.kx x, ∀ᵐ m' ∂Y.kx x, m ∈ Y.G → m' ∈ Y.G → ∃ k ∈ Λ, ∃ l ∈ Λ, Y.Nr v x k l m m') {δ : ℝ≥0∞} (δ0 : δ ≠ 0) :
    ∃ k ∈ Λ, ∃ l ∈ Λ, Y.kx x (Y.In v x k l) ≤ δ := by
  haveI := hΛ.ct.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Λ × Λ)
  obtain ⟨i, hi⟩ := atoms (Y.H.at x) Y.mG (fun i => Y.In v x (e i).1 (e i).2) (fun i => mIn _ _ _ _) (fun i => Set.inter_subset_left)
    (fun i j => h.lam hΛ (e i).1.2 (e i).2.2 (e j).1.2 (e j).2.2) (by
      have a1 : ∀ᵐ m ∂Y.kx x, ∀ k l : Λ, ∀ᵐ m' ∂Y.kx x, m ∈ Y.G → m' ∈ Y.G → Y.Nr v x k l m m' → ∃ k' ∈ Λ, ∃ l' ∈ Λ, ¬ (m ∈ Y.In v x k' l' ↔ m' ∈ Y.In v x k' l') :=
        ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => h.sep hΛ nd k.2 l.2
      filter_upwards [a1, hN] with m h1 h2
      filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (h1 k), h2] with m' h3 h4 g g'
      obtain ⟨k, hk, l, hl, h5⟩ := h4 g g'
      obtain ⟨k', hk', l', hl', h6⟩ := h3 ⟨k, hk⟩ ⟨l, hl⟩ g g' h5
      obtain ⟨i, hi⟩ := he (⟨k', hk'⟩, ⟨l', hl'⟩)
      exact ⟨i, by rw [hi]; exact h6⟩) δ0
  exact ⟨_, (e i).1.2, _, (e i).2.2, hi⟩
end Two
end Shapes.Loeb
