import Bend.Near2

/-!
# P1099, Lemma 7: two forms have the same ratio at both ends of almost every pair `(a, b)` of a member
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Two
variable {Y : Two}

lemma fa0 (y) : Y.fa 0 y = 0 := by
  have := Y.la 0 0 1 y
  rw [smul_zero, add_zero, one_mul] at this; linear_combination -this
lemma fb0 (y) : Y.fb 0 y = 0 := by
  have := Y.lb 0 0 1 y
  rw [smul_zero, add_zero, one_mul] at this; linear_combination -this
lemma e00a (v y) : Y.eA v 0 0 y = Y.fa v y := by unfold eA; ring
lemma e00b (v y) : Y.eB v 0 0 y = Y.fb v y := by unfold eB; ring

/-- points in null classes for the form `v` -/
def NA (Y : Two) (v : Fin 5 → K) : Set (Pt Y.A) := {y | Y.mA {y' | s (Y.fa v y') = s (Y.fa v y)} = 0}
def NB (Y : Two) (v : Fin 5 → K) : Set (Pt Y.B) := {y | Y.mB {y' | s (Y.fb v y') = s (Y.fb v y)} = 0}
lemma mNA (v) : MeasurableSet (Y.NA v) := by
  have mE : MeasurableSet {p : Pt fun n => Y.A n × Y.A n | s (Y.fa v (mp (fun _ q => q.2) p)) = s (Y.fa v (mp (fun _ q => q.1) p))} := meas_seq ((Y.ia v).comp _) ((Y.ia v).comp _)
  exact (meas_sec (uni Y.Z Y.cA) (uni Y.Z Y.cA) mE) (measurableSet_singleton 0)
lemma mNB (v) : MeasurableSet (Y.NB v) := mNA (Y := Y.swap) v

/-- **opposite signs** -/
theorem sgn (v : Fin 5 → K) {PA : Set (Pt Y.A)} {PB : Set (Pt Y.B)} (mA : MeasurableSet PA) (mB : MeasurableSet PB)
    (hA : ∀ y ∈ PA, Y.mA (PA ∩ {y' | s (Y.fa v y') = s (Y.fa v y)}) = 0) (hB : ∀ y ∈ PB, Y.mB (PB ∩ {y' | s (Y.fb v y') = s (Y.fb v y)}) = 0) :
    ∀ᵐ m ∂Y.mM, m ∈ Y.G → Y.pA m ∈ PA → Y.pB m ∈ PB → Y.fa v (Y.pA m) * Y.fb v (Y.pB m) < 0 := by
  let E : Set (Pt Y.M) := Y.G ∩ (Y.pA ⁻¹' PA ∩ (Y.pB ⁻¹' PB ∩ {m | Y.fa v (Y.pA m) * Y.fb v (Y.pB m) < 0}ᶜ))
  have mE : MeasurableSet E := Y.mG.inter ((meas_mp Y.a mA).inter ((meas_mp Y.b mB).inter (meas_lt (((Y.ia v).comp Y.a).mul ((Y.ib v).comp Y.b)) (Int.const _)).compl))
  obtain ⟨Λ, hΛ, -⟩ := Y.nums v ∅ Set.countable_empty
  have z := zero_mem Λ
  have : Y.mM E = 0 := Y.of_kx mE (by
    filter_upwards [at_ae hΛ] with x h
    have n1 : Y.kx x {m | Y.pA m ∈ PA ∧ s (Y.fa v (Y.pA m)) = s (Y.eX v 0 0 x)} = 0 := by
      by_contra h0
      obtain ⟨m1, h1, h2⟩ := ex_of h0
      refine h0 (nonpos_iff_eq_zero.mp (le_trans (measure_mono fun m hm => ?_) ((Y.kx_a x _).trans (hA _ h1).le)))
      exact ⟨hm.1, hm.2.trans h2.symm⟩
    have n2 : Y.kx x {m | Y.pB m ∈ PB ∧ s (Y.t x * Y.fb v (Y.pB m)) = s (Y.eX v 0 0 x)} = 0 := by
      by_contra h0
      obtain ⟨m1, h1, h2⟩ := ex_of h0
      refine h0 (nonpos_iff_eq_zero.mp (le_trans (measure_mono fun m hm => ?_) ((Y.kx_b x _).trans (hB _ h1).le)))
      refine ⟨hm.1, ?_⟩
      have h3 : s (Y.t x * Y.fb v (Y.pB m)) = s (Y.t x * Y.fb v (Y.pB m1)) := hm.2.trans h2.symm
      rw [mul_comm (Y.t x), mul_comm (Y.t x)] at h3
      exact (s_mul_eq (Y.tp x).ne').mp h3
    refine null_ae ((h.f1 hΛ z z).and ((h.out_a hΛ z z).and ((h.opp hΛ z z).and ((measure_eq_zero_iff_ae_notMem.mp n1).and (measure_eq_zero_iff_ae_notMem.mp n2))))) ?_
    rintro m ⟨g, p1, p2, p3⟩ ⟨h1, h2, h3, h4, h5⟩
    have h1 := h1 g; have h2 := h2 g; have h3 := h3 g
    simp only [e00a, e00b] at h1 h2 h3
    by_cases h6 : s (Y.fa v (Y.pA m)) < s (Y.eX v 0 0 x)
    · exact p3 (h3 h6)
    · have h7 : ¬ s (Y.t x * Y.fb v (Y.pB m)) < s (Y.eX v 0 0 x) := fun h7 => h6 (h2 h7)
      rcases min_le_iff.mp h1 with h8 | h8
      · exact h4 ⟨p1, le_antisymm h8 (not_lt.mp h6)⟩
      · exact h5 ⟨p2, le_antisymm h8 (not_lt.mp h7)⟩)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm g p1 p2
  by_contra hc; exact hm ⟨g, p1, p2, hc⟩

lemma s_of_bd {x y : K} {n n' : ℕ} (h1 : |x| ≤ n * |y|) (h2 : |y| ≤ n' * |x|) : s x = s y := by
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · exact absurd (s_lt1 h n') (not_lt.mpr h2)
  · exact absurd (s_lt1 h n) (not_lt.mpr h1)

/-- the ratio cannot be larger at `b` by a fixed factor -/
theorem rat_half (E1 E2 : Fin 5 → K) (n : ℕ) : Y.mM {m | m ∈ Y.G ∧ (Y.pA m ∈ Y.NA E1 ∩ Y.NA E2 ∧ Y.pB m ∈ Y.NB E1 ∩ Y.NB E2) ∧ 0 < Y.fa E1 (Y.pA m) / Y.fa E2 (Y.pA m) ∧
    (1 + 1 / ((n : K) + 1)) * (Y.fa E1 (Y.pA m) / Y.fa E2 (Y.pA m)) ≤ Y.fb E1 (Y.pB m) / Y.fb E2 (Y.pB m)} = 0 := by
  set S : Set (Pt Y.M) := _ with hS
  change Y.mM S = 0
  by_contra h0
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ = 1 / ((n : K) + 1) := ⟨_, rfl⟩
  have np : (0 : K) < n + 1 := by positivity
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one np]; linarith [(Nat.cast_nonneg n : (0 : K) ≤ n)]
  have θn : ((n : K) + 1) * θ = 1 := by rw [hθ]; field_simp
  rw [← hθ] at hS
  let ra : Pt Y.A → K := fun y => Y.fa E1 y / Y.fa E2 y
  let rb : Pt Y.B → K := fun y => Y.fb E1 y / Y.fb E2 y
  have ira : Int ra := (Y.ia _).div (Y.ia _)
  have irb : Int rb := (Y.ib _).div (Y.ib _)
  have mS : MeasurableSet S := by
    rw [hS]
    exact Y.mG.inter ((((meas_mp Y.a ((mNA _).inter (mNA _)))).inter (meas_mp Y.b ((mNB _).inter (mNB _)))).inter
      ((meas_lt (Int.const _) (ira.comp Y.a)).inter (meas_le ((Int.const _).mul (ira.comp Y.a)) (irb.comp Y.b))))
  obtain ⟨c, hc⟩ := quant (uni Y.Z Y.cA) ira
  -- a constant between
  have btw : ∀ᵐ m ∂Y.mM, m ∈ S → ∃ l, ra (Y.pA m) ≤ c l ∧ (1 + θ) * c l ≤ rb (Y.pB m) := by
    let F := fib Y.Z Y.b Y.a Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM
    let E : Set (Pt Y.M) := S ∩ {m | ∃ l, ra (Y.pA m) ≤ c l ∧ (1 + θ) * c l ≤ rb (Y.pB m)}ᶜ
    have mE : MeasurableSet E := by
      refine mS.inter (MeasurableSet.compl ?_)
      simp only [Set.setOf_exists]
      exact MeasurableSet.iUnion fun l => (meas_le (ira.comp Y.a) (Int.const _)).inter (meas_le (Int.const _) (irb.comp Y.b))
    have : Y.mM E = 0 := (F.null mE).mpr (ae_of_all _ fun y => by
      by_contra h1
      have q : Qu (loeb (F.at y)) (fun m => ra (Y.pA m)) c := fun J hJ h2 => hc J hJ fun hz => h2 (nonpos_iff_eq_zero.mp
        ((fib_le Y.Z Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM y (ra ⁻¹' J)).trans hz.le))
      have sup : ∀ᵐ m ∂(loeb (F.at y)), eqv (Y.pB m) y := fib_supp Y.Z Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM y
      have h2 : loeb (F.at y) (E ∩ {m | eqv (Y.pB m) y}) ≠ 0 := fun hz => h1 (null_ae (sup.and (measure_eq_zero_iff_ae_notMem.mp hz)) fun m hm h => h.2 ⟨hm, h.1⟩)
      obtain ⟨l, h3, m2, hm2, h4⟩ := q.lo h2
      obtain ⟨m, hm, h5⟩ : ∃ m, m ∈ E ∩ {m | eqv (Y.pB m) y} ∩ {m | ra (Y.pA m) ≤ c l} := by
        by_contra hc'; push Not at hc'
        exact h3 (by rw [Set.eq_empty_iff_forall_notMem.mpr hc']; exact measure_empty)
      refine hm.1.2 ⟨l, h5, ?_⟩
      have e : rb (Y.pB m) = rb (Y.pB m2) := (hm.2.trans hm2.2.symm).ev irb
      rw [e]
      refine le_trans (mul_le_mul_of_nonneg_left h4 (by linarith)) ?_
      have := hm2.1.1; rw [hS] at this; exact this.2.2.2)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm h1
    by_contra hc'; exact hm ⟨h1, hc'⟩
  obtain ⟨l, hl⟩ : ∃ l, Y.mM (S ∩ {m | ra (Y.pA m) ≤ c l ∧ (1 + θ) * c l ≤ rb (Y.pB m)}) ≠ 0 := by
    by_contra hc'; push Not at hc'
    refine h0 (null_ae (btw.and (ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (hc' l))) fun m hm ⟨h1, h2⟩ => ?_)
    obtain ⟨l, h3⟩ := h1 hm; exact h2 l ⟨hm, h3⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : K, μ = (1 + θ / 2) * c l := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 ∈ S ∩ {m | ra (Y.pA m) ≤ c l ∧ (1 + θ) * c l ≤ rb (Y.pB m)} := by
    by_contra hc'; push Not at hc'
    exact hl (by rw [Set.eq_empty_iff_forall_notMem.mpr hc']; exact measure_empty)
  have c0 : 0 < c l := by have := hm0.1; rw [hS] at this; exact this.2.2.1.trans_le hm0.2.1
  have μ0 : 0 < μ := by rw [hμ]; positivity
  let V : Fin 5 → K := E1 + (-μ) • E2
  let PA : Set (Pt Y.A) := Y.NA E1 ∩ Y.NA E2 ∩ ({y | 0 < ra y} ∩ {y | ra y ≤ c l})
  let PB : Set (Pt Y.B) := Y.NB E1 ∩ Y.NB E2 ∩ {y | (1 + θ) * c l ≤ rb y}
  have mPA : MeasurableSet PA := ((mNA _).inter (mNA _)).inter ((meas_lt (Int.const _) ira).inter (meas_le ira (Int.const _)))
  have mPB : MeasurableSet PB := ((mNB _).inter (mNB _)).inter (meas_le (Int.const _) irb)
  have va : ∀ y ∈ PA, Y.fa E2 y ≠ 0 ∧ Y.fa V y = (ra y - μ) * Y.fa E2 y ∧ s (Y.fa V y) = s (Y.fa E2 y * μ) := fun y hy => by
    have n0 : Y.fa E2 y ≠ 0 := fun e => by have := hy.2.1; simp only [Set.mem_setOf_eq, ra, e, div_zero, lt_irrefl] at this
    have e : Y.fa V y = (ra y - μ) * Y.fa E2 y := by
      show Y.fa (E1 + (-μ) • E2) y = _
      rw [Y.la, sub_mul, div_mul_cancel₀ _ n0]; ring
    refine ⟨n0, e, ?_⟩
    have p1 : 0 < ra y := hy.2.1; have p2 : ra y ≤ c l := hy.2.2
    rw [e, mul_comm, s_mul, s_mul]; congr 1
    refine s_of_bd (n := 1) (n' := 4 * (n + 1)) ?_ ?_ <;> rw [abs_of_pos μ0, abs_of_neg (by rw [hμ]; nlinarith)]
    · push_cast; linarith
    · have : c l * θ ≤ 2 * -(ra y - μ) := by rw [hμ]; linarith
      push_cast
      calc μ ≤ 2 * c l := by rw [hμ]; nlinarith
        _ = 2 * (n + 1) * (c l * θ) := by linear_combination -(2 * c l) * θn
        _ ≤ 2 * (n + 1) * (2 * -(ra y - μ)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  have vb : ∀ y ∈ PB, Y.fb E2 y ≠ 0 ∧ Y.fb V y = (rb y - μ) * Y.fb E2 y ∧ 0 < rb y - μ ∧ s (Y.fb V y) = s (Y.fb E1 y) := fun y hy => by
    have p1 : (1 + θ) * c l ≤ rb y := hy.2
    have r0 : 0 < rb y := lt_of_lt_of_le (by positivity) p1
    have n0 : Y.fb E2 y ≠ 0 := fun e => by simp only [rb, e, div_zero, lt_irrefl] at r0
    have e : Y.fb V y = (rb y - μ) * Y.fb E2 y := by
      show Y.fb (E1 + (-μ) • E2) y = _
      rw [Y.lb, sub_mul, div_mul_cancel₀ _ n0]; ring
    have q : 0 < rb y - μ := by rw [hμ]; nlinarith
    refine ⟨n0, e, q, ?_⟩
    have e1 : Y.fb E1 y = rb y * Y.fb E2 y := (div_mul_cancel₀ _ n0).symm
    rw [e, e1, s_mul, s_mul]; congr 1
    refine s_of_bd (n := 1) (n' := 4 * (n + 1)) ?_ ?_ <;> rw [abs_of_pos r0, abs_of_pos q]
    · push_cast; linarith
    · have : rb y * θ ≤ 4 * (rb y - μ) := by
        have : μ * (1 + θ) ≤ (1 + θ / 2) * rb y := by rw [hμ]; nlinarith [mul_le_mul_of_nonneg_left p1 (show 0 ≤ 1 + θ / 2 by linarith)]
        nlinarith
      push_cast
      calc rb y = (n + 1) * (rb y * θ) := by linear_combination -(rb y) * θn
        _ ≤ (n + 1) * (4 * (rb y - μ)) := mul_le_mul_of_nonneg_left this np.le
        _ = _ := by ring
  have s1 := sgn (Y := Y) V mPA mPB (fun y hy => measure_mono_null (fun y' hy' => by
      have h1 := (va y hy).2.2; have h2 := (va y' hy'.1).2.2
      have h3 : s (Y.fa V y') = s (Y.fa V y) := hy'.2
      rw [h1, h2] at h3; exact (s_mul_eq μ0.ne').mp h3) hy.1.2)
    (fun y hy => measure_mono_null (fun y' hy' => by
      have h1 := (vb y hy).2.2.2; have h2 := (vb y' hy'.1).2.2.2
      have h3 : s (Y.fb V y') = s (Y.fb V y) := hy'.2
      rwa [h1, h2] at h3) hy.1.1)
  have s2 := sgn (Y := Y) E2 mPA mPB (fun y hy => measure_mono_null Set.inter_subset_right hy.1.2) (fun y hy => measure_mono_null Set.inter_subset_right hy.1.2)
  refine hl (null_ae (s1.and s2) fun m hm ⟨h1, h2⟩ => ?_)
  have hm1 := hm.1; rw [hS] at hm1
  have a1 : Y.pA m ∈ PA := ⟨hm1.2.1.1, hm1.2.2.1, hm.2.1⟩
  have b1 : Y.pB m ∈ PB := ⟨hm1.2.1.2, hm.2.2⟩
  have h1 := h1 hm1.1 a1 b1; have h2 := h2 hm1.1 a1 b1
  rw [(va _ a1).2.1, (vb _ b1).2.1] at h1
  have q1 : ra (Y.pA m) - μ < 0 := by have : ra (Y.pA m) ≤ c l := a1.2.2; rw [hμ]; nlinarith
  have q2 := (vb _ b1).2.2.1
  have : 0 < (ra (Y.pA m) - μ) * (rb (Y.pB m) - μ) * (Y.fa E2 (Y.pA m) * Y.fb E2 (Y.pB m)) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos q1 q2) h2
  linarith [show (ra (Y.pA m) - μ) * (rb (Y.pB m) - μ) * (Y.fa E2 (Y.pA m) * Y.fb E2 (Y.pB m)) = (ra (Y.pA m) - μ) * Y.fa E2 (Y.pA m) * ((rb (Y.pB m) - μ) * Y.fb E2 (Y.pB m)) by ring]

lemma nap {p q : K} (hp : 0 < p) (hq : 0 < q) (h : ¬ ap p q) : ∃ n : ℕ, (1 + 1 / ((n : K) + 1)) * p ≤ q ∨ (1 + 1 / ((n : K) + 1)) * q ≤ p := by
  rw [ap_iff] at h; push Not at h
  obtain ⟨k, hk⟩ := h
  rw [abs_of_pos hq] at hk
  have k1 : (0 : K) < (k : K) + 1 := by positivity
  have kn : (0 : K) ≤ k := Nat.cast_nonneg k
  refine ⟨k, ?_⟩
  have e : ∀ z : K, (1 + 1 / ((k : K) + 1)) * z = z + z / (k + 1) := fun z => by ring
  rw [e, e]
  rcases le_total p q with h1 | h1
  · left
    rw [abs_of_nonpos (by linarith)] at hk
    have : p / (k + 1) ≤ q - p := by rw [div_le_iff₀ k1]; nlinarith
    linarith
  · right
    rw [abs_of_nonneg (by linarith)] at hk
    have : q / (k + 1) ≤ p - q := by rw [div_le_iff₀ k1]; nlinarith
    linarith

/-- **Lemma 7 of P1099** -/
theorem edge (E1 E2 : Fin 5 → K) : ∀ᵐ m ∂Y.mM, m ∈ Y.G → Y.pA m ∈ Y.NA E1 ∩ Y.NA E2 → Y.pB m ∈ Y.NB E1 ∩ Y.NB E2 →
    Y.fa E1 (Y.pA m) ≠ 0 ∧ Y.fa E2 (Y.pA m) ≠ 0 ∧ Y.fb E1 (Y.pB m) ≠ 0 ∧ Y.fb E2 (Y.pB m) ≠ 0 ∧ ap (Y.fa E1 (Y.pA m) / Y.fa E2 (Y.pA m)) (Y.fb E1 (Y.pB m) / Y.fb E2 (Y.pB m)) := by
  let N : Fin 5 → K := 0 + (-1 : K) • E2
  have na : ∀ y, Y.fa N y = - Y.fa E2 y := fun y => by show Y.fa (0 + (-1 : K) • E2) y = _; rw [Y.la, fa0]; ring
  have nb : ∀ y, Y.fb N y = - Y.fb E2 y := fun y => by show Y.fb (0 + (-1 : K) • E2) y = _; rw [Y.lb, fb0]; ring
  have cA : Y.NA N = Y.NA E2 := by unfold NA; simp only [na, s_neg]
  have cB : Y.NB N = Y.NB E2 := by unfold NB; simp only [nb, s_neg]
  have g1 := sgn (Y := Y) E1 (mNA E1) (mNB E1) (fun y hy => measure_mono_null Set.inter_subset_right hy) (fun y hy => measure_mono_null Set.inter_subset_right hy)
  have g2 := sgn (Y := Y) E2 (mNA E2) (mNB E2) (fun y hy => measure_mono_null Set.inter_subset_right hy) (fun y hy => measure_mono_null Set.inter_subset_right hy)
  have r1 := ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (rat_half (Y := Y) E1 E2 n)
  have r2 := ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (rat_half (Y := Y) E2 E1 n)
  have r3 := ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (rat_half (Y := Y) E1 N n)
  have r4 := ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (rat_half (Y := Y) N E1 n)
  filter_upwards [g1, g2, r1, r2, r3, r4] with m g1 g2 r1 r2 r3 r4 g ha hb
  have g1 := g1 g ha.1 hb.1; have g2 := g2 g ha.2 hb.2
  obtain ⟨a1, ha1⟩ : ∃ z, z = Y.fa E1 (Y.pA m) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ z, z = Y.fa E2 (Y.pA m) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ z, z = Y.fb E1 (Y.pB m) := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ z, z = Y.fb E2 (Y.pB m) := ⟨_, rfl⟩
  simp only [Set.mem_setOf_eq, na, nb, cA, cB, ← ha1, ← ha2, ← hb1, ← hb2] at r1 r2 r3 r4 g1 g2 ⊢
  have a10 : a1 ≠ 0 := fun e => by rw [e, zero_mul] at g1; exact lt_irrefl _ g1
  have b10 : b1 ≠ 0 := fun e => by rw [e, mul_zero] at g1; exact lt_irrefl _ g1
  have a20 : a2 ≠ 0 := fun e => by rw [e, zero_mul] at g2; exact lt_irrefl _ g2
  have b20 : b2 ≠ 0 := fun e => by rw [e, mul_zero] at g2; exact lt_irrefl _ g2
  refine ⟨a10, a20, b10, b20, ?_⟩
  have pos : 0 < (a1 / a2) * (b1 / b2) := by
    rw [div_mul_div_comm]; exact div_pos_of_neg_of_neg g1 g2
  have inv : ∀ {p q : K} {n : ℕ}, 0 < p → 0 < q → (1 + 1 / ((n : K) + 1)) * q ≤ p → (1 + 1 / ((n : K) + 1)) * p⁻¹ ≤ q⁻¹ := fun {p q n} hp hq h => by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, ← div_eq_inv_mul, le_div_iff₀ hq]; exact h
  by_contra hc
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos pos with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · obtain ⟨n, h | h⟩ := nap p1 p2 hc
    · exact r1 n ⟨g, ⟨ha, hb⟩, p1, h⟩
    · refine r2 n ⟨g, ⟨⟨ha.2, ha.1⟩, hb.2, hb.1⟩, by rw [← inv_div]; exact inv_pos.mpr p1, ?_⟩
      rw [← inv_div a1, ← inv_div b1]; exact inv p1 p2 h
  · have e1 : a1 / -a2 = -(a1 / a2) := div_neg _
    have e2 : b1 / -b2 = -(b1 / b2) := div_neg _
    have p1' : 0 < a1 / -a2 := by rw [e1]; linarith
    have p2' : 0 < b1 / -b2 := by rw [e2]; linarith
    obtain ⟨n, h | h⟩ := nap p1' p2' (fun h => hc (by rw [e1, e2] at h; simpa using h.neg))
    · exact r3 n ⟨g, ⟨ha, hb⟩, p1', h⟩
    · refine r4 n ⟨g, ⟨⟨ha.2, ha.1⟩, hb.2, hb.1⟩, by rw [← inv_div]; exact inv_pos.mpr p1', ?_⟩
      rw [← inv_div a1, ← inv_div b1]; exact inv p1' p2' h
end Two
end Shapes.Loeb
