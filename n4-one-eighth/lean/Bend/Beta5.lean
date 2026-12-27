import Bend.Beta4

/-!
# P1080, section 6, step 7: hubs of type (beta) carry only null many members
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- the numbers of step 7 -/
lemma step7 {d α β a2 a3 b la lb νl n2 m2 R2 L2 : ℝ} (d0 : 0 < d) (α0 : 0 < α) (β0 : 0 < β) (la0 : 0 ≤ la) (lb0 : 0 ≤ lb) (b0 : 0 ≤ b) (hb : b ≤ β)
    (h : la + lb + d * (α * β) < (1 + 1 / 100) * νl) (hν : νl ≤ d * (α * β)) (h2 : 1 / 8 * α ≤ a2) (h2' : a2 ≤ α) (h3 : a3 ≤ 1 / 8 * α)
    (e1 : νl ≤ n2 + d * ((α - a2) * β)) (e2 : n2 ≤ 2 * R2 + la) (e3 : R2 ≤ d * (a2 * b)) (f1 : νl ≤ m2 + d * (α * (β - b))) (f2 : m2 ≤ 2 * L2 + lb) (f3 : L2 ≤ d * (a3 * b)) : False := by
  obtain ⟨x, rfl⟩ : ∃ x, b = x * β := ⟨b / β, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, a2 = y * α := ⟨a2 / α, by field_simp⟩
  have x0 : 0 ≤ x := le_of_mul_le_mul_right (by linarith) β0
  have y1 : 1 / 8 ≤ y := le_of_mul_le_mul_right h2 α0
  set X := d * (α * β) with hX
  have X0 : 0 < X := by positivity
  have g1 : d * (α * (β - x * β)) = X - x * X := by rw [hX]; ring
  have g2 : d * ((α - y * α) * β) = X - y * X := by rw [hX]; ring
  have g3 : d * (y * α * (x * β)) = y * x * X := by rw [hX]; ring
  have g4 : d * (a3 * (x * β)) ≤ 1 / 8 * x * X := by
    have : d * (a3 * (x * β)) ≤ d * (1 / 8 * α * (x * β)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 b0) d0.le
    refine this.trans (le_of_eq ?_); rw [hX]; ring
  rw [g1] at f1; rw [g2] at e1; rw [g3] at e3
  have k1 : x * X ≤ 1 / 4 * x * X + 3 / 100 * X := by linarith
  have k2 : y * X ≤ 2 * (y * x * X) + 3 / 100 * X := by linarith
  have k1' : x ≤ 1 / 4 * x + 3 / 100 := le_of_mul_le_mul_right (by linarith) X0
  have k2' : y ≤ 2 * (y * x) + 3 / 100 := le_of_mul_le_mul_right (by linarith) X0
  nlinarith

namespace Sys
variable {Y : Sys} {u w : Fin 4 → K} {G : Set (Pt Y.M)} {A1 : Set (Pt Y.A)} {B1 : Set (Pt Y.B)} {d : ℝ}

theorem Rec.false (H : Y.Rec u w G A1 B1 d) (hd : d * (Y.mA.real A1 * Y.mB.real B1) ≤ (1 + (1 / 1000 : ℝ) ^ 2 / 8) * Y.mM.real G) : False := by
  classical
  obtain ⟨T, m0, A', B', la, lb, mT, TG, ν0, b1, b2, b3, b4, b5, la1, lb1, nul, la2, lb2⟩ := H.halves (θ := 1 / 1000) (by norm_num) (by norm_num) hd
  have fin : ∀ x : ℝ≥0∞, ∀ r : ℝ, x ≤ ENNReal.ofReal r → x ≠ ∞ := fun x r h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  haveI : IsFiniteMeasure la := ⟨(fin _ _ la1).lt_top⟩
  haveI : IsFiniteMeasure lb := ⟨(fin _ _ lb1).lt_top⟩
  -- the good box
  obtain ⟨l, hl⟩ : ∃ l, la (A' l) + lb (B' l) + ENNReal.ofReal d * (Y.mA (A' l) * Y.mB (B' l)) < ENNReal.ofReal (1 + 1 / 100) * Y.mM (T ∩ Y.pA ⁻¹' A' l) := by
    by_contra hc
    push Not at hc
    have h1 : Y.mM T ≤ ∑' l, Y.mM (T ∩ Y.pA ⁻¹' A' l) := by
      refine (measure_mono_ae (t := ⋃ l, T ∩ Y.pA ⁻¹' A' l) ?_).trans (measure_iUnion_le _)
      filter_upwards [b4] with m hm h
      obtain ⟨l, h1, -⟩ := hm h; exact Set.mem_iUnion.mpr ⟨l, h, h1⟩
    have h2 : ENNReal.ofReal (1 + 1 / 100) * Y.mM T ≤ la Set.univ + lb Set.univ + ENNReal.ofReal d * ∑' l, Y.mA (A' l) * Y.mB (B' l) :=
      calc _ ≤ ENNReal.ofReal (1 + 1 / 100) * ∑' l, Y.mM (T ∩ Y.pA ⁻¹' A' l) := by gcongr
        _ = ∑' l, ENNReal.ofReal (1 + 1 / 100) * Y.mM (T ∩ Y.pA ⁻¹' A' l) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' l, (la (A' l) + lb (B' l) + ENNReal.ofReal d * (Y.mA (A' l) * Y.mB (B' l))) := ENNReal.tsum_le_tsum hc
        _ = la (⋃ l, A' l) + lb (⋃ l, B' l) + ENNReal.ofReal d * ∑' l, Y.mA (A' l) * Y.mB (B' l) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, measure_iUnion b2 fun l => (b1 l).1, measure_iUnion b3 fun l => (b1 l).2.1]
        _ ≤ _ := by gcongr <;> exact Set.subset_univ _
    have h3 := h2.trans (add_le_add (add_le_add la1 lb1) b5)
    rw [← ofReal_measureReal (μ := Y.mM) (s := T), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith
  obtain ⟨mAl, mBl, sA, sB⟩ := b1 l
  set v := u - m0 • w with hv
  obtain ⟨t0, t1, t2⟩ := level (uni Y.Z Y.cA) mAl (Y.iA v) (ρ := 1 / 8) (by norm_num) (by norm_num)
  set A2 := A' l ∩ {a | Y.vA v a ≤ t0} with hA2
  set A3 := A' l ∩ {a | Y.vA v a < t0} with hA3
  set B2 := B' l ∩ {b | -t0 ≤ Y.vB v b} with hB2
  have mA2 : MeasurableSet A2 := mAl.inter (meas_le (Y.iA v) (Int.const _))
  have mA3 : MeasurableSet A3 := mAl.inter (meas_lt (Y.iA v) (Int.const _))
  have mB2 : MeasurableSet B2 := mBl.inter (meas_le (Int.const _) (Y.iB v))
  -- both corners lie in the box together
  have bx : ∀ᵐ m ∂Y.mM, m ∈ T → (Y.pA m ∈ A' l ↔ Y.pB m ∈ B' l) := by
    filter_upwards [b4] with m hm h
    obtain ⟨l', h1, h2⟩ := hm h
    by_cases e : l = l'
    · subst e; exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h3 => absurd h1 (Set.disjoint_left.mp (b2 e) h3), fun h3 => absurd h2 (Set.disjoint_left.mp (b3 e) h3)⟩
  have sg : ∀ᵐ m ∂Y.mM, m ∈ T → (Y.rt u w (Y.pX m) < m0 → Y.vA v (Y.pA m) + Y.vB v (Y.pB m) < 0) ∧ (m0 < Y.rt u w (Y.pX m) → 0 < Y.vA v (Y.pA m) + Y.vB v (Y.pB m)) := by
    filter_upwards [Y.sgn' v] with m hm h
    have p := H.pos m (TG h)
    have e : Y.vX v (Y.pX m) = (Y.rt u w (Y.pX m) - m0) * Y.vX w (Y.pX m) := by rw [hv, ← vX_ratio u w m0 _ p.ne', div_mul_cancel₀ _ p.ne']
    rw [e] at hm
    exact ⟨fun h1 => hm.2 (mul_neg_of_neg_of_pos (sub_neg.mpr h1) p), fun h1 => hm.1 (mul_pos (sub_pos.mpr h1) p)⟩
  have dn : ∀ A'' ⊆ A' l, ∀ B'' ⊆ B' l, MeasurableSet A'' → MeasurableSet B'' → ∀ S : Set (Pt Y.M), (∀ᵐ m ∂Y.mM, m ∈ S → m ∈ T ∧ Y.pA m ∈ A'' ∧ Y.pB m ∈ B'') →
      Y.mM.real S ≤ d * (Y.mA.real A'' * Y.mB.real B'') := fun A'' h1 B'' h2 h3 h4 S hS => by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (H.dens A'' (h1.trans sA) B'' (h2.trans sB) h3 h4)
    filter_upwards [hS] with m hm h
    exact ⟨TG (hm h).1, (hm h).2⟩
  -- a set of members is the union of its two halves
  have two : ∀ S : Set (Pt Y.M), Y.mM.real (T ∩ S) ≤ Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) < m0} ∩ S) + Y.mM.real (T ∩ {m | m0 < Y.rt u w (Y.pX m)} ∩ S) := fun S => by
    refine le_trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)) (measureReal_union_le _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nul] with m hm h
    rcases lt_trichotomy (Y.rt u w (Y.pX m)) m0 with h1 | h1 | h1
    · exact Or.inl ⟨⟨h.1, h1⟩, h.2⟩
    · exact absurd ⟨h.1, h1⟩ hm
    · exact Or.inr ⟨⟨h.1, h1⟩, h.2⟩
  have la3 : (la A2).toReal ≤ (la (A' l)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have lb3 : (lb B2).toReal ≤ (lb (B' l)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hl' : (la (A' l)).toReal + (lb (B' l)).toReal + d * (Y.mA.real (A' l) * Y.mB.real (B' l)) < (1 + 1 / 100) * Y.mM.real (T ∩ Y.pA ⁻¹' A' l) := by
    have := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hl
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal H.d0.le,
      ENNReal.toReal_ofReal (by norm_num)] at this
    exact this
  have hν : Y.mM.real (T ∩ Y.pA ⁻¹' A' l) ≤ d * (Y.mA.real (A' l) * Y.mB.real (B' l)) :=
    dn _ le_rfl _ le_rfl mAl mBl _ (by filter_upwards [bx] with m hm h using ⟨h.1, h.2, (hm h.1).mp h.2⟩)
  have νl0 : 0 < Y.mM.real (T ∩ Y.pA ⁻¹' A' l) := by
    have h1 : 0 ≤ (la (A' l)).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (lb (B' l)).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ d * (Y.mA.real (A' l) * Y.mB.real (B' l)) := mul_nonneg H.d0.le (by positivity)
    linarith
  have αβ : 0 < Y.mA.real (A' l) * Y.mB.real (B' l) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos H.d0.le (not_lt.mp hc)
    linarith
  have α0 : 0 < Y.mA.real (A' l) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    rw [← h, zero_mul] at αβ; exact lt_irrefl _ αβ
  have β0 : 0 < Y.mB.real (B' l) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    rw [← h, mul_zero] at αβ; exact lt_irrefl _ αβ
  refine step7 (a2 := Y.mA.real A2) (a3 := Y.mA.real A3) (b := Y.mB.real B2) (n2 := Y.mM.real (T ∩ Y.pA ⁻¹' A2)) (m2 := Y.mM.real (T ∩ Y.pB ⁻¹' B2))
    (R2 := Y.mM.real (T ∩ {m | m0 < Y.rt u w (Y.pX m)} ∩ Y.pA ⁻¹' A2)) (L2 := Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) < m0} ∩ Y.pB ⁻¹' B2))
    H.d0 α0 β0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg measureReal_nonneg (measureReal_mono Set.inter_subset_left) hl' hν t2 (measureReal_mono Set.inter_subset_left) t1 ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : Y.mM.real (T ∩ Y.pA ⁻¹' (A' l \ A2)) ≤ d * (Y.mA.real (A' l \ A2) * Y.mB.real (B' l)) :=
      dn _ Set.sdiff_subset _ le_rfl (mAl.diff mA2) mBl _ (by filter_upwards [bx] with m hm h using ⟨h.1, h.2, (hm h.1).mp h.2.1⟩)
    rw [measureReal_sdiff Set.inter_subset_left mA2] at h1
    refine le_trans ((measureReal_mono fun m hm => ?_).trans (measureReal_union_le _ _)) (add_le_add_right h1 _)
    by_cases h : Y.pA m ∈ A2
    · exact Or.inl ⟨hm.1, h⟩
    · exact Or.inr ⟨hm.1, hm.2, h⟩
  · have h1 := two (Y.pA ⁻¹' A2)
    have h2 := (abs_le.mp (la2 A2 mA2)).2
    linarith
  · refine dn _ Set.inter_subset_left _ Set.inter_subset_left mA2 mB2 _ ?_
    filter_upwards [bx, sg] with m h1 h2 h
    refine ⟨h.1.1, h.2, (h1 h.1.1).mp h.2.1, ?_⟩
    have h3 := (h2 h.1.1).2 h.1.2
    have h4 : Y.vA v (Y.pA m) ≤ t0 := h.2.2
    show -t0 ≤ Y.vB v (Y.pB m)
    linarith
  · have h1 : Y.mM.real (T ∩ Y.pB ⁻¹' (B' l \ B2)) ≤ d * (Y.mA.real (A' l) * Y.mB.real (B' l \ B2)) :=
      dn _ le_rfl _ Set.sdiff_subset mAl (mBl.diff mB2) _ (by filter_upwards [bx] with m hm h using ⟨h.1, (hm h.1).mpr h.2.1, h.2⟩)
    rw [measureReal_sdiff Set.inter_subset_left mB2] at h1
    refine le_trans (le_trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)) (measureReal_union_le (T ∩ Y.pB ⁻¹' B2) (T ∩ Y.pB ⁻¹' (B' l \ B2)))) (add_le_add_right h1 _)
    filter_upwards [bx] with m hx hm
    have h' := (hx hm.1).mp hm.2
    by_cases h : Y.pB m ∈ B2
    · exact Or.inl ⟨hm.1, h⟩
    · exact Or.inr ⟨hm.1, h', h⟩
  · have h1 := two (Y.pB ⁻¹' B2)
    have h2 := (abs_le.mp (lb2 B2 mB2)).1
    linarith
  · refine dn _ Set.inter_subset_left _ Set.inter_subset_left mA3 mB2 _ ?_
    filter_upwards [bx, sg] with m h1 h2 h
    refine ⟨h.1.1, ⟨(h1 h.1.1).mpr h.2.1, ?_⟩, h.2⟩
    have h3 := (h2 h.1.1).1 h.1.2
    have h4 : -t0 ≤ Y.vB v (Y.pB m) := h.2.2
    show Y.vA v (Y.pA m) < t0
    linarith

/-- **type (beta) carries only null many members** -/
theorem beta (Y : Sys) {u w : Fin 4 → K} {E : Set (Pt Y.M)} (hE : MeasurableSet E) (nzw : ∀ m ∈ E, Y.vX w (Y.pX m) ≠ 0) (hβ : ∀ m ∈ E, Y.Beta (Y.rt u w) (Y.pX m)) : Y.mM E = 0 := by
  by_contra h0
  obtain ⟨u', w', E', A0, B0, mE', E'0, mA0, mB0, h1, h2⟩ := beta_rect hE h0 nzw hβ
  obtain ⟨A1, hA1, B1, hB1, d, d0, mA1, mB1, G0, dens, hd⟩ := dense_rect (η := (1 / 1000 : ℝ) ^ 2 / 8) E'0 mA0 mB0 (fun m hm => ⟨(h1 m hm).1, (h1 m hm).2.1⟩) (by norm_num)
  refine Rec.false (Y := Y) (u := u') (w := w') (G := E' ∩ (Y.pA ⁻¹' A1 ∩ Y.pB ⁻¹' B1)) (A1 := A1) (B1 := B1) (d := d)
    { mG := mE'.inter ((Y.mpA mA1).inter (Y.mpB mB1)), mA := mA1, mB := mB1, G0 := fun hz => ?_, inA := fun m hm => hm.2.1, inB := fun m hm => hm.2.2, pos := fun m hm => (h1 m hm.1).2.2.1
      beta := fun m hm => (h1 m hm.1).2.2.2, one := fun a ha b hb => h2 a (hA1 ha) b (hB1 hb), d0 := d0
      dens := fun A' hA B' hB m1 m2 => (measureReal_mono fun m hm => ?_).trans (dens A' hA B' hB m1 m2) } hd
  · rw [Measure.real, hz] at G0; exact lt_irrefl _ G0
  · exact ⟨hm.1.1, hm.2⟩
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.beta
