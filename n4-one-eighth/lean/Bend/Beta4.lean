import Bend.Beta3

/-!
# P1080, section 6, steps 5 and 6: the two halves of the good ball are seen in nearly equal shares from almost all `a` and `b`
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

lemma Bal.ord (c D : K) : (Bal c D).OrdConnected := ⟨fun x hx y hy _ hz => lt_of_lt_of_le (lt_min (show s D < s (x - c) from hx) (show s D < s (y - c) from hy)) (s_between hz.1 hz.2)⟩

namespace Sys
variable {Y : Sys} {u w : Fin 4 → K} {G : Set (Pt Y.M)} {A1 : Set (Pt Y.A)} {B1 : Set (Pt Y.B)} {d : ℝ}

lemma dA_union {S T : Set (Pt Y.M)} (hT : MeasurableSet T) (h : Disjoint S T) (a) : Y.dA (S ∪ T) a = Y.dA S a + Y.dA T a := measureReal_union h hT
lemma dA_mono {S T : Set (Pt Y.M)} (h : S ⊆ T) (a) : Y.dA S a ≤ Y.dA T a := measureReal_mono h

/-- members over a set of `a` -/
lemma dA_set {T : Set (Pt Y.M)} (hT : MeasurableSet T) {A' : Set (Pt Y.A)} (hA : MeasurableSet A') : Y.mM.real (T ∩ Y.pA ⁻¹' A') = ∫ a in A', Y.dA T a ∂Y.mA := by
  rw [← dA_int (hT.inter (Y.mpA hA)), ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hs := fib_supp Y.Z Y.cA Y.cB Y.ab Y.cM a
  by_cases ha : a ∈ A'
  · rw [Set.indicator_of_mem ha]
    refine measureReal_congr ?_
    filter_upwards [hs] with m hm
    exact ⟨fun h => h.1, fun h => ⟨h, (meas_inv hA (a := Y.pA m) (a' := a) hm).mpr ha⟩⟩
  · rw [Set.indicator_of_notMem ha]
    have : Y.ka a (T ∩ Y.pA ⁻¹' A') = 0 := null_ae hs fun m hm h => ha ((meas_inv hA (a := Y.pA m) (a' := a) h).mp hm.2)
    show (Y.ka a (T ∩ Y.pA ⁻¹' A')).toReal = 0
    rw [this]; rfl

/-- Cauchy's inequality for a finite family -/
lemma cs_a {J : Finset ℕ} {S : ℕ → Set (Pt Y.M)} (mS : ∀ j, MeasurableSet (S j)) (dis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (pos : ∀ j ∈ J, 0 < Y.mM.real (S j))
    {ν : ℝ} (ν0 : 0 < ν) (hν : ∑ j ∈ J, Y.mM.real (S j) ≤ ν / 2) :
    2 / ν * ∫ a, Y.dA (⋃ j ∈ J, S j) a ^ 2 ∂Y.mA ≤ ∑ j ∈ J, (∫ a, Y.dA (S j) a ^ 2 ∂Y.mA) / Y.mM.real (S j) := by
  have mU : MeasurableSet (⋃ j ∈ J, S j) := Finset.measurableSet_biUnion _ fun j _ => mS j
  have e1 : ∑ j ∈ J, (∫ a, Y.dA (S j) a ^ 2 ∂Y.mA) / Y.mM.real (S j) = ∫ a, ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j) ∂Y.mA := by
    rw [integral_finsetSum _ fun j _ => (dA_ig2 (mS j)).div_const _]
    exact sum_congr rfl fun j _ => (integral_div _ _).symm
  rw [e1, ← integral_const_mul]
  refine integral_mono ((dA_ig2 mU).const_mul _) (integrable_finsetSum _ fun j _ => (dA_ig2 (mS j)).div_const _) fun a => ?_
  show 2 / ν * Y.dA (⋃ j ∈ J, S j) a ^ 2 ≤ ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j)
  have e2 : Y.dA (⋃ j ∈ J, S j) a = ∑ j ∈ J, Y.dA (S j) a := measureReal_biUnion_finset (fun a ha b hb hab => dis a ha b hb hab) fun j _ => mS j
  rw [e2]
  refine le_trans ?_ (sq_sum_div_le_sum_sq_div J _ pos)
  by_cases hJ : J.Nonempty
  · have p : 0 < ∑ j ∈ J, Y.mM.real (S j) := sum_pos pos hJ
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ν0 p]
    nlinarith [sq_nonneg (∑ j ∈ J, Y.dA (S j) a)]
  · rw [not_nonempty_iff_eq_empty.mp hJ]; simp

/-- the difference of the two halves, first for the parts that are unions of balls -/
lemma diff_a {T XL XR : Set (Pt Y.M)} (mT : MeasurableSet T) (mL : MeasurableSet XL) (mR : MeasurableSet XR) (hL : XL ⊆ T) (hR : XR ⊆ T) (dis : Disjoint XL XR) :
    ∫ a, (Y.dA XL a - Y.dA XR a) ^ 2 ∂Y.mA ≤ 2 * ∫ a, Y.dA XL a ^ 2 ∂Y.mA + 2 * ∫ a, Y.dA XR a ^ 2 ∂Y.mA - ∫ a, Y.dA T a ^ 2 ∂Y.mA + 2 * Y.mM.real (T \ (XL ∪ XR)) := by
  have mE := mT.diff (mL.union mR)
  have j1 : Integrable (fun a => 2 * Y.dA XL a ^ 2 + 2 * Y.dA XR a ^ 2) Y.mA := ((dA_ig2 mL).const_mul _).add ((dA_ig2 mR).const_mul _)
  have j2 : Integrable (fun a => 2 * Y.dA XL a ^ 2 + 2 * Y.dA XR a ^ 2 - Y.dA T a ^ 2) Y.mA := j1.sub (dA_ig2 mT)
  have j3 : Integrable (fun a => 2 * Y.dA (T \ (XL ∪ XR)) a) Y.mA := (dA_ig mE).const_mul _
  rw [← dA_int mE, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add ((dA_ig2 mL).const_mul _) ((dA_ig2 mR).const_mul _), ← integral_sub j1 (dA_ig2 mT), ← integral_add j2 j3]
  refine integral_mono (bdd_int (((dA_meas mL).sub (dA_meas mR)).pow_const 2) (C := 1) fun a => ?_) (j2.add j3) fun a => ?_
  · rw [abs_of_nonneg (sq_nonneg _)]
    have := dA_nn (Y := Y) XL a; have := dA_nn (Y := Y) XR a; have := dA_le (Y := Y) XL a; have := dA_le (Y := Y) XR a
    nlinarith
  · show (Y.dA XL a - Y.dA XR a) ^ 2 ≤ 2 * Y.dA XL a ^ 2 + 2 * Y.dA XR a ^ 2 - Y.dA T a ^ 2 + 2 * Y.dA (T \ (XL ∪ XR)) a
    have e : Y.dA T a = Y.dA XL a + Y.dA XR a + Y.dA (T \ (XL ∪ XR)) a := by
      rw [← dA_union mR dis, ← dA_union mE Set.disjoint_sdiff_right, Set.union_sdiff_cancel (Set.union_subset hL hR)]
    have h1 := dA_nn (Y := Y) (T \ (XL ∪ XR)) a
    have h2 := dA_le (Y := Y) T a
    rw [e] at h2 ⊢
    nlinarith

lemma abs_a {T XL XR TL TR : Set (Pt Y.M)} (mT : MeasurableSet T) (mL : MeasurableSet XL) (mR : MeasurableSet XR) (mL' : MeasurableSet TL) (mR' : MeasurableSet TR) (hL : XL ⊆ TL) (hR : XR ⊆ TR)
    (hL' : TL ⊆ T) (hR' : TR ⊆ T) (dis : Disjoint TL TR) {r : ℝ} (r0 : 0 < r) :
    ∫ a, |Y.dA TL a - Y.dA TR a| ∂Y.mA ≤ (∫ a, (Y.dA XL a - Y.dA XR a) ^ 2 ∂Y.mA) / (2 * r) + r / 2 + Y.mM.real (T \ (XL ∪ XR)) := by
  have mE := mT.diff (mL.union mR)
  have i1 : Integrable (fun a => (Y.dA XL a - Y.dA XR a) ^ 2) Y.mA := bdd_int (((dA_meas mL).sub (dA_meas mR)).pow_const 2) (C := 1) fun a => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := dA_nn (Y := Y) XL a; have := dA_nn (Y := Y) XR a; have := dA_le (Y := Y) XL a; have := dA_le (Y := Y) XR a
    nlinarith
  have u1 : Y.mA.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (loeb_le_one _)
  have h2 : ∫ _, r / 2 ∂Y.mA ≤ r / 2 := by rw [integral_const, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) u1
  refine le_trans ?_ (add_le_add_left (add_le_add_right h2 _) _)
  have j1 : Integrable (fun a => (Y.dA XL a - Y.dA XR a) ^ 2 / (2 * r)) Y.mA := i1.div_const _
  have j2 : Integrable (fun a => (Y.dA XL a - Y.dA XR a) ^ 2 / (2 * r) + r / 2) Y.mA := j1.add (integrable_const _)
  have j0 : Integrable (fun a => |Y.dA TL a - Y.dA TR a|) Y.mA := ((dA_ig mL').sub (dA_ig mR')).abs
  rw [← dA_int mE, ← integral_div, ← integral_add j1 (integrable_const _), ← integral_add j2 (dA_ig mE)]
  refine integral_mono j0 (j2.add (dA_ig mE)) fun a => ?_
  show |Y.dA TL a - Y.dA TR a| ≤ (Y.dA XL a - Y.dA XR a) ^ 2 / (2 * r) + r / 2 + Y.dA (T \ (XL ∪ XR)) a
  have e1 : Y.dA TL a = Y.dA XL a + Y.dA (TL \ XL) a := by rw [← dA_union (mL'.diff mL) Set.disjoint_sdiff_right, Set.union_sdiff_cancel hL]
  have e2 : Y.dA TR a = Y.dA XR a + Y.dA (TR \ XR) a := by rw [← dA_union (mR'.diff mR) Set.disjoint_sdiff_right, Set.union_sdiff_cancel hR]
  have e3 : Y.dA (TL \ XL) a + Y.dA (TR \ XR) a ≤ Y.dA (T \ (XL ∪ XR)) a := by
    rw [← dA_union (mR'.diff mR) (dis.mono Set.sdiff_subset Set.sdiff_subset)]
    refine dA_mono (fun m hm => ?_) a
    rcases hm with h | h
    · exact ⟨hL' h.1, fun h' => h'.elim h.2 fun h'' => Set.disjoint_left.mp dis h.1 (hR h'')⟩
    · exact ⟨hR' h.1, fun h' => h'.elim (fun h'' => Set.disjoint_left.mp dis (hL h'') h.1) h.2⟩
  have p1 := dA_nn (Y := Y) (TL \ XL) a; have p2 := dA_nn (Y := Y) (TR \ XR) a
  have key : |Y.dA XL a - Y.dA XR a| ≤ (Y.dA XL a - Y.dA XR a) ^ 2 / (2 * r) + r / 2 := by
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity), ← sq_abs]
    nlinarith [sq_nonneg (|Y.dA XL a - Y.dA XR a| - r)]
  obtain ⟨k1, k2⟩ := abs_le.mp key
  rw [e1, e2]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- a measure for the difference of the halves -/
lemma meas_a {TL TR : Set (Pt Y.M)} (mL : MeasurableSet TL) (mR : MeasurableSet TR) : ∃ l : Measure (Pt Y.A), l Set.univ = ENNReal.ofReal (∫ a, |Y.dA TL a - Y.dA TR a| ∂Y.mA) ∧
    ∀ A', MeasurableSet A' → |Y.mM.real (TL ∩ Y.pA ⁻¹' A') - Y.mM.real (TR ∩ Y.pA ⁻¹' A')| ≤ (l A').toReal := by
  have ig : Integrable (fun a => |Y.dA TL a - Y.dA TR a|) Y.mA := ((dA_ig mL).sub (dA_ig mR)).abs
  refine ⟨Y.mA.withDensity fun a => ENNReal.ofReal |Y.dA TL a - Y.dA TR a|, ?_, fun A' hA => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun _ => abs_nonneg _)]
  · rw [withDensity_apply _ hA, dA_set mL hA, dA_set mR hA, ← integral_sub (dA_ig mL).integrableOn (dA_ig mR).integrableOn]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) ig.integrableOn.aestronglyMeasurable]

set_option maxHeartbeats 2000000 in
/-- **the two halves** -/
theorem Rec.halves (H : Y.Rec u w G A1 B1 d) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (hd : d * (Y.mA.real A1 * Y.mB.real B1) ≤ (1 + θ ^ 2 / 8) * Y.mM.real G) :
    ∃ (T : Set (Pt Y.M)) (m0 : K) (A' : ℕ → Set (Pt Y.A)) (B' : ℕ → Set (Pt Y.B)) (la : Measure (Pt Y.A)) (lb : Measure (Pt Y.B)), MeasurableSet T ∧ T ⊆ G ∧ 0 < Y.mM.real T ∧
      (∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) ∧ Pairwise (Function.onFun Disjoint A') ∧ Pairwise (Function.onFun Disjoint B') ∧
      (∀ᵐ m ∂Y.mM, m ∈ T → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l) ∧
      ENNReal.ofReal d * ∑' l, Y.mA (A' l) * Y.mB (B' l) ≤ ENNReal.ofReal ((1 + θ) * Y.mM.real T) ∧
      la Set.univ ≤ ENNReal.ofReal (2 * θ * Y.mM.real T) ∧ lb Set.univ ≤ ENNReal.ofReal (2 * θ * Y.mM.real T) ∧
      Y.mM (T ∩ {m | Y.rt u w (Y.pX m) = m0}) = 0 ∧
      (∀ A2, MeasurableSet A2 → |Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) < m0} ∩ Y.pA ⁻¹' A2) - Y.mM.real (T ∩ {m | m0 < Y.rt u w (Y.pX m)} ∩ Y.pA ⁻¹' A2)| ≤ (la A2).toReal) ∧
      (∀ B2, MeasurableSet B2 → |Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) < m0} ∩ Y.pB ⁻¹' B2) - Y.mM.real (T ∩ {m | m0 < Y.rt u w (Y.pX m)} ∩ Y.pB ⁻¹' B2)| ≤ (lb B2).toReal) := by
  classical
  set e := θ ^ 2 / 2 with he
  have e0 : 0 < e := by positivity
  obtain ⟨V, hVB, hL, hV, i, A', B', ν0, b1, b2, b3, b4, b5, b6⟩ := H.ball e0 (η := θ ^ 2 / 8) (by positivity) (by rw [he]; linarith) hd
  have iρ : Int (Y.rt u w) := Y.irt u w
  let N : ℕ → Set (Pt Y.M) := fun i => Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)
  have mN : ∀ i, MeasurableSet (N i) := hL.meas
  have mS : ∀ i, MeasurableSet (G ∩ N i) := fun i => H.mG.inter (mN i)
  let T := G ∩ N i
  have mT : MeasurableSet T := mS i
  set ν := Y.mM.real T with hν
  have ν0 : 0 < ν := ν0
  have νr : ∀ i, (Y.mM.restrict G).real (N i) = Y.mM.real (G ∩ N i) := fun i => by rw [measureReal_restrict_apply (mN i), Set.inter_comm]
  obtain ⟨m0, h1, h2⟩ := level (uniM Y.Z Y.cM) mT (iρ.comp Y.x) (ρ := 1 / 2) (by norm_num) (by norm_num)
  change Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) < m0}) ≤ 1 / 2 * ν at h1
  change 1 / 2 * ν ≤ Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) ≤ m0}) at h2
  set TL := T ∩ {m | Y.rt u w (Y.pX m) < m0} with hTL
  set TR := T ∩ {m | m0 < Y.rt u w (Y.pX m)} with hTR
  have mTL : MeasurableSet TL := mT.inter (meas_lt (iρ.comp Y.x) (Int.const _))
  have mTR : MeasurableSet TR := mT.inter (meas_lt (Int.const _) (iρ.comp Y.x))
  have h2 : Y.mM.real TR ≤ ν / 2 := by
    have mLE : MeasurableSet (T ∩ {m | Y.rt u w (Y.pX m) ≤ m0}) := mT.inter (meas_le (iρ.comp Y.x) (Int.const _))
    have : Y.mM.real TR + Y.mM.real (T ∩ {m | Y.rt u w (Y.pX m) ≤ m0}) = ν := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun m (h3 : m ∈ T ∧ m0 < Y.rt u w (Y.pX m)) (h4 : m ∈ T ∧ Y.rt u w (Y.pX m) ≤ m0) => absurd h3.2 (not_lt.mpr h4.2)) mLE, hν]
      congr 1; ext m
      simp only [hTR, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, ← and_or_left]
      exact ⟨fun h => h.1, fun h => ⟨h, lt_or_ge _ _⟩⟩
    linarith
  -- one hub is null
  have nul : Y.mM (T ∩ {m | Y.rt u w (Y.pX m) = m0}) = 0 := by
    by_contra hne
    have hX : Y.mX {x | Y.rt u w x = m0} ≠ 0 := fun h => hne (measure_mono_null (fun m hm => hm.2) (Y.pull_x0 h))
    obtain ⟨m, hm, h⟩ := nonempty_of_measure_ne_zero hne
    have h : Y.rt u w (Y.pX m) = m0 := h
    have := H.beta m hm.1 ⊤ fun hz => hX (measure_mono_null (fun x hx => by
      show ⊤ ≤ s (Y.rt u w x - Y.rt u w (Y.pX m))
      rw [(hx : Y.rt u w x = m0), h, sub_self]; exact (s_top.mpr rfl).ge) hz)
    simp at this
  have ν1 : ν ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans (loeb_le_one _))
  have e1 : e ≤ 1 / 2 := by rw [he]; nlinarith
  have ν2 : ν ^ 2 ≤ ν := by nlinarith
  set κ := e * ν ^ 2 / 8 with hκ
  have κ0 : 0 < κ := by positivity
  have κν : κ < ν := by nlinarith
  obtain ⟨I, dI, pI, cI⟩ := hL.cover (J := ∅) κ0 (by simp) (mN i) (fun k hk => by
    rcases hL.lam k i with h | h | h
    · exact Or.inl h
    · have := measureReal_mono (μ := Y.mM.restrict G) h
      change (Y.mM.restrict G).real (N i) ≤ (Y.mM.restrict G).real (N k) at this
      rw [νr i] at this
      exact absurd (this.trans hk) (not_le.mpr κν)
    · exact Or.inr h) κ0
  have pS : ∀ k ∈ I, 0 < Y.mM.real (G ∩ N k) := fun k hk => by rw [← νr]; exact (pI k hk).1
  have dV : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (V a) (V b) := fun a ha b hb hab => hV a b (pS a ha) (pS b hb) (dI a ha b hb hab)
  have dS : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (G ∩ N a) (G ∩ N b) := fun a ha b hb hab => (dI a ha b hb hab).mono Set.inter_subset_right Set.inter_subset_right
  have sub : ∀ k ∈ I, G ∩ N k ⊆ T := fun k hk m hm => ⟨hm.1, (pI k hk).2.2.1 hm.2⟩
  let IL := I.filter fun k => V k ⊆ Set.Iio m0
  let IR := I.filter fun k => ¬ V k ⊆ Set.Iio m0 ∧ V k ⊆ Set.Ioi m0
  let I0 := I.filter fun k => ¬ V k ⊆ Set.Iio m0 ∧ ¬ V k ⊆ Set.Ioi m0
  let XL := ⋃ k ∈ IL, G ∩ N k
  let XR := ⋃ k ∈ IR, G ∩ N k
  have mXL : MeasurableSet XL := Finset.measurableSet_biUnion _ fun k _ => mS k
  have mXR : MeasurableSet XR := Finset.measurableSet_biUnion _ fun k _ => mS k
  have sL : XL ⊆ TL := Set.iUnion₂_subset fun k hk m hm => ⟨sub k (mem_filter.mp hk).1 hm, (mem_filter.mp hk).2 hm.2⟩
  have sR : XR ⊆ TR := Set.iUnion₂_subset fun k hk m hm => ⟨sub k (mem_filter.mp hk).1 hm, (mem_filter.mp hk).2.2 hm.2⟩
  have dLR : Disjoint TL TR := Set.disjoint_left.mpr fun m (h3 : m ∈ T ∧ Y.rt u w (Y.pX m) < m0) (h4 : m ∈ T ∧ m0 < Y.rt u w (Y.pX m)) => lt_asymm h3.2 h4.2
  have c0 : #I0 ≤ 1 := card_le_one.mpr fun a ha b hb => by
    by_contra hab
    have key : ∀ k ∈ I0, m0 ∈ V k := fun k hk => by
      obtain ⟨-, h3, h4⟩ := mem_filter.mp hk
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h3; obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h4
      obtain ⟨c, D, hcD⟩ := hVB k
      have := (Bal.ord c D).out (x := y) (y := x) (hcD ▸ hy) (hcD ▸ hx) ⟨not_lt.mp hy', not_lt.mp hx'⟩
      rw [hcD]; exact this
    exact Set.disjoint_left.mp (dV a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) (key a ha) (key b hb)
  have rest : Y.mM.real (T \ (XL ∪ XR)) ≤ 2 * κ := by
    have h3 : T \ (XL ∪ XR) ⊆ G ∩ (N i \ ((⋃ j ∈ (∅ : Finset ℕ), N j) ∪ ⋃ k ∈ I, N k)) ∪ ⋃ k ∈ I0, G ∩ N k := fun m hm => by
      by_cases h : ∃ k ∈ I, m ∈ N k
      · right
        obtain ⟨k, hk, hmk⟩ := h
        refine Set.mem_biUnion (x := k) (mem_coe.mpr (mem_filter.mpr ⟨hk, ?_⟩)) ⟨hm.1.1, hmk⟩
        have a1 : ¬ V k ⊆ Set.Iio m0 := fun h' => hm.2 (Or.inl (Set.mem_biUnion (x := k) (mem_coe.mpr (mem_filter.mpr ⟨hk, h'⟩)) ⟨hm.1.1, hmk⟩))
        exact ⟨a1, fun h' => hm.2 (Or.inr (Set.mem_biUnion (x := k) (mem_coe.mpr (mem_filter.mpr ⟨hk, a1, h'⟩)) ⟨hm.1.1, hmk⟩))⟩
      · left
        refine ⟨hm.1.1, hm.1.2, fun h' => h ?_⟩
        simpa using h'
    have h4 : Y.mM.real (G ∩ (N i \ ((⋃ j ∈ (∅ : Finset ℕ), N j) ∪ ⋃ k ∈ I, N k))) ≤ κ := by
      rw [measureReal_restrict_apply ((mN i).diff ((Finset.measurableSet_biUnion _ fun k _ => mN k).union (Finset.measurableSet_biUnion _ fun k _ => mN k))), Set.inter_comm] at cI
      exact cI
    have h5 : Y.mM.real (⋃ k ∈ I0, G ∩ N k) ≤ κ := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ k ∈ I0, Y.mM.real (G ∩ N k) ≤ #I0 • κ := sum_le_card_nsmul _ _ _ fun k hk => by rw [← νr]; exact (pI k (mem_filter.mp hk).1).2.1
        _ ≤ 1 • κ := nsmul_le_nsmul_left κ0.le c0
        _ = κ := one_nsmul _
    calc _ ≤ _ := measureReal_mono h3
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * κ := by linarith
  -- the gain
  have gain := b6 I dI fun k hk => ⟨pS k hk, (pI k hk).2.2.1⟩
  have νL : ∑ k ∈ IL, Y.mM.real (G ∩ N k) ≤ ν / 2 := by
    rw [← measureReal_biUnion_finset (fun a ha b hb hab => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) fun k _ => mS k]
    exact (measureReal_mono sL).trans (by linarith)
  have νR : ∑ k ∈ IR, Y.mM.real (G ∩ N k) ≤ ν / 2 := by
    rw [← measureReal_biUnion_finset (fun a ha b hb hab => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) fun k _ => mS k]
    exact (measureReal_mono sR).trans h2
  have a1 := cs_a (Y := Y) (S := fun k => G ∩ N k) mS (J := IL) (fun a ha b hb => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (fun k hk => pS k (mem_filter.mp hk).1) ν0 νL
  have a2 := cs_a (Y := Y) (S := fun k => G ∩ N k) mS (J := IR) (fun a ha b hb => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (fun k hk => pS k (mem_filter.mp hk).1) ν0 νR
  have a3 : 2 / ν * ∫ a, Y.dB XL a ^ 2 ∂Y.mB ≤ ∑ j ∈ IL, (∫ a, Y.dB (G ∩ N j) a ^ 2 ∂Y.mB) / Y.mM.real (G ∩ N j) :=
    cs_a (Y := Y.swap) (S := fun k => G ∩ N k) mS (J := IL) (fun a ha b hb => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (fun k hk => pS k (mem_filter.mp hk).1) ν0 νL
  have a4 : 2 / ν * ∫ a, Y.dB XR a ^ 2 ∂Y.mB ≤ ∑ j ∈ IR, (∫ a, Y.dB (G ∩ N j) a ^ 2 ∂Y.mB) / Y.mM.real (G ∩ N j) :=
    cs_a (Y := Y.swap) (S := fun k => G ∩ N k) mS (J := IR) (fun a ha b hb => dS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (fun k hk => pS k (mem_filter.mp hk).1) ν0 νR
  have enI : ∑ k ∈ IL, Y.en (G ∩ N k) + ∑ k ∈ IR, Y.en (G ∩ N k) ≤ ∑ k ∈ I, Y.en (G ∩ N k) := by
    rw [← sum_union (Finset.disjoint_left.mpr fun k h3 h4 => (mem_filter.mp h4).2.1 (mem_filter.mp h3).2)]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _)) fun k _ _ => en_nn _
  have enJ : ∀ J : Finset ℕ, ∑ k ∈ J, Y.en (G ∩ N k) = ∑ k ∈ J, (∫ a, Y.dA (G ∩ N k) a ^ 2 ∂Y.mA) / Y.mM.real (G ∩ N k) + ∑ k ∈ J, (∫ a, Y.dB (G ∩ N k) a ^ 2 ∂Y.mB) / Y.mM.real (G ∩ N k) := fun J => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => add_div _ _ _
  rw [enJ, enJ] at enI
  have d1 := diff_a mT mXL mXR (sL.trans Set.inter_subset_left) (sR.trans Set.inter_subset_left) (dLR.mono sL sR)
  have d2 : ∫ a, (Y.dB XL a - Y.dB XR a) ^ 2 ∂Y.mB ≤ 2 * ∫ a, Y.dB XL a ^ 2 ∂Y.mB + 2 * ∫ a, Y.dB XR a ^ 2 ∂Y.mB - ∫ a, Y.dB T a ^ 2 ∂Y.mB + 2 * Y.mM.real (T \ (XL ∪ XR)) :=
    diff_a (Y := Y.swap) mT mXL mXR (sL.trans Set.inter_subset_left) (sR.trans Set.inter_subset_left) (dLR.mono sL sR)
  have p1 : 0 ≤ ∫ a, (Y.dA XL a - Y.dA XR a) ^ 2 ∂Y.mA := integral_nonneg fun _ => sq_nonneg _
  have p2 : 0 ≤ ∫ a, (Y.dB XL a - Y.dB XR a) ^ 2 ∂Y.mB := integral_nonneg fun _ => sq_nonneg _
  have gain' : 2 * (∫ a, Y.dA XL a ^ 2 ∂Y.mA + ∫ a, Y.dA XR a ^ 2 ∂Y.mA + ∫ a, Y.dB XL a ^ 2 ∂Y.mB + ∫ a, Y.dB XR a ^ 2 ∂Y.mB) ≤ ∫ a, Y.dA T a ^ 2 ∂Y.mA + ∫ a, Y.dB T a ^ 2 ∂Y.mB + e * ν ^ 2 := by
    have h3 : 2 / ν * (∫ a, Y.dA XL a ^ 2 ∂Y.mA + ∫ a, Y.dA XR a ^ 2 ∂Y.mA + ∫ a, Y.dB XL a ^ 2 ∂Y.mB + ∫ a, Y.dB XR a ^ 2 ∂Y.mB) ≤ (∫ a, Y.dA T a ^ 2 ∂Y.mA + ∫ a, Y.dB T a ^ 2 ∂Y.mB) / ν + e * ν := by
      have h4 : ∑ k ∈ I, Y.en (G ∩ N k) ≤ (∫ a, Y.dA T a ^ 2 ∂Y.mA + ∫ a, Y.dB T a ^ 2 ∂Y.mB) / ν + e * ν := gain
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 ν0.le
    have e3 : ∀ x : ℝ, 2 / ν * x * ν = 2 * x := fun x => by field_simp
    have e4 : ∀ x : ℝ, (x / ν + e * ν) * ν = x + e * ν ^ 2 := fun x => by field_simp
    rwa [e3, e4] at h5
  have eκ : κ = e * ν ^ 2 / 8 := hκ
  have q1 : ∫ a, (Y.dA XL a - Y.dA XR a) ^ 2 ∂Y.mA ≤ θ ^ 2 * ν ^ 2 := by
    have : 8 * κ = e * ν ^ 2 := by rw [eκ]; ring
    have h9 : θ ^ 2 * ν ^ 2 = 2 * (e * ν ^ 2) := by rw [he]; ring
    linarith
  have q2 : ∫ a, (Y.dB XL a - Y.dB XR a) ^ 2 ∂Y.mB ≤ θ ^ 2 * ν ^ 2 := by
    have : 8 * κ = e * ν ^ 2 := by rw [eκ]; ring
    have h9 : θ ^ 2 * ν ^ 2 = 2 * (e * ν ^ 2) := by rw [he]; ring
    linarith
  have r0 : 0 < θ * ν := mul_pos θ0 ν0
  have w1 := abs_a mT mXL mXR mTL mTR sL sR Set.inter_subset_left Set.inter_subset_left dLR r0
  have w2 : ∫ a, |Y.dB TL a - Y.dB TR a| ∂Y.mB ≤ (∫ a, (Y.dB XL a - Y.dB XR a) ^ 2 ∂Y.mB) / (2 * (θ * ν)) + (θ * ν) / 2 + Y.mM.real (T \ (XL ∪ XR)) :=
    abs_a (Y := Y.swap) mT mXL mXR mTL mTR sL sR Set.inter_subset_left Set.inter_subset_left dLR r0
  have fin : ∀ x : ℝ, x ≤ θ ^ 2 * ν ^ 2 → x / (2 * (θ * ν)) + (θ * ν) / 2 + Y.mM.real (T \ (XL ∪ XR)) ≤ 2 * θ * ν := fun x hx => by
    have h3 : x / (2 * (θ * ν)) ≤ θ * ν / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h4 : 2 * κ ≤ θ * ν := by
      have k1 : θ ^ 2 ≤ θ := by nlinarith
      have k2 : θ ^ 2 * ν ^ 2 ≤ θ * ν := mul_le_mul k1 ν2 (by positivity) θ0.le
      have k3 : 8 * κ = e * ν ^ 2 := by rw [eκ]; ring
      have k4 : θ ^ 2 * ν ^ 2 = 2 * (e * ν ^ 2) := by rw [he]; ring
      nlinarith
    linarith
  obtain ⟨la, la1, la2⟩ := meas_a mTL mTR
  obtain ⟨lb, lb1, lb2⟩ := meas_a (Y := Y.swap) mTL mTR
  refine ⟨T, m0, A', B', la, lb, mT, Set.inter_subset_left, ν0, b1, b2, b3, b4.mono fun m hm h => hm h.1 h.2, b5.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_, nul, la2, lb2⟩
  · refine mul_le_mul_of_nonneg_right ?_ ν0.le
    rw [he]; nlinarith
  · rw [la1]; exact ENNReal.ofReal_le_ofReal (w1.trans (fin _ q1))
  · exact le_trans (le_of_eq lb1) (ENNReal.ofReal_le_ofReal (w2.trans (fin _ q2)))
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.Rec.halves
