import Bend.LemL
import Bend.Beta5

/-!
# P1081, section 7: strips in a rectangle of nearly largest density
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- the middle of finitely many weights in a row -/
lemma middle {J : Finset ℕ} (hJ : J.Nonempty) (c : ℕ → K) (inj : ∀ i ∈ J, ∀ j ∈ J, c i = c j → i = j) (f : ℕ → ℝ) (f0 : ∀ j, 0 ≤ f j) {ε : ℝ} (hε : ∀ j ∈ J, f j ≤ ε) :
    ∃ k ∈ J, |∑ j ∈ J with c j < c k, f j - ∑ j ∈ J with c k < c j, f j| ≤ ε := by
  classical
  set σ := ∑ j ∈ J, f j
  have σ0 : 0 ≤ σ := sum_nonneg fun j _ => f0 j
  let S := J.filter fun k => σ / 2 ≤ ∑ j ∈ J with c j ≤ c k, f j
  obtain ⟨km, hkm, hm⟩ := J.exists_max_image c hJ
  have neS : S.Nonempty := ⟨km, mem_filter.mpr ⟨hkm, by rw [filter_true_of_mem fun j hj => hm j hj]; exact half_le_self σ0⟩⟩
  obtain ⟨k, hkS, hk⟩ := S.exists_min_image c neS
  obtain ⟨hkJ, h1⟩ := mem_filter.mp hkS
  have split : ∑ j ∈ J with c j ≤ c k, f j = ∑ j ∈ J with c j < c k, f j + f k := by
    have : J.filter (fun j => c j ≤ c k) = insert k (J.filter fun j => c j < c k) := by
      ext j; simp only [mem_filter, mem_insert]
      refine ⟨fun h => h.2.lt_or_eq.elim (fun h' => Or.inr ⟨h.1, h'⟩) fun h' => Or.inl (inj j h.1 k hkJ h'), fun h => h.elim (fun h => by rw [h]; exact ⟨hkJ, le_rfl⟩) fun h => ⟨h.1, h.2.le⟩⟩
    rw [this, sum_insert (by simp), add_comm]
  have tot : ∑ j ∈ J with c j ≤ c k, f j + ∑ j ∈ J with c k < c j, f j = σ := by
    have := sum_filter_add_sum_filter_not J (fun j => c j ≤ c k) f
    simpa only [not_le] using this
  have low : ∑ j ∈ J with c j < c k, f j ≤ σ / 2 := by
    by_cases ne : (J.filter fun j => c j < c k).Nonempty
    · obtain ⟨k1, h2, h3⟩ := exists_max_image _ c ne
      obtain ⟨h4, h5⟩ := mem_filter.mp h2
      have : J.filter (fun j => c j ≤ c k1) = J.filter fun j => c j < c k := by
        ext j; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.trans_lt h5⟩, fun h => ⟨h.1, h3 j (mem_filter.mpr h)⟩⟩
      by_contra hc
      exact absurd (hk k1 (mem_filter.mpr ⟨h4, by rw [this]; exact (not_le.mp hc).le⟩)) (not_le.mpr h5)
    · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]; linarith
  have := hε k hkJ
  exact ⟨k, hkJ, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma add_pos' {c z : K} (h : s c < s z) (hc : 0 < c) : 0 < c + z := (ap_of_lt h).pos hc
lemma add_neg' {c z : K} (h : s c < s z) (hc : c < 0) : c + z < 0 := by
  have := add_pos' (c := -c) (z := -z) (by rwa [s_neg, s_neg]) (neg_pos.mpr hc); linarith

namespace Sys
variable {Y : Sys} {u w p : Fin 4 → K} {G : Set (Pt Y.M)} {A1 : Set (Pt Y.A)} {B1 : Set (Pt Y.B)} {d : ℝ}

/-- **the contradiction in one box** (as in P1080, with a small rest) -/
theorem fin15 (d0 : 0 < d)
    (dens : ∀ A' ⊆ A1, ∀ B' ⊆ B1, MeasurableSet A' → MeasurableSet B' → Y.mM.real (G ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B')) ≤ d * (Y.mA.real A' * Y.mB.real B'))
    {T L R : Set (Pt Y.M)} (TG : T ⊆ G) (ν0 : 0 < Y.mM.real T) (LT : L ⊆ T) (RT : R ⊆ T) {A' : ℕ → Set (Pt Y.A)} {B' : ℕ → Set (Pt Y.B)}
    (b1 : ∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) (b2 : Pairwise (Function.onFun Disjoint A')) (b3 : Pairwise (Function.onFun Disjoint B'))
    (b4 : ∀ᵐ m ∂Y.mM, m ∈ T → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l)
    (b5 : ENNReal.ofReal d * ∑' l, Y.mA (A' l) * Y.mB (B' l) ≤ ENNReal.ofReal ((1 + 1 / 1000) * Y.mM.real T)) {la : Measure (Pt Y.A)} {lb : Measure (Pt Y.B)}
    (la1 : la Set.univ ≤ ENNReal.ofReal (4 / 1000 * Y.mM.real T)) (lb1 : lb Set.univ ≤ ENNReal.ofReal (4 / 1000 * Y.mM.real T)) {v : Fin 4 → K}
    (sL : ∀ᵐ m ∂Y.mM, m ∈ L → Y.vS v m < 0) (sR : ∀ᵐ m ∂Y.mM, m ∈ R → 0 < Y.vS v m)
    (la2 : ∀ A2, MeasurableSet A2 → Y.mM.real (T ∩ Y.pA ⁻¹' A2) ≤ 2 * Y.mM.real (R ∩ Y.pA ⁻¹' A2) + (la A2).toReal)
    (lb2 : ∀ B2, MeasurableSet B2 → Y.mM.real (T ∩ Y.pB ⁻¹' B2) ≤ 2 * Y.mM.real (L ∩ Y.pB ⁻¹' B2) + (lb B2).toReal) : False := by
  classical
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
  obtain ⟨t0, t1, t2⟩ := level (uni Y.Z Y.cA) mAl (Y.iA v) (ρ := 1 / 8) (by norm_num) (by norm_num)
  set A2 := A' l ∩ {a | Y.vA v a ≤ t0} with hA2
  set A3 := A' l ∩ {a | Y.vA v a < t0} with hA3
  set B2 := B' l ∩ {b | -t0 ≤ Y.vB v b} with hB2
  have mA2 : MeasurableSet A2 := mAl.inter (meas_le (Y.iA v) (Int.const _))
  have mA3 : MeasurableSet A3 := mAl.inter (meas_lt (Y.iA v) (Int.const _))
  have mB2 : MeasurableSet B2 := mBl.inter (meas_le (Int.const _) (Y.iB v))
  have bx : ∀ᵐ m ∂Y.mM, m ∈ T → (Y.pA m ∈ A' l ↔ Y.pB m ∈ B' l) := by
    filter_upwards [b4] with m hm h
    obtain ⟨l', h1, h2⟩ := hm h
    by_cases e : l = l'
    · subst e; exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h3 => absurd h1 (Set.disjoint_left.mp (b2 e) h3), fun h3 => absurd h2 (Set.disjoint_left.mp (b3 e) h3)⟩
  have dn : ∀ A'' ⊆ A' l, ∀ B'' ⊆ B' l, MeasurableSet A'' → MeasurableSet B'' → ∀ S : Set (Pt Y.M), (∀ᵐ m ∂Y.mM, m ∈ S → m ∈ T ∧ Y.pA m ∈ A'' ∧ Y.pB m ∈ B'') →
      Y.mM.real S ≤ d * (Y.mA.real A'' * Y.mB.real B'') := fun A'' h1 B'' h2 h3 h4 S hS => by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (dens A'' (h1.trans sA) B'' (h2.trans sB) h3 h4)
    filter_upwards [hS] with m hm h
    exact ⟨TG (hm h).1, (hm h).2⟩
  have la3 : (la A2).toReal ≤ (la (A' l)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have lb3 : (lb B2).toReal ≤ (lb (B' l)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hl' : (la (A' l)).toReal + (lb (B' l)).toReal + d * (Y.mA.real (A' l) * Y.mB.real (B' l)) < (1 + 1 / 100) * Y.mM.real (T ∩ Y.pA ⁻¹' A' l) := by
    have := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hl
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal d0.le,
      ENNReal.toReal_ofReal (by norm_num)] at this
    exact this
  have hν : Y.mM.real (T ∩ Y.pA ⁻¹' A' l) ≤ d * (Y.mA.real (A' l) * Y.mB.real (B' l)) :=
    dn _ le_rfl _ le_rfl mAl mBl _ (by filter_upwards [bx] with m hm h using ⟨h.1, h.2, (hm h.1).mp h.2⟩)
  have νl0 : 0 < Y.mM.real (T ∩ Y.pA ⁻¹' A' l) := by
    have h1 : 0 ≤ (la (A' l)).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (lb (B' l)).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ d * (Y.mA.real (A' l) * Y.mB.real (B' l)) := mul_nonneg d0.le (by positivity)
    linarith
  have αβ : 0 < Y.mA.real (A' l) * Y.mB.real (B' l) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos d0.le (not_lt.mp hc)
    linarith
  have α0 : 0 < Y.mA.real (A' l) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    rw [← h, zero_mul] at αβ; exact lt_irrefl _ αβ
  have β0 : 0 < Y.mB.real (B' l) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    rw [← h, mul_zero] at αβ; exact lt_irrefl _ αβ
  refine step7 (a2 := Y.mA.real A2) (a3 := Y.mA.real A3) (b := Y.mB.real B2) (n2 := Y.mM.real (T ∩ Y.pA ⁻¹' A2)) (m2 := Y.mM.real (T ∩ Y.pB ⁻¹' B2))
    (R2 := Y.mM.real (R ∩ Y.pA ⁻¹' A2)) (L2 := Y.mM.real (L ∩ Y.pB ⁻¹' B2))
    d0 α0 β0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg measureReal_nonneg (measureReal_mono Set.inter_subset_left) hl' hν t2 (measureReal_mono Set.inter_subset_left) t1 ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : Y.mM.real (T ∩ Y.pA ⁻¹' (A' l \ A2)) ≤ d * (Y.mA.real (A' l \ A2) * Y.mB.real (B' l)) :=
      dn _ Set.sdiff_subset _ le_rfl (mAl.diff mA2) mBl _ (by filter_upwards [bx] with m hm h using ⟨h.1, h.2, (hm h.1).mp h.2.1⟩)
    rw [measureReal_sdiff Set.inter_subset_left mA2] at h1
    refine le_trans ((measureReal_mono fun m hm => ?_).trans (measureReal_union_le _ _)) (add_le_add_right h1 _)
    by_cases h : Y.pA m ∈ A2
    · exact Or.inl ⟨hm.1, h⟩
    · exact Or.inr ⟨hm.1, hm.2, h⟩
  · have h1 := la2 A2 mA2; linarith
  · refine dn _ Set.inter_subset_left _ Set.inter_subset_left mA2 mB2 _ ?_
    filter_upwards [bx, sR] with m h1 h2 h
    refine ⟨RT h.1, h.2, (h1 (RT h.1)).mp h.2.1, ?_⟩
    have h3 : 0 < Y.vA v (Y.pA m) + Y.vB v (Y.pB m) := h2 h.1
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
  · have h1 := lb2 B2 mB2; linarith
  · refine dn _ Set.inter_subset_left _ Set.inter_subset_left mA3 mB2 _ ?_
    filter_upwards [bx, sL] with m h1 h2 h
    refine ⟨LT h.1, ⟨(h1 (LT h.1)).mpr h.2.1, ?_⟩, h.2⟩
    have h3 : Y.vA v (Y.pA m) + Y.vB v (Y.pB m) < 0 := h2 h.1
    have h4 : -t0 ≤ Y.vB v (Y.pB m) := h.2.2
    show Y.vA v (Y.pA m) < t0
    linarith

/-- **the boxes of a strip** -/
lemma boxes15 (mA1 : MeasurableSet A1) (mB1 : MeasurableSet B1) (inA : ∀ m ∈ G, Y.pA m ∈ A1) (inB : ∀ m ∈ G, Y.pB m ∈ B1) (mG : MeasurableSet G) (v : Fin 4 → K) (D : K) :
    ∃ (A' : ℕ → Set (Pt Y.A)) (B' : ℕ → Set (Pt Y.B)), (∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) ∧ Pairwise (Function.onFun Disjoint A') ∧
      Pairwise (Function.onFun Disjoint B') ∧ (∀ l, ∀ a ∈ A' l, ∀ b ∈ B' l, s D < s (Y.vA v a + Y.vB v b)) ∧ ∀ᵐ m ∂Y.mM, m ∈ G → s D < s (Y.vS v m) → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l := by
  classical
  obtain ⟨e, he⟩ := Y.quA (Y.iA v)
  let good : ℕ → Prop := fun l => ∀ l' < l, ¬ s D < s (e l - e l')
  let A' : ℕ → Set (Pt Y.A) := fun l => if good l then A1 ∩ {a | s D < s (Y.vA v a - e l)} else ∅
  let B' : ℕ → Set (Pt Y.B) := fun l => if good l then B1 ∩ {b | s D < s (Y.vB v b + e l)} else ∅
  have mA' : ∀ {l a}, a ∈ A' l ↔ good l ∧ a ∈ A1 ∧ s D < s (Y.vA v a - e l) := fun {l a} => by
    by_cases h : good l <;> simp [A', h]
  have mB' : ∀ {l b}, b ∈ B' l ↔ good l ∧ b ∈ B1 ∧ s D < s (Y.vB v b + e l) := fun {l a} => by
    by_cases h : good l <;> simp [B', h]
  have gd : ∀ l l', good l → good l' → l ≠ l' → ¬ s D < s (e l - e l') := fun l l' h h' hne => by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [s_swap]; exact h' l h1
    · exact h l' h1
  refine ⟨A', B', fun l => ⟨?_, ?_, fun a ha => (mA'.mp ha).2.1, fun b hb => (mB'.mp hb).2.1⟩, fun l l' hne => ?_, fun l l' hne => ?_, fun l a ha b hb => ?_, ?_⟩
  · by_cases h : good l
    · simp only [A', if_pos h]; exact mA1.inter (meas_slt (Int.const _) ((Y.iA v).sub (Int.const _)))
    · simp only [A', if_neg h]; exact MeasurableSet.empty
  · by_cases h : good l
    · simp only [B', if_pos h]; exact mB1.inter (meas_slt (Int.const _) ((Y.iB v).add (Int.const _)))
    · simp only [B', if_neg h]; exact MeasurableSet.empty
  · refine Set.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨g1, _, h1⟩ := mA'.mp h1; obtain ⟨g2, _, h2⟩ := mA'.mp h2
    refine gd l l' g1 g2 hne ?_
    rw [show e l - e l' = (Y.vA v a - e l') - (Y.vA v a - e l) by ring]; exact s_sub' h2 h1
  · refine Set.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨g1, _, h1⟩ := mB'.mp h1; obtain ⟨g2, _, h2⟩ := mB'.mp h2
    refine gd l l' g1 g2 hne ?_
    rw [show e l - e l' = (Y.vB v a + e l) - (Y.vB v a + e l') by ring]; exact s_sub' h1 h2
  · rw [show Y.vA v a + Y.vB v b = (Y.vA v a - e l) + (Y.vB v b + e l) by ring]
    exact s_add' (mA'.mp ha).2.2 (mB'.mp hb).2.2
  · have mE : MeasurableSet {m | m ∈ G ∧ s D < s (Y.vS v m)} := mG.inter (meas_slt (Int.const _) (Y.iS v))
    have h1 := Y.cls_ba mE (fun b => {a | s D < s (Y.vA v a + Y.vB v b)}) fun m hm b hb => by
      have eb : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev hb (Y.iB v)
      show s D < s (Y.vA v (Y.pA m) + Y.vB v b)
      rw [← eb]; exact hm.2
    filter_upwards [h1] with m h1 hm h3
    obtain ⟨l0, hl0⟩ := he.ball (-Y.vB v (Y.pB m)) (s D) (by simp only [sub_neg_eq_add]; exact h1 ⟨hm, h3⟩)
    have ex : ∃ l, s D < s (e l + Y.vB v (Y.pB m)) := ⟨l0, by rwa [sub_neg_eq_add] at hl0⟩
    have hl := Nat.find_spec ex
    have hg : good (Nat.find ex) := fun l' hl' h4 => Nat.find_min ex hl' (by
      rw [show e l' + Y.vB v (Y.pB m) = (e (Nat.find ex) + Y.vB v (Y.pB m)) - (e (Nat.find ex) - e l') by ring]; exact s_sub' hl h4)
    refine ⟨Nat.find ex, mA'.mpr ⟨hg, inA m hm, ?_⟩, mB'.mpr ⟨hg, inB m hm, by rw [add_comm]; exact hl⟩⟩
    rw [show Y.vA v (Y.pA m) - e (Nat.find ex) = Y.vS v m - (e (Nat.find ex) + Y.vB v (Y.pB m)) by unfold vS; ring]
    exact s_sub' h3 hl

/-- two strips at one place: `w` is fixed there -/
lemma place {r1 r2 al U W q : K} (f1 : s (1 : K) ≤ s r1) (hU : s (1 : K) < s (U - al)) (h2 : s r2 = s (1 : K)) (h : s (1 : K) < s (r1 * U + r2 * W - q)) : s (1 : K) < s (W - (q - r1 * al) / r2) := by
  have r0 := s1_ne h2
  have h3 := s_sub' h (hU.trans_le (s_mul_fin f1))
  rw [show r1 * U + r2 * W - q - (U - al) * r1 = (W - (q - r1 * al) / r2) * r2 by field_simp; ring, s_mul_one h2] at h3
  exact h3

set_option maxHeartbeats 2000000 in
/-- **section 7** -/
theorem PD.last (hLP : Y.LP) (H : Y.PD u w p G) {al be : K} (hab : al + be = 1) (hu : ∀ m ∈ G, s (1 : K) < s (Y.vA u (Y.pA m) - al) ∧ s (1 : K) < s (Y.vB u (Y.pB m) - be))
    {Ac : Set (Pt Y.A)} (mAc : MeasurableSet Ac) (hAc : ∀ m ∈ G, Y.pA m ∈ Ac) (nAc : ∀ ρ : K, Y.mA (Ac ∩ {a | s (1 : K) < s (Y.vA w a - ρ)}) = 0) : False := by
  classical
  obtain ⟨β, hβ⟩ := H.fw
  let A0 := (Ac ∩ {a | s (1 : K) < s (Y.vA u a - al)}) ∩ {a | s (1 : K) ≤ s (Y.vA w a - β)}
  let B0 := {b | s (1 : K) < s (Y.vB u b - be)} ∩ {b | s (1 : K) ≤ s (Y.vB w b + β)}
  have mA0 : MeasurableSet A0 := (mAc.inter (meas_slt (Int.const _) ((Y.iA u).sub (Int.const _)))).inter (meas_sle (Int.const _) ((Y.iA w).sub (Int.const _)))
  have mB0 : MeasurableSet B0 := (meas_slt (Int.const _) ((Y.iB u).sub (Int.const _))).inter (meas_sle (Int.const _) ((Y.iB w).add (Int.const _)))
  have hGG : ∀ m ∈ G, Y.pA m ∈ A0 ∧ Y.pB m ∈ B0 := fun m hm => ⟨⟨⟨hAc m hm, (hu m hm).1⟩, (hβ m hm).1⟩, (hu m hm).2, (hβ m hm).2⟩
  obtain ⟨A1, hA1, B1, hB1, d, d0, mA1, mB1, G0, dens, hd⟩ := dense_rect (η := (1 / 1000 : ℝ) ^ 2 / 100000) H.G0 mA0 mB0 hGG (by norm_num)
  have pA1 : ∀ a ∈ A1, a ∈ Ac ∧ s (1 : K) < s (Y.vA u a - al) ∧ s (1 : K) ≤ s (Y.vA w a - β) := fun a ha => ⟨(hA1 ha).1.1, (hA1 ha).1.2, (hA1 ha).2⟩
  have pB1 : ∀ b ∈ B1, s (1 : K) < s (Y.vB u b - be) ∧ s (1 : K) ≤ s (Y.vB w b + β) := fun b hb => ⟨(hB1 hb).1, (hB1 hb).2⟩
  have H1 := H.mono (G' := G ∩ (Y.pA ⁻¹' A1 ∩ Y.pB ⁻¹' B1)) Set.inter_subset_left (H.mG.inter ((Y.mpA mA1).inter (Y.mpB mB1))) fun hz => by rw [Measure.real, hz] at G0; exact lt_irrefl _ G0
  obtain ⟨G', hG', H', dG, t, V, hL, hV, hV2⟩ := H1.strips hLP
  have inA : ∀ m ∈ G', Y.pA m ∈ A1 := fun m hm => (hG' hm).2.1
  have inB : ∀ m ∈ G', Y.pB m ∈ B1 := fun m hm => (hG' hm).2.2
  have dens' : ∀ A' ⊆ A1, ∀ B' ⊆ B1, MeasurableSet A' → MeasurableSet B' → Y.mM.real (G' ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B')) ≤ d * (Y.mA.real A' * Y.mB.real B') := fun A' h1 B' h2 m1 m2 =>
    le_trans (measureReal_mono (Set.inter_subset_inter_left _ fun m hm => (hG' hm).1)) (dens A' h1 B' h2 m1 m2)
  have hd' : d * (Y.mA.real A1 * Y.mB.real B1) ≤ (1 + (1 / 1000 : ℝ) ^ 2 / 100000) * Y.mM.real G' := by
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine ((measureReal_mono (Set.subset_sdiff_union _ G')).trans (measureReal_union_le _ _)).trans ?_
    rw [Measure.real, dG, ENNReal.toReal_zero, zero_add]
  set N := fun i => G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t i) with hN
  choose A' B' b1 b2 b3 b6 b4 using fun i => boxes15 (Y := Y) mA1 mB1 inA inB H'.mG (fo u w p (t i)) (t i).2.2
  have DN : ∀ i m, m ∈ N i → (t i).2.2 ≠ 0 := fun i m hm e => by
    have h1 : s (t i).2.2 < s (Y.rt p u (Y.pX m) - (t i).1 - (t i).2.1 * Y.rt w u (Y.pX m)) := hm.2
    rw [e, s_top.mpr rfl] at h1; exact not_top_lt h1
  have inbox : ∀ i, ∀ᵐ m ∂Y.mM, m ∈ N i → ∃ l, Y.pA m ∈ A' i l ∧ Y.pB m ∈ B' i l := fun i => by
    by_cases D0 : (t i).2.2 = 0
    · exact ae_of_all _ fun m hm => absurd D0 (DN i m hm)
    · filter_upwards [H'.stS (t i) D0, b4 i] with m h1 h2 hm using h2 hm.1 ((h1 hm.1).mp hm.2)
  let Q : ℕ → Set (Pt Y.B × Pt Y.A) := fun i => ⋃ l, B' i l ×ˢ A' i l
  have mQ : ∀ i, MeasurableSet (Q i) := fun i => MeasurableSet.iUnion fun l => (b1 i l).2.1.prod (b1 i l).1
  have eQ : ∀ i, (Y.mB.prod Y.mA) (Q i) = ∑' l, Y.mA (A' i l) * Y.mB (B' i l) := fun i => by
    rw [measure_iUnion (fun l l' h => Set.disjoint_prod.mpr (Or.inl (b3 i h))) fun l => (b1 i l).2.1.prod (b1 i l).1]
    exact tsum_congr fun l => by rw [Measure.prod_prod, mul_comm]
  have QS : ∀ i, Q i ⊆ B1 ×ˢ A1 := fun i => Set.iUnion_subset fun l => Set.prod_mono (b1 i l).2.2.2 (b1 i l).2.2.1
  -- the strips of `J` have disjoint boxes
  have key : ∀ j k, 0 < Y.mM.real (N j) → 0 < Y.mM.real (N k) → Disjoint (N j) (N k) → (Y.mB.prod Y.mA) (Q j ∩ Q k) = 0 := fun j k hj hk dis => by
    have ne : ∀ j, 0 < Y.mM.real (N j) → ∃ m, m ∈ N j := fun j hj => by
      by_contra hc; push Not at hc
      rw [Set.eq_empty_iff_forall_notMem.mpr hc, measureReal_empty] at hj; exact lt_irrefl _ hj
    obtain ⟨mj, hmj⟩ := ne j hj; obtain ⟨mk, hmk⟩ := ne k hk
    obtain ⟨E, r1, r2, E0, k1, k2, f1, f2, one, w1, w2, -, -⟩ := cmp (y := Y.rt w u) (z := Y.rt p u) (t := t j) (t' := t k)
      (fun h => Set.disjoint_left.mp dis hmj ⟨hmj.1, h _ (H'.yx _ hmj.1) hmj.2⟩) (fun h => Set.disjoint_left.mp dis ⟨hmk.1, h _ (H'.yx _ hmk.1) hmk.2⟩ hmk)
    rw [Measure.measure_prod_null ((mQ j).inter (mQ k))]
    refine ae_of_all _ fun b => ?_
    show Y.mA (Prod.mk b ⁻¹' (Q j ∩ Q k)) = 0
    have small : ∀ a, (b, a) ∈ Q j ∩ Q k → a ∈ A1 ∧ b ∈ B1 ∧ s (1 : K) < s (r1 * (Y.vA u a + Y.vB u b) + r2 * (Y.vA w a + Y.vB w b) - 0) := fun a ha => by
      refine ⟨(QS j ha.1).2, (QS j ha.1).1, ?_⟩
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp ha.1; obtain ⟨l', hl'⟩ := Set.mem_iUnion.mp ha.2
      have c1 := b6 j l a hl.2 b hl.1; have c2 := b6 k l' a hl'.2 b hl'.1
      rw [vA_fo, vB_fo] at c1 c2
      have := two_lines (P := Y.vA p a + Y.vB p b) (U := Y.vA u a + Y.vB u b) (W := Y.vA w a + Y.vB w b) (q := 0) (q' := 0) E0 k1 k2 w1 w2
        (c1.trans_eq (congrArg s (by ring))) (c2.trans_eq (congrArg s (by ring)))
      rwa [sub_zero, zero_div] at this
    have hU : ∀ a ∈ A1, b ∈ B1 → s (1 : K) < s (Y.vA u a + Y.vB u b - 1) := fun a ha hb => by
      have := s_add' (pA1 a ha).2.1 (pB1 b hb).1
      rwa [show Y.vA u a - al + (Y.vB u b - be) = Y.vA u a + Y.vB u b - (al + be) by ring, hab] at this
    by_cases hr : s r2 = s (1 : K)
    · refine nulls (nAc ((0 - r1 * 1) / r2 - Y.vB w b)) fun a ha => ?_
      obtain ⟨c1, c2, c3⟩ := small a ha
      have := place f1 (hU a c1 c2) hr c3
      exact ⟨(pA1 a c1).1, by show s (1 : K) < s (Y.vA w a - ((0 - r1 * 1) / r2 - Y.vB w b)); rwa [show Y.vA w a - ((0 - r1 * 1) / r2 - Y.vB w b) = Y.vA w a + Y.vB w b - (0 - r1 * 1) / r2 by ring]⟩
    · have hr' : s (1 : K) < s r2 := lt_of_le_of_ne f2 (Ne.symm hr)
      have r1' : s r1 = s (1 : K) := one.resolve_right hr
      refine nulls (measure_empty (μ := Y.mA)) fun a ha => ?_
      obtain ⟨c1, c2, c3⟩ := small a ha
      have fW : s (1 : K) ≤ s (Y.vA w a + Y.vB w b) := by
        have := s_add (pA1 a c1).2.2 (pB1 b c2).2
        rwa [show Y.vA w a - β + (Y.vB w b + β) = Y.vA w a + Y.vB w b by ring] at this
      have h3 := s_sub' (s_sub' c3 (hr'.trans_le (s_mul_fin fW))) ((hU a c1 c2).trans_le (s_mul_fin f1))
      rw [show r1 * (Y.vA u a + Y.vB u b) + r2 * (Y.vA w a + Y.vB w b) - 0 - r2 * (Y.vA w a + Y.vB w b) - (Y.vA u a + Y.vB u b - 1) * r1 = r1 by ring, r1'] at h3
      exact absurd h3 (lt_irrefl _)
  -- the run
  obtain ⟨i, J, ν0, hi, dJ, pJ, rest, typ, bal⟩ := run (Y := Y) H'.mG H'.G0 (N := N) (fun i => Set.inter_subset_left) hL hV hV2 (fun i => d * (Y.mB.prod Y.mA).real (Q i)) (C0 := d * (Y.mA.real A1 * Y.mB.real B1))
    (ξ := 1 / 1000) (by norm_num) (by norm_num) (fun i => by
      have h1 : Y.mM (N i) ≤ ENNReal.ofReal d * (Y.mB.prod Y.mA) (Q i) := by
        refine (measure_mono_ae (t := ⋃ l, G' ∩ (Y.pA ⁻¹' A' i l ∩ Y.pB ⁻¹' B' i l)) ?_).trans ((measure_iUnion_le _).trans ?_)
        · filter_upwards [inbox i] with m hm h
          obtain ⟨l, h1, h2⟩ := hm h; exact Set.mem_iUnion.mpr ⟨l, h.1, h1, h2⟩
        · rw [eQ, ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun l => ?_
          have := dens' _ (b1 i l).2.2.1 _ (b1 i l).2.2.2 (b1 i l).1 (b1 i l).2.1
          have := ENNReal.ofReal_le_ofReal this
          rwa [ofReal_measureReal, ENNReal.ofReal_mul d0.le, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal] at this
      have h2 := ENNReal.toReal_mono (by finiteness) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal d0.le] at h2)
    (fun J dJ pJ => by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ d0.le
      have pw : (J : Set ℕ).Pairwise fun i j => AEDisjoint (Y.mB.prod Y.mA) (Q i) (Q j) := fun i hi j hj hij => key i j (pJ i hi) (pJ j hj) (dJ i hi j hj hij)
      rw [← measureReal_biUnion_finset₀ pw fun i _ => (mQ i).nullMeasurableSet]
      refine (measureReal_mono (Set.iUnion₂_subset fun i _ => QS i)).trans (le_of_eq ?_)
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]; rfl) hd'
  -- the typical strips are ordered
  have ord : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → (t j).1 - (t k).1 ≠ 0 ∧ s ((t j).1 - (t k).1) ≤ s (t j).2.2 ∧ s ((t j).1 - (t k).1) < s ((t j).2.1 - (t k).2.1) := fun j hj k hk hjk => by
    have nn : ∀ j ∈ J, Y.mM (N j) ≠ 0 := fun j hj h => by have := (pJ j hj).1; rw [Measure.real, h] at this; exact lt_irrefl _ this
    obtain ⟨E, r1, r2, al', be', E0, k1, k2, f1, f2, one, w1, w2, Q0⟩ := H'.cross (t := t j) (t' := t k) (hL.meas j) (hL.meas k) (nn j hj) (nn k hk) (dJ j hj k hk hjk)
      (Q := {m | m ∈ N i ∧ (Y.ka (Y.pA m) (N j) ≠ 0 ∧ Y.ka (Y.pA m) (N k) ≠ 0) ∧ Y.kb (Y.pB m) (N j) ≠ 0 ∧ Y.kb (Y.pB m) (N k) ≠ 0}) (fun m hm => hm.2) (typ j hj k hk)
    have hr : s r2 ≠ s (1 : K) := fun hr => Q0 (nulls (pull_a0 (nAc ((al' - r1 * al) / r2))) fun m hm => by
      have ha := pA1 _ (inA m hm.1.1.1)
      exact ⟨ha.1, place f1 ha.2.1 hr hm.2.1⟩)
    have r1' : s r1 = s (1 : K) := one.resolve_right hr
    have hr' : s (1 : K) < s r2 := lt_of_le_of_ne f2 (Ne.symm hr)
    have e1 : s ((t j).1 - (t k).1) = s E := by rw [k1, s_mul_one r1']
    refine ⟨fun h => E0 (s_top.mp (by rw [← e1, h]; exact s_top.mpr rfl)), by rw [e1]; exact w1, ?_⟩
    rw [e1, k2, mul_comm]
    have := (s_mul_lt E0).mpr hr'
    rwa [one_mul] at this
  have JN : J.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc] at rest
    simp only [notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty] at rest
    linarith
  obtain ⟨k, hk, mid⟩ := middle JN (fun j => (t j).1) (fun i hi j hj h => by
    by_contra hij; exact (ord i hi j hj hij).1 (sub_eq_zero.mpr h)) (fun j => Y.mM.real (N j)) (fun j => measureReal_nonneg) (ε := 1 / 1000 * Y.mM.real (N i)) fun j hj => (pJ j hj).2.1
  set JL := J.filter fun j => (t j).1 < (t k).1 with hJL
  set JR := J.filter fun j => (t k).1 < (t j).1 with hJR
  have LJ : JL ⊆ J := filter_subset _ _
  have RJ : JR ⊆ J := filter_subset _ _
  have dLR : Disjoint JL JR := Finset.disjoint_left.mpr fun j h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  set SL := ⋃ j ∈ JL, N j with hSL
  set SR := ⋃ j ∈ JR, N j with hSR
  have mSL : MeasurableSet SL := Finset.measurableSet_biUnion _ fun j _ => hL.meas j
  have mSR : MeasurableSet SR := Finset.measurableSet_biUnion _ fun j _ => hL.meas j
  have mass : ∀ I ⊆ J, Y.mM.real (⋃ j ∈ I, N j) = ∑ j ∈ I, Y.mM.real (N j) := fun I hI => measureReal_biUnion_finset (fun a ha b hb hab => dJ a (hI ha) b (hI hb) hab) fun j _ => hL.meas j
  have LT : SL ⊆ N i := Set.iUnion₂_subset fun j hj => (pJ j (LJ hj)).2.2
  have RT : SR ⊆ N i := Set.iUnion₂_subset fun j hj => (pJ j (RJ hj)).2.2
  obtain ⟨balA, balB⟩ := bal JL LJ JR RJ dLR
  rw [← hSL, ← hSR, mass JL LJ, mass JR RJ] at balA balB
  have rest2 : Y.mM.real (N i \ (SL ∪ SR)) ≤ 2 / 1000 * Y.mM.real (N i) := by
    have h1 : N i \ (SL ∪ SR) ⊆ (N i \ ⋃ j ∈ J, N j) ∪ N k := fun m hm => by
      by_cases h : m ∈ ⋃ j ∈ J, N j
      · obtain ⟨j, hj, hmj⟩ := Set.mem_iUnion₂.mp h
        by_cases hjk : j = k
        · exact Or.inr (hjk ▸ hmj)
        · rcases lt_or_gt_of_ne (sub_ne_zero.mp (ord j hj k hk hjk).1) with h' | h'
          · exact absurd (Or.inl (Set.mem_biUnion (x := j) (mem_coe.mpr (mem_filter.mpr ⟨hj, h'⟩)) hmj)) hm.2
          · exact absurd (Or.inr (Set.mem_biUnion (x := j) (mem_coe.mpr (mem_filter.mpr ⟨hj, h'⟩)) hmj)) hm.2
      · exact Or.inl ⟨hm.1, h⟩
    have := (measureReal_mono (μ := Y.mM) h1).trans (measureReal_union_le _ _)
    have := (pJ k hk).2.1
    linarith
  -- the sign of the middle form
  have pu : ∀ᵐ m ∂Y.mM, m ∈ G' → 0 < Y.vX u (Y.pX m) := by
    filter_upwards [Y.sgn' u] with m h hm
    have hS : 0 < Y.vS u m := by
      have := s_add' (pA1 _ (inA m hm)).2.1 (pB1 _ (inB m hm)).1
      rw [show Y.vA u (Y.pA m) - al + (Y.vB u (Y.pB m) - be) = Y.vS u m - (al + be) by unfold vS; ring, hab] at this
      exact ap.pos (y := 1) this one_pos
    exact (lt_or_gt_of_ne (H'.ux m hm)).resolve_left fun h' => absurd (h.2 h') (not_lt.mpr hS.le)
  set v := fo u w p (t k) with hv
  have val : ∀ j ∈ J, j ≠ k → ∀ m ∈ N j, Y.rt v u (Y.pX m) = ((t j).1 - (t k).1) + ((Y.rt p u (Y.pX m) - (t j).1 - (t j).2.1 * Y.rt w u (Y.pX m)) + ((t j).2.1 - (t k).2.1) * Y.rt w u (Y.pX m)) ∧
      s ((t j).1 - (t k).1) < s ((Y.rt p u (Y.pX m) - (t j).1 - (t j).2.1 * Y.rt w u (Y.pX m)) + ((t j).2.1 - (t k).2.1) * Y.rt w u (Y.pX m)) := fun j hj hjk m hm => by
    obtain ⟨-, o1, o2⟩ := ord j hj k hk hjk
    refine ⟨?_, s_add' (o1.trans_lt hm.2) (o2.trans_le (s_mul_fin (H'.yx m hm.1)))⟩
    rw [hv]; unfold fo; rw [rt_lin p u w _ _ (H'.ux m hm.1)]; ring
  have xv : ∀ m ∈ G', Y.vX v (Y.pX m) = Y.rt v u (Y.pX m) * Y.vX u (Y.pX m) := fun m hm => by unfold rt; rw [div_mul_cancel₀ _ (H'.ux m hm)]
  have sL : ∀ᵐ m ∂Y.mM, m ∈ SL → Y.vS v m < 0 := by
    filter_upwards [Y.sgn' v, pu] with m h1 h2 hm
    obtain ⟨j, hj, hmj⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hjk : j ≠ k := fun e => by rw [e] at hj2; exact lt_irrefl _ hj2
    obtain ⟨e, h3⟩ := val j hj1 hjk m hmj
    refine h1.2 ?_
    rw [xv m hmj.1, e]; exact mul_neg_of_neg_of_pos (add_neg' h3 (sub_neg.mpr hj2)) (h2 hmj.1)
  have sR : ∀ᵐ m ∂Y.mM, m ∈ SR → 0 < Y.vS v m := by
    filter_upwards [Y.sgn' v, pu] with m h1 h2 hm
    obtain ⟨j, hj, hmj⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hjk : j ≠ k := fun e => by rw [e] at hj2; exact lt_irrefl _ hj2
    obtain ⟨e, h3⟩ := val j hj1 hjk m hmj
    refine h1.1 ?_
    rw [xv m hmj.1, e]; exact mul_pos (add_pos' h3 (sub_pos.mpr hj2)) (h2 hmj.1)
  -- the measures of the differences
  obtain ⟨l1, l1u, l1d⟩ := meas_a (Y := Y) mSL mSR
  obtain ⟨l2, l2u, l2d⟩ : ∃ l : Measure (Pt Y.B), l Set.univ = ENNReal.ofReal (∫ a, |Y.dB SL a - Y.dB SR a| ∂Y.mB) ∧
    ∀ B2, MeasurableSet B2 → |Y.mM.real (SL ∩ Y.pB ⁻¹' B2) - Y.mM.real (SR ∩ Y.pB ⁻¹' B2)| ≤ (l B2).toReal := meas_a (Y := Y.swap) mSL mSR
  set Rm := N i \ (SL ∪ SR) with hRm
  have mRm : MeasurableSet Rm := (hL.meas i).diff (mSL.union mSR)
  haveI f1 : IsFiniteMeasure l1 := ⟨by rw [l1u]; exact ENNReal.ofReal_lt_top⟩
  haveI f2 : IsFiniteMeasure l2 := ⟨by rw [l2u]; exact ENNReal.ofReal_lt_top⟩
  have cov : ∀ S : Set (Pt Y.M), Y.mM.real (N i ∩ S) ≤ Y.mM.real (SL ∩ S) + Y.mM.real (SR ∩ S) + Y.mM.real (Rm ∩ S) := fun S => by
    refine (measureReal_mono fun m hm => ?_).trans ((measureReal_union_le (SL ∩ S ∪ SR ∩ S) (Rm ∩ S)).trans (add_le_add_left (measureReal_union_le _ _) _))
    by_cases h1 : m ∈ SL
    · exact Or.inl (Or.inl ⟨h1, hm.2⟩)
    by_cases h2 : m ∈ SR
    · exact Or.inl (Or.inr ⟨h2, hm.2⟩)
    · exact Or.inr ⟨⟨hm.1, fun h => h.elim h1 h2⟩, hm.2⟩
  have tot : ∀ x : ℝ, x ≤ 2 / 1000 * Y.mM.real (N i) → ENNReal.ofReal x + Y.mM Rm ≤ ENNReal.ofReal (4 / 1000 * Y.mM.real (N i)) := fun x hx => by
    have h1 : Y.mM Rm ≤ ENNReal.ofReal (2 / 1000 * Y.mM.real (N i)) := by rw [← ofReal_measureReal (μ := Y.mM) (s := Rm)]; exact ENNReal.ofReal_le_ofReal rest2
    refine (add_le_add (ENNReal.ofReal_le_ofReal hx) h1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine fin15 (Y := Y) (G := G') (T := N i) (L := SL) (R := SR) (A' := A' i) (B' := B' i) (la := l1 + (Y.mM.restrict Rm).map Y.pA) (lb := l2 + (Y.mM.restrict Rm).map Y.pB) (v := v)
    d0 dens' Set.inter_subset_left ν0 LT RT (b1 i) (b2 i) (b3 i) (inbox i) ?_ ?_ ?_ sL sR (fun A2 mA2 => ?_) fun B2 mB2 => ?_
  · rw [← eQ, ← ofReal_measureReal (μ := Y.mB.prod Y.mA), ← ENNReal.ofReal_mul d0.le]; exact ENNReal.ofReal_le_ofReal hi
  · rw [Measure.add_apply, Measure.map_apply Y.mpA MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, l1u]; exact tot _ (by linarith)
  · rw [Measure.add_apply, Measure.map_apply Y.mpB MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, l2u]; exact tot _ (by linarith)
  · rw [Measure.add_apply, Measure.map_apply Y.mpA mA2, Measure.restrict_apply (Y.mpA mA2), ENNReal.toReal_add (by finiteness) (by finiteness), Set.inter_comm _ Rm]
    have h1 := cov (Y.pA ⁻¹' A2); have h2 := (abs_le.mp (l1d A2 mA2)).2
    change _ ≤ _ + (_ + Y.mM.real (Rm ∩ Y.pA ⁻¹' A2)); linarith
  · rw [Measure.add_apply, Measure.map_apply Y.mpB mB2, Measure.restrict_apply (Y.mpB mB2), ENNReal.toReal_add (by finiteness) (by finiteness), Set.inter_comm _ Rm]
    have h1 := cov (Y.pB ⁻¹' B2); have h2 := (abs_le.mp (l2d B2 mB2)).1
    change _ ≤ _ + (_ + Y.mM.real (Rm ∩ Y.pB ⁻¹' B2)); linarith

lemma mclA (w : Fin 4 → K) : MeasurableSet {a : Pt Y.A | Y.mA {a' | s (1 : K) < s (Y.vA w a' - Y.vA w a)} = 0} := by
  let E : Set (Pt fun n => Y.A n × Y.A n) := {q | s (1 : K) < s (Y.vA w (mp (fun _ p => p.2) q) - Y.vA w (mp (fun _ p => p.1) q))}
  have mE : MeasurableSet E := meas_slt (Int.const _) (((Y.iA w).comp _).sub ((Y.iA w).comp _))
  exact (meas_sec (uni Y.Z Y.cA) (uni Y.Z Y.cA) mE) (measurableSet_singleton 0)

/-- **there is no set of members with (P)** -/
theorem PD.false (hLP : Y.LP) (hLP' : Y.swap.LP) (H0 : Y.PD u w p G) : False := by
  obtain ⟨u, w, G, al, be, H, hab, hu⟩ := H0.one hLP
  set Ac : Set (Pt Y.A) := {a | Y.mA {a' | s (1 : K) < s (Y.vA w a' - Y.vA w a)} = 0} with hAc
  set Bc : Set (Pt Y.B) := {a | Y.mB {a' | s (1 : K) < s (Y.vB w a' - Y.vB w a)} = 0} with hBc
  have mAc : MeasurableSet Ac := mclA w
  have mBc : MeasurableSet Bc := mclA (Y := Y.swap) w
  have nA : ∀ ρ : K, Y.mA (Ac ∩ {a | s (1 : K) < s (Y.vA w a - ρ)}) = 0 := fun ρ => by
    by_contra hc
    obtain ⟨a0, h1, h2⟩ := nonempty_of_measure_ne_zero hc
    refine hc (nulls h1 fun a ha => ?_)
    have h3 : s (1 : K) < s (Y.vA w a - ρ) := ha.2
    have h4 : s (1 : K) < s (Y.vA w a0 - ρ) := h2
    have := s_sub' h3 h4; rwa [sub_sub_sub_cancel_right] at this
  have nB : ∀ ρ : K, Y.mB (Bc ∩ {a | s (1 : K) < s (Y.vB w a - ρ)}) = 0 := fun ρ => by
    by_contra hc
    obtain ⟨a0, h1, h2⟩ := nonempty_of_measure_ne_zero hc
    refine hc (nulls h1 fun a ha => ?_)
    have h3 : s (1 : K) < s (Y.vB w a - ρ) := ha.2
    have h4 : s (1 : K) < s (Y.vB w a0 - ρ) := h2
    have := s_sub' h3 h4; rwa [sub_sub_sub_cancel_right] at this
  by_cases hA : Y.mM (G ∩ Y.pA ⁻¹' Ac) = 0
  swap
  · exact (H.mono Set.inter_subset_left (H.mG.inter (Y.mpA mAc)) hA).last hLP hab (fun m hm => hu m hm.1) mAc (fun m hm => hm.2) nA
  by_cases hB : Y.mM (G ∩ Y.pB ⁻¹' Bc) = 0
  swap
  · exact (H.mono Set.inter_subset_left (H.mG.inter (Y.mpB mBc)) hB).swap.last hLP' (by rw [add_comm]; exact hab) (fun m hm => (hu m hm.1).symm) mBc (fun m hm => hm.2) nB
  obtain ⟨q, hq⟩ := Y.quA (Y.iA w); obtain ⟨q', hq'⟩ := Y.quB (Y.iB w)
  let G1 := G \ ((G ∩ Y.pA ⁻¹' Ac) ∪ (G ∩ Y.pB ⁻¹' Bc))
  have mG1 : MeasurableSet G1 := H.mG.diff ((H.mG.inter (Y.mpA mAc)).union (H.mG.inter (Y.mpB mBc)))
  have G10 : Y.mM G1 ≠ 0 := by simp only [G1]; rw [measure_sdiff_null (measure_union_null hA hB)]; exact H.G0
  obtain ⟨⟨l, l'⟩, h1⟩ := exists_nonnull G10 (fun i : ℕ × ℕ => {m | s (1 : K) < s (Y.vS w m - (q i.1 + q' i.2))}) fun m hm => by
    have a1 : Y.pA m ∉ Ac := fun h => hm.2 (Or.inl ⟨hm.1, h⟩)
    have a2 : Y.pB m ∉ Bc := fun h => hm.2 (Or.inr ⟨hm.1, h⟩)
    obtain ⟨l, hl⟩ := hq.ball _ _ a1; obtain ⟨l', hl'⟩ := hq'.ball _ _ a2
    refine Set.mem_iUnion.mpr ⟨(l, l'), ?_⟩
    have := s_add' hl hl'
    rw [show q l - Y.vA w (Y.pA m) + (q' l' - Y.vB w (Y.pB m)) = (q l + q' l') - Y.vS w m by unfold vS; ring, s_swap] at this
    exact this
  set c := q l + q' l'
  have mE : MeasurableSet (G1 ∩ {m | s (1 : K) < s (Y.vS w m - c)}) := mG1.inter (meas_slt (Int.const _) ((Y.iS w).sub (Int.const _)))
  obtain ⟨m0, hm0, hm0'⟩ := nonempty_of_measure_ne_zero h1
  have fc : s (1 : K) ≤ s c := by
    obtain ⟨β, hβ⟩ := H.fw
    have h2 : s (1 : K) ≤ s (Y.vS w m0) := by
      have := s_add (hβ m0 hm0.1).1 (hβ m0 hm0.1).2
      rwa [show Y.vA w (Y.pA m0) - β + (Y.vB w (Y.pB m0) + β) = Y.vS w m0 by unfold vS; ring] at this
    have := s_sub h2 (le_of_lt hm0'); rwa [sub_sub_cancel] at this
  obtain ⟨E', hE', -, E'0, h2⟩ := trim (P := fun m => s (1 : K) < s (Y.rt w u (Y.pX m) - c)) mE h1 (by
    filter_upwards [Y.near (w - c • u) u (τ := fun _ => 1) (Int.const _)] with m h hm
    have hG : m ∈ G := hm.1.1
    have hU := s_add' (hu m hG).1 (hu m hG).2
    rw [show Y.vA u (Y.pA m) - al + (Y.vB u (Y.pB m) - be) = Y.vS u m - (al + be) by unfold vS; ring, hab] at hU
    have h3 : s (1 : K) < s (Y.vS (w - c • u) m) := by
      rw [vS_sub, show Y.vS w m - c * Y.vS u m = (Y.vS w m - c) - (Y.vS u m - 1) * c by ring]
      exact s_sub' hm.2 (hU.trans_le (s_mul_fin fc))
    rw [← s_div_one (x := Y.vS (w - c • u) m) (H.uS m hG)] at h3
    have := (h (H.ux m hG)).2.small h3
    rwa [vX_ratio _ _ _ _ (H.ux m hG)] at this)
  exact E'0 (nulls (H.clump c) fun m hm => ⟨(hE' hm).1.1, h2 m hm⟩)
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.PD.false
