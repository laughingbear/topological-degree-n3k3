import Bend.Beta1

/-!
# P1080, section 6, steps 2 and 3: a rectangle on which `w(s)` has one size and one sign, and one of nearly largest density
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys
variable {Y : Sys}

lemma fin_iff {x : K} : s (1 : K) ≤ s x ↔ ∃ n : ℕ, |x| ≤ n := by
  rw [← not_lt, s_lt]; push Not; simp only [abs_one, mul_one]
lemma big_iff {x : K} : s x ≤ s (1 : K) ↔ ∃ n : ℕ, 1 ≤ (n : K) * |x| := by
  rw [← not_lt, s_lt]; push Not; simp only [abs_one]

/-- a multiple of `δ` just below a finite number -/
lemma exists_step {α δ : K} (hδ : 0 < δ) {n : ℕ} (h : |α| ≤ n * δ) : ∃ z : ℤ, (z : K) * δ < α ∧ α ≤ ((z : K) + 1) * δ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  obtain ⟨z, hz, hz'⟩ := Int.exists_greatest_of_bdd (P := fun z : ℤ => (z : K) * δ < α) ⟨n, fun z hz => by
    have : (z : K) * δ < n * δ := hz.trans_le h2
    have := lt_of_mul_lt_mul_right this hδ.le
    exact_mod_cast this.le⟩ ⟨-(n : ℤ) - 1, by push_cast; linarith⟩
  refine ⟨z, hz, ?_⟩
  by_contra hc
  have := hz' (z + 1) (by push_cast; exact not_le.mp hc)
  omega

lemma vX_smul (k : K) (v : Fin 4 → K) (i) : Y.vX (k • v) i = k * Y.vX v i := by simp only [vX, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma vA_smul (k : K) (v : Fin 4 → K) (i) : Y.vA (k • v) i = k * Y.vA v i := by simp only [vA, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma vB_smul (k : K) (v : Fin 4 → K) (i) : Y.vB (k • v) i = k * Y.vB v i := by simp only [vB, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma vS_smul (k : K) (v : Fin 4 → K) (i) : Y.vS (k • v) i = k * Y.vS v i := by simp only [vS, vA_smul, vB_smul]; ring

/-- **step 2**: a rectangle on which all sums have one size and one sign -/
theorem beta_rect {u w : Fin 4 → K} {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h0 : Y.mM E ≠ 0) (nzw : ∀ m ∈ E, Y.vX w (Y.pX m) ≠ 0) (hβ : ∀ m ∈ E, Y.Beta (Y.rt u w) (Y.pX m)) :
    ∃ (u' w' : Fin 4 → K) (E' : Set (Pt Y.M)) (A0 : Set (Pt Y.A)) (B0 : Set (Pt Y.B)), MeasurableSet E' ∧ Y.mM E' ≠ 0 ∧ MeasurableSet A0 ∧ MeasurableSet B0 ∧
      (∀ m ∈ E', Y.pA m ∈ A0 ∧ Y.pB m ∈ B0 ∧ 0 < Y.vX w' (Y.pX m) ∧ Y.Beta (Y.rt u' w') (Y.pX m)) ∧
      ∀ a ∈ A0, ∀ b ∈ B0, s (Y.vA w' a + Y.vB w' b) = s (1 : K) := by
  classical
  obtain ⟨ω, hω⟩ := beta_size hE h0 nzw hβ
  have mE1 : MeasurableSet {m | m ∈ E ∧ s (Y.vS w m) = s ω} := hE.inter (meas_seq (Y.iS w) (Int.const _))
  obtain ⟨E1, E1E, m1, E10, hE1⟩ := trim (P := fun m => (Y.vS w m ≠ 0) ∧ (0 < Y.vX w (Y.pX m) → 0 < Y.vS w m) ∧ (Y.vX w (Y.pX m) < 0 → Y.vS w m < 0)) mE1 hω (by
    filter_upwards [Y.near u w (τ := fun _ => 0) (Int.const _), Y.sgn' w] with m hm h2 h1 using ⟨(hm (nzw m h1.1)).1, h2⟩)
  have ω0 : ω ≠ 0 := by
    obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero E10
    exact fun e => (hE1 m hm).1 (s_top.mp (by rw [(E1E hm).2, e]; exact s_top.mpr rfl))
  -- the sign
  obtain ⟨k, k0, hk, E2, E2E, m2, E20, hE2⟩ : ∃ k : K, k ≠ 0 ∧ s k = s ω⁻¹ ∧ ∃ E2 ⊆ E1, MeasurableSet E2 ∧ Y.mM E2 ≠ 0 ∧ ∀ m ∈ E2, 0 < k * Y.vS w m := by
    have cov : E1 ⊆ ⋃ b : Bool, {m | 0 < (if b then ω⁻¹ else -ω⁻¹) * Y.vS w m} := fun m hm => by
      have : ω⁻¹ * Y.vS w m ≠ 0 := mul_ne_zero (inv_ne_zero ω0) (hE1 m hm).1
      rcases lt_or_gt_of_ne this with h | h
      · exact Set.mem_iUnion.mpr ⟨false, by simpa using h⟩
      · exact Set.mem_iUnion.mpr ⟨true, by simpa using h⟩
    obtain ⟨b, hb⟩ := exists_nonnull E10 _ cov
    refine ⟨if b then ω⁻¹ else -ω⁻¹, by cases b <;> simp [ω0], by cases b <;> simp [s_neg], _, Set.inter_subset_left, m1.inter (meas_lt (Int.const _) ((Int.const _).mul (Y.iS w))), hb, fun m hm => hm.2⟩
  let W := k • w
  have sW : ∀ m ∈ E2, 0 < Y.vS W m ∧ s (Y.vS W m) = s (1 : K) := fun m hm => by
    simp only [W, vS_smul]
    refine ⟨hE2 m hm, ?_⟩
    rw [s_mul, hk, (E1E (E2E hm)).2, ← s_mul, inv_mul_cancel₀ ω0]
  obtain ⟨e, he⟩ := Y.quA (Y.iA W)
  have h3 : ∀ᵐ m ∂Y.mM, m ∈ E2 → Y.mA {a | s (1 : K) ≤ s (Y.vA W a + Y.vB W (Y.pB m))} ≠ 0 :=
    Y.cls_ba m2 (fun b => {a | s (1 : K) ≤ s (Y.vA W a + Y.vB W b)}) fun m hm b hb => by
      have eb : Y.vB W (Y.pB m) = Y.vB W b := eqv.ev hb (Y.iB W)
      show s (1 : K) ≤ s (Y.vA W (Y.pA m) + Y.vB W b)
      rw [← eb]; exact (sW m hm).2.ge
  obtain ⟨E3, E3E, m3, E30, hE3⟩ := trim m2 E20 h3
  let A0 : ℕ × ℕ × ℕ × ℤ → Set (Pt Y.A) := fun i => {a | (i.2.2.2 : K) * (1 / (3 * ((i.2.2.1 : K) + 1))) < Y.vA W a - e i.1} ∩ {a | Y.vA W a - e i.1 ≤ i.2.1}
  let B0 : ℕ × ℕ × ℕ × ℤ → Set (Pt Y.B) := fun i => {b | (1 - (i.2.2.2 : K)) * (1 / (3 * ((i.2.2.1 : K) + 1))) < Y.vB W b + e i.1} ∩ {b | Y.vB W b + e i.1 ≤ i.2.1}
  have mA0 : ∀ i, MeasurableSet (A0 i) := fun i => (meas_lt (Int.const _) ((Y.iA W).sub (Int.const _))).inter (meas_le ((Y.iA W).sub (Int.const _)) (Int.const _))
  have mB0 : ∀ i, MeasurableSet (B0 i) := fun i => (meas_lt (Int.const _) ((Y.iB W).add (Int.const _))).inter (meas_le ((Y.iB W).add (Int.const _)) (Int.const _))
  obtain ⟨i, hi⟩ := exists_nonnull E30 (fun i => Y.pA ⁻¹' A0 i ∩ Y.pB ⁻¹' B0 i) fun m hm => by
    obtain ⟨l, hl⟩ := he.cball (-Y.vB W (Y.pB m)) (s (1 : K)) (by simp only [sub_neg_eq_add]; exact hE3 m hm)
    rw [sub_neg_eq_add] at hl
    obtain ⟨p1, p2⟩ := sW m (E3E hm)
    have eq : Y.vA W (Y.pA m) - e l = Y.vS W m - (e l + Y.vB W (Y.pB m)) := by unfold vS; ring
    have hl' : s (1 : K) ≤ s (Y.vA W (Y.pA m) - e l) := by rw [eq]; exact s_sub p2.ge hl
    obtain ⟨n1, hn1⟩ := fin_iff.mp hl; obtain ⟨n2, hn2⟩ := fin_iff.mp hl'
    obtain ⟨d, hd⟩ := big_iff.mp p2.le
    rw [abs_of_pos p1] at hd
    have d1 : (0 : K) < (d : K) + 1 := by positivity
    set δ : K := 1 / (3 * ((d : K) + 1)) with hδ
    have δ0 : 0 < δ := by positivity
    have δ1 : 3 * ((d : K) + 1) * δ = 1 := by rw [hδ]; field_simp
    have hS : 3 * δ ≤ Y.vS W m := by
      have : 3 * δ * ((d : K) + 1) ≤ Y.vS W m * ((d : K) + 1) := by nlinarith
      exact le_of_mul_le_mul_right this d1
    obtain ⟨z, hz1, hz2⟩ := exists_step (α := Y.vA W (Y.pA m) - e l) δ0 (n := n2 * (3 * (d + 1))) (by
      push_cast; rw [mul_assoc, δ1, mul_one]; exact hn2)
    refine Set.mem_iUnion.mpr ⟨(l, max n1 n2, d, z), ⟨hz1, ?_⟩, ?_, ?_⟩
    · show _ ≤ ((max n1 n2 : ℕ) : K)
      exact (le_abs_self _).trans (hn2.trans (by exact_mod_cast le_max_right _ _))
    · show (1 - (z : K)) * δ < Y.vB W (Y.pB m) + e l
      have : Y.vB W (Y.pB m) + e l = Y.vS W m - (Y.vA W (Y.pA m) - e l) := by unfold vS; ring
      rw [this]; linarith
    · show _ ≤ ((max n1 n2 : ℕ) : K)
      rw [add_comm]; exact (le_abs_self _).trans (hn1.trans (by exact_mod_cast le_max_left _ _))
  have er : Y.rt (k • u) W = Y.rt u w := by funext x; simp only [rt, W, vX_smul]; exact mul_div_mul_left _ _ k0
  refine ⟨k • u, W, E3 ∩ (Y.pA ⁻¹' A0 i ∩ Y.pB ⁻¹' B0 i), A0 i, B0 i, m3.inter ((Y.mpA (mA0 i)).inter (Y.mpB (mB0 i))), hi, mA0 i, mB0 i, fun m hm => ⟨hm.2.1, hm.2.2, ?_, ?_⟩, fun a ha b hb => ?_⟩
  · have hm1 := E2E (E3E hm.1)
    have x0 := nzw m (E1E hm1).1
    have h5 := hE2 m (E3E hm.1)
    simp only [W, vX_smul]
    rcases lt_or_gt_of_ne x0 with h | h <;> rcases lt_or_gt_of_ne k0 with h' | h'
    · exact mul_pos_of_neg_of_neg h' h
    · have := (hE1 m hm1).2.2 h; nlinarith
    · have := (hE1 m hm1).2.1 h; nlinarith
    · exact mul_pos h' h
  · rw [er]; exact hβ m (E1E (E2E (E3E hm.1))).1
  · obtain ⟨l, n, d, z⟩ := i
    have a1 : (z : K) * (1 / (3 * ((d : K) + 1))) < Y.vA W a - e l := ha.1
    have a2 : Y.vA W a - e l ≤ n := ha.2
    have b1 : (1 - (z : K)) * (1 / (3 * ((d : K) + 1))) < Y.vB W b + e l := hb.1
    have b2 : Y.vB W b + e l ≤ n := hb.2
    have d1 : (0 : K) < 1 / (3 * ((d : K) + 1)) := by positivity
    have p : 1 / (3 * ((d : K) + 1)) < Y.vA W a + Y.vB W b := by linarith
    refine le_antisymm (big_iff.mpr ⟨3 * (d + 1), ?_⟩) (fin_iff.mpr ⟨2 * n, ?_⟩)
    · rw [abs_of_pos (d1.trans p)]
      have d2 : (0 : K) < 3 * ((d : K) + 1) := by positivity
      rw [div_lt_iff₀ d2] at p; push_cast; linarith
    · rw [abs_of_pos (d1.trans p)]; push_cast; linarith

/-- a rectangle holds at most as many members as pairs -/
lemma rect_le {A' : Set (Pt Y.A)} {B' : Set (Pt Y.B)} (hA : MeasurableSet A') (hB : MeasurableSet B') : Y.mM (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B') ≤ Y.mA A' * Y.mB B' := by
  have h := ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).fub ((Y.mpA hA).inter (Y.mpB hB))).2
  change ∫⁻ a, Y.ka a (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B') ∂Y.mA = Y.mM _ at h
  rw [← h]
  calc _ ≤ ∫⁻ a, A'.indicator (fun _ => Y.mB B') a ∂Y.mA := lintegral_mono fun a => by
        by_cases ha : a ∈ A'
        · rw [Set.indicator_of_mem ha]
          exact (measure_mono Set.inter_subset_right).trans (fib_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM a B')
        · rw [Set.indicator_of_notMem ha]
          exact (null_ae (E := Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B') (fib_supp Y.Z Y.cA Y.cB Y.ab Y.cM a) fun m hm h => ha ((meas_inv hA (a := Y.pA m) (a' := a) h).mp hm.1)).le
    _ = _ := by rw [lintegral_indicator_const hA, mul_comm]

/-- **step 3**: a rectangle of nearly largest density -/
theorem dense_rect {G : Set (Pt Y.M)} (h0 : Y.mM G ≠ 0) {A0 : Set (Pt Y.A)} {B0 : Set (Pt Y.B)} (mA0 : MeasurableSet A0) (mB0 : MeasurableSet B0)
    (hG : ∀ m ∈ G, Y.pA m ∈ A0 ∧ Y.pB m ∈ B0) {η : ℝ} (η0 : 0 < η) :
    ∃ A1 ⊆ A0, ∃ B1 ⊆ B0, ∃ d : ℝ, 0 < d ∧ MeasurableSet A1 ∧ MeasurableSet B1 ∧ 0 < Y.mM.real (G ∩ (Y.pA ⁻¹' A1 ∩ Y.pB ⁻¹' B1)) ∧
      (∀ A' ⊆ A1, ∀ B' ⊆ B1, MeasurableSet A' → MeasurableSet B' → Y.mM.real (G ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B')) ≤ d * (Y.mA.real A' * Y.mB.real B')) ∧
      d * (Y.mA.real A1 * Y.mB.real B1) ≤ (1 + η) * Y.mM.real (G ∩ (Y.pA ⁻¹' A1 ∩ Y.pB ⁻¹' B1)) := by
  let f : Set (Pt Y.A) → Set (Pt Y.B) → ℝ := fun A' B' => Y.mM.real (G ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B'))
  have fle : ∀ A' B', MeasurableSet A' → MeasurableSet B' → f A' B' ≤ Y.mA.real A' * Y.mB.real B' := fun A' B' h1 h2 => by
    simp only [f, Measure.real]
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) ((measure_mono Set.inter_subset_right).trans (rect_le h1 h2))
  let D : Set ℝ := {x | ∃ A' ⊆ A0, ∃ B' ⊆ B0, MeasurableSet A' ∧ MeasurableSet B' ∧ x = f A' B' / (Y.mA.real A' * Y.mB.real B')}
  have bd : BddAbove D := ⟨1, by
    rintro _ ⟨A', _, B', _, h1, h2, rfl⟩
    exact div_le_one_of_le₀ (fle A' B' h1 h2) (by positivity)⟩
  have f0 : 0 < f A0 B0 := by
    have : G ∩ (Y.pA ⁻¹' A0 ∩ Y.pB ⁻¹' B0) = G := Set.inter_eq_left.mpr hG
    simp only [f, this]; exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have in0 : f A0 B0 / (Y.mA.real A0 * Y.mB.real B0) ∈ D := ⟨A0, le_rfl, B0, le_rfl, mA0, mB0, rfl⟩
  have d0 : 0 < sSup D := (div_pos f0 (f0.trans_le (fle _ _ mA0 mB0))).trans_le (le_csSup bd in0)
  obtain ⟨_, ⟨A1, hA1, B1, hB1, m1, m2, rfl⟩, h3⟩ := exists_lt_of_lt_csSup ⟨_, in0⟩ (div_lt_self d0 (by linarith : 1 < 1 + η))
  have p : 0 < f A1 B1 / (Y.mA.real A1 * Y.mB.real B1) := (div_pos d0 (by linarith)).trans h3
  have p1 : 0 < f A1 B1 := by
    by_contra h
    have : f A1 B1 = 0 := le_antisymm (not_lt.mp h) measureReal_nonneg
    rw [this, zero_div] at p; exact absurd p (lt_irrefl _)
  have p2 := p1.trans_le (fle _ _ m1 m2)
  refine ⟨A1, hA1, B1, hB1, sSup D, d0, m1, m2, p1, fun A' h1 B' h2 h4 h5 => ?_, ?_⟩
  · rcases (by positivity : 0 ≤ Y.mA.real A' * Y.mB.real B').eq_or_lt with h | h
    · rw [← h, mul_zero]; exact (fle A' B' h4 h5).trans_eq h.symm
    · exact (div_le_iff₀ h).mp (le_csSup bd ⟨A', h1.trans hA1, B', h2.trans hB1, h4, h5, rfl⟩)
  · rw [div_lt_div_iff₀ (by linarith) p2] at h3
    linarith
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.beta_rect
#print axioms Shapes.Loeb.Sys.dense_rect
