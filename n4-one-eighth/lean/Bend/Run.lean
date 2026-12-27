import Bend.Beta4

/-!
# P1081, section 5: a set of the family in which the next sets are seen in nearly the same shares from almost all `a` and `b`
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys
variable {Y : Sys}

/-- deviation of the part `S` from its share in `T` -/
noncomputable def dev (Y : Sys) (S T : Set (Pt Y.M)) : ℝ := (∫ a, (Y.dA S a - Y.mM.real S / Y.mM.real T * Y.dA T a) ^ 2 ∂Y.mA) / Y.mM.real S
lemma dev_nn (S T) : 0 ≤ Y.dev S T := div_nonneg (integral_nonneg fun _ => sq_nonneg _) measureReal_nonneg

lemma dev_ig {S T : Set (Pt Y.M)} (hS : MeasurableSet S) (hT : MeasurableSet T) (l : ℝ) : Integrable (fun a => (Y.dA S a - l * Y.dA T a) ^ 2) Y.mA :=
  bdd_int (((dA_meas hS).sub ((dA_meas hT).const_mul l)).pow_const 2) (C := (1 + |l|) ^ 2) fun a => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    rw [abs_mul, abs_of_nonneg (dA_nn (Y := Y) S a), abs_of_nonneg (dA_nn (Y := Y) T a)]
    exact add_le_add (dA_le _ _) (mul_le_of_le_one_right (abs_nonneg _) (dA_le _ _))

/-- the deviations are paid by the gain -/
lemma star_a {J : Finset ℕ} {S : ℕ → Set (Pt Y.M)} {T : Set (Pt Y.M)} (mS : ∀ j, MeasurableSet (S j)) (mT : MeasurableSet T) (dis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (pos : ∀ j ∈ J, 0 < Y.mM.real (S j)) (sub : ∀ j ∈ J, S j ⊆ T) (ν0 : 0 < Y.mM.real T) :
    ∑ j ∈ J, Y.dev (S j) T ≤ ∑ j ∈ J, (∫ a, Y.dA (S j) a ^ 2 ∂Y.mA) / Y.mM.real (S j) - (∫ a, Y.dA T a ^ 2 ∂Y.mA) / Y.mM.real T + 2 / Y.mM.real T * Y.mM.real (T \ ⋃ j ∈ J, S j) := by
  set ν := Y.mM.real T with hν
  have mU : MeasurableSet (⋃ j ∈ J, S j) := Finset.measurableSet_biUnion _ fun j _ => mS j
  have sU : (⋃ j ∈ J, S j) ⊆ T := Set.iUnion₂_subset sub
  have mE := mT.diff mU
  have νU : ∑ j ∈ J, Y.mM.real (S j) ≤ ν := by
    rw [← measureReal_biUnion_finset (fun a ha b hb hab => dis a ha b hb hab) fun j _ => mS j]; exact measureReal_mono sU
  have i1 : Integrable (fun a => ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j)) Y.mA := integrable_finsetSum _ fun j _ => (dA_ig2 (mS j)).div_const _
  have i2 : Integrable (fun a => Y.dA T a ^ 2 / ν) Y.mA := (dA_ig2 mT).div_const _
  have i3 : Integrable (fun a => 2 / ν * Y.dA (T \ ⋃ j ∈ J, S j) a) Y.mA := (dA_ig mE).const_mul _
  have i4 : Integrable (fun a => ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j) - Y.dA T a ^ 2 / ν) Y.mA := i1.sub i2
  have i5 : ∀ j ∈ J, Integrable (fun a => (Y.dA (S j) a - Y.mM.real (S j) / ν * Y.dA T a) ^ 2 / Y.mM.real (S j)) Y.mA := fun j _ => (dev_ig (mS j) mT _).div_const _
  have e1 : ∑ j ∈ J, Y.dev (S j) T = ∫ a, ∑ j ∈ J, (Y.dA (S j) a - Y.mM.real (S j) / ν * Y.dA T a) ^ 2 / Y.mM.real (S j) ∂Y.mA := by
    rw [integral_finsetSum _ i5]; exact sum_congr rfl fun j _ => (integral_div _ _).symm
  have e2 : ∑ j ∈ J, (∫ a, Y.dA (S j) a ^ 2 ∂Y.mA) / Y.mM.real (S j) = ∫ a, ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j) ∂Y.mA := by
    rw [integral_finsetSum _ fun j _ => (dA_ig2 (mS j)).div_const _]; exact sum_congr rfl fun j _ => (integral_div _ _).symm
  rw [e1, e2, ← dA_int mE, ← integral_const_mul, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3]
  refine integral_mono (integrable_finsetSum _ i5) (i4.add i3) fun a => ?_
  show ∑ j ∈ J, (Y.dA (S j) a - Y.mM.real (S j) / ν * Y.dA T a) ^ 2 / Y.mM.real (S j) ≤ ∑ j ∈ J, Y.dA (S j) a ^ 2 / Y.mM.real (S j) - Y.dA T a ^ 2 / ν + 2 / ν * Y.dA (T \ ⋃ j ∈ J, S j) a
  set t := Y.dA T a
  set e := Y.dA (T \ ⋃ j ∈ J, S j) a
  have e3 : t = ∑ j ∈ J, Y.dA (S j) a + e := by
    have : Y.dA (⋃ j ∈ J, S j) a = ∑ j ∈ J, Y.dA (S j) a := measureReal_biUnion_finset (fun a ha b hb hab => dis a ha b hb hab) fun j _ => mS j
    rw [← this, ← dA_union mE Set.disjoint_sdiff_right, Set.union_sdiff_cancel sU]
  have e4 : ∀ j ∈ J, (Y.dA (S j) a - Y.mM.real (S j) / ν * t) ^ 2 / Y.mM.real (S j) = Y.dA (S j) a ^ 2 / Y.mM.real (S j) - 2 * t / ν * Y.dA (S j) a + t ^ 2 / ν ^ 2 * Y.mM.real (S j) := fun j hj => by
    have := (pos j hj).ne'; have := ν0.ne'; field_simp; ring
  rw [sum_congr rfl e4, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have t0 : 0 ≤ t := dA_nn _ _
  have t1 : t ≤ 1 := dA_le _ _
  have e0 : 0 ≤ e := dA_nn _ _
  have e5 : ∑ j ∈ J, Y.dA (S j) a = t - e := by linarith
  rw [e5]
  have e6 : t ^ 2 / ν ^ 2 * ∑ j ∈ J, Y.mM.real (S j) ≤ t ^ 2 / ν := by
    calc _ ≤ t ^ 2 / ν ^ 2 * ν := mul_le_mul_of_nonneg_left νU (by positivity)
      _ = t ^ 2 / ν := by field_simp
  have e7 : 2 * t / ν * (t - e) = 2 * (t ^ 2 / ν) - 2 / ν * (t * e) := by field_simp
  have e8 : 2 / ν * (t * e) ≤ 2 / ν * e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left e0 t1) (by positivity)
  rw [e7]; linarith

/-- two unions of parts -/
lemma bal_a {J L R : Finset ℕ} {S : ℕ → Set (Pt Y.M)} {T : Set (Pt Y.M)} (mS : ∀ j, MeasurableSet (S j)) (mT : MeasurableSet T) (dis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (pos : ∀ j ∈ J, 0 < Y.mM.real (S j)) (sub : ∀ j ∈ J, S j ⊆ T) (ν0 : 0 < Y.mM.real T) (hL : L ⊆ J) (hR : R ⊆ J) (hLR : Disjoint L R) {θ : ℝ} (θ0 : 0 < θ)
    (hd : ∑ j ∈ J, Y.dev (S j) T ≤ θ ^ 2 * Y.mM.real T) :
    ∫ a, |Y.dA (⋃ j ∈ L, S j) a - Y.dA (⋃ j ∈ R, S j) a| ∂Y.mA ≤ θ * Y.mM.real T + |Y.mM.real (⋃ j ∈ L, S j) - Y.mM.real (⋃ j ∈ R, S j)| := by
  classical
  set ν := Y.mM.real T with hν
  have un : ∀ L ⊆ J, ∀ a, Y.dA (⋃ j ∈ L, S j) a = ∑ j ∈ L, Y.dA (S j) a := fun L hL a => measureReal_biUnion_finset (fun a ha b hb hab => dis a (hL ha) b (hL hb) hab) fun j _ => mS j
  have un' : ∀ L ⊆ J, Y.mM.real (⋃ j ∈ L, S j) = ∑ j ∈ L, Y.mM.real (S j) := fun L hL => measureReal_biUnion_finset (fun a ha b hb hab => dis a (hL ha) b (hL hb) hab) fun j _ => mS j
  have mU : ∀ L : Finset ℕ, MeasurableSet (⋃ j ∈ L, S j) := fun L => Finset.measurableSet_biUnion _ fun j _ => mS j
  set δ := Y.mM.real (⋃ j ∈ L, S j) - Y.mM.real (⋃ j ∈ R, S j) with hδ
  let g : ℕ → Pt Y.A → ℝ := fun j a => Y.dA (S j) a - Y.mM.real (S j) / ν * Y.dA T a
  have i5 : ∀ j ∈ J, Integrable (fun a => g j a ^ 2 / Y.mM.real (S j)) Y.mA := fun j _ => (dev_ig (mS j) mT _).div_const _
  have e1 : ∑ j ∈ J, Y.dev (S j) T = ∫ a, ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) ∂Y.mA := by
    rw [integral_finsetSum _ i5]; exact sum_congr rfl fun j _ => (integral_div _ _).symm
  rw [e1] at hd
  have u1 : Y.mA.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (loeb_le_one _)
  have j1 : Integrable (fun a => (1 / (2 * θ)) * ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j)) Y.mA := (integrable_finsetSum _ i5).const_mul _
  have j2 : Integrable (fun a => (1 / (2 * θ)) * ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) + θ * ν / 2) Y.mA := j1.add (integrable_const _)
  have j3 : Integrable (fun a => |δ| / ν * Y.dA T a) Y.mA := (dA_ig mT).const_mul _
  have h1 : ∫ a, |Y.dA (⋃ j ∈ L, S j) a - Y.dA (⋃ j ∈ R, S j) a| ∂Y.mA ≤ ∫ a, ((1 / (2 * θ)) * ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) + θ * ν / 2 + |δ| / ν * Y.dA T a) ∂Y.mA := by
    refine integral_mono ((dA_ig (mU L)).sub (dA_ig (mU R))).abs (j2.add j3) fun a => ?_
    show |Y.dA (⋃ j ∈ L, S j) a - Y.dA (⋃ j ∈ R, S j) a| ≤ (1 / (2 * θ)) * ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) + θ * ν / 2 + |δ| / ν * Y.dA T a
    let σ : ℕ → ℝ := fun j => if j ∈ L then 1 else -1
    have e2 : Y.dA (⋃ j ∈ L, S j) a - Y.dA (⋃ j ∈ R, S j) a = ∑ j ∈ L ∪ R, σ j * g j a + δ / ν * Y.dA T a := by
      rw [un L hL, un R hR, hδ, un' L hL, un' R hR, sum_union hLR]
      have a1 : ∑ j ∈ L, σ j * g j a = ∑ j ∈ L, Y.dA (S j) a - (∑ j ∈ L, Y.mM.real (S j)) / ν * Y.dA T a := by
        rw [sum_div, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j hj => by simp only [σ, if_pos hj, one_mul, g]
      have a2 : ∑ j ∈ R, σ j * g j a = -(∑ j ∈ R, Y.dA (S j) a - (∑ j ∈ R, Y.mM.real (S j)) / ν * Y.dA T a) := by
        rw [sum_div, sum_mul, ← sum_sub_distrib, ← sum_neg_distrib]; exact sum_congr rfl fun j hj => by simp only [σ, if_neg (Finset.disjoint_right.mp hLR hj), neg_one_mul, g]
      rw [a1, a2]; ring
    have sLR : L ∪ R ⊆ J := union_subset hL hR
    have cs : (∑ j ∈ L ∪ R, σ j * g j a) ^ 2 ≤ ν * ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) := by
      by_cases ne : (L ∪ R).Nonempty
      · have p : 0 < ∑ j ∈ L ∪ R, Y.mM.real (S j) := sum_pos (fun j hj => pos j (sLR hj)) ne
        have b1 := sq_sum_div_le_sum_sq_div (L ∪ R) (fun j => σ j * g j a) (g := fun j => Y.mM.real (S j)) fun j hj => pos j (sLR hj)
        have b2 : ∑ j ∈ L ∪ R, (σ j * g j a) ^ 2 / Y.mM.real (S j) ≤ ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) := by
          have : ∀ j ∈ L ∪ R, (σ j * g j a) ^ 2 / Y.mM.real (S j) = g j a ^ 2 / Y.mM.real (S j) := fun j _ => by
            have : σ j ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
            rw [mul_pow, this, one_mul]
          rw [sum_congr rfl this]
          exact sum_le_sum_of_subset_of_nonneg sLR fun j _ _ => div_nonneg (sq_nonneg _) measureReal_nonneg
        have b3 : ∑ j ∈ L ∪ R, Y.mM.real (S j) ≤ ν := by rw [← un' _ sLR]; exact measureReal_mono (Set.iUnion₂_subset fun j hj => sub j (sLR hj))
        have b4 := (div_le_iff₀ p).mp (b1.trans b2)
        refine b4.trans ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right b3 (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) measureReal_nonneg)
      · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
        have : 0 ≤ ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) := sum_nonneg fun j _ => div_nonneg (sq_nonneg _) measureReal_nonneg
        rw [zero_pow two_ne_zero]; exact mul_nonneg ν0.le this
    set Q := ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j)
    set z := ∑ j ∈ L ∪ R, σ j * g j a
    have key : |z| ≤ 1 / (2 * θ) * Q + θ * ν / 2 := by
      have r0 : 0 < θ * ν := mul_pos θ0 ν0
      have k1 : z ^ 2 / (2 * (θ * ν)) ≤ 1 / (2 * θ) * Q := by
        rw [div_le_iff₀ (by positivity)]; refine cs.trans (le_of_eq ?_); field_simp
      have k2 : |z| ≤ z ^ 2 / (2 * (θ * ν)) + θ * ν / 2 := by
        rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity), ← sq_abs]
        nlinarith [sq_nonneg (|z| - θ * ν)]
      linarith
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add key ?_)
    rw [abs_mul, abs_div, abs_of_pos ν0, abs_of_nonneg (dA_nn (Y := Y) T a)]
  refine h1.trans ?_
  rw [integral_add j2 j3, integral_add j1 (integrable_const _), integral_const_mul, integral_const_mul, dA_int mT, integral_const, smul_eq_mul]
  have k1 : 1 / (2 * θ) * ∫ a, ∑ j ∈ J, g j a ^ 2 / Y.mM.real (S j) ∂Y.mA ≤ θ * ν / 2 := by
    calc _ ≤ 1 / (2 * θ) * (θ ^ 2 * ν) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp
  have k2 : Y.mA.real Set.univ * (θ * ν / 2) ≤ θ * ν / 2 := mul_le_of_le_one_left (by positivity) u1
  have k3 : |δ| / ν * Y.mM.real T = |δ| := div_mul_cancel₀ _ ν0.ne'
  rw [k3]; linarith

/-- the `a` that see nothing of the part `S` see little of `T` -/
lemma blind_a {S T : Set (Pt Y.M)} (mS : MeasurableSet S) (mT : MeasurableSet T) (pos : 0 < Y.mM.real S) (sub : S ⊆ T) (ν0 : 0 < Y.mM.real T) {θ : ℝ} (θ0 : 0 < θ) :
    Y.mM.real S * Y.mM.real (T ∩ Y.pA ⁻¹' {a | Y.ka a S = 0}) ≤ Y.mM.real T / (2 * θ) * Y.dev S T + θ / 2 * Y.mM.real S * Y.mM.real T := by
  set ν := Y.mM.real T with hν
  set σ := Y.mM.real S with hσ
  have mZ : MeasurableSet {a | Y.ka a S = 0} := (Y.mka mS) (measurableSet_singleton 0)
  have u1 : Y.mA.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (loeb_le_one _)
  rw [dA_set mT mZ, ← integral_indicator mZ, ← integral_const_mul]
  have i1 := (dev_ig mS mT (σ / ν)).const_mul (ν / (2 * θ * σ))
  have i2 : Integrable (fun a => ν / (2 * θ * σ) * (Y.dA S a - σ / ν * Y.dA T a) ^ 2 + θ / 2 * σ * ν) Y.mA := i1.add (integrable_const _)
  have h1 : ∫ a, σ * ({a | Y.ka a S = 0}.indicator (Y.dA T) a) ∂Y.mA ≤ ∫ a, (ν / (2 * θ * σ) * (Y.dA S a - σ / ν * Y.dA T a) ^ 2 + θ / 2 * σ * ν) ∂Y.mA := by
    refine integral_mono (((dA_ig mT).indicator mZ).const_mul _) i2 fun a => ?_
    show σ * ({a | Y.ka a S = 0}.indicator (Y.dA T) a) ≤ ν / (2 * θ * σ) * (Y.dA S a - σ / ν * Y.dA T a) ^ 2 + θ / 2 * σ * ν
    by_cases ha : a ∈ {a | Y.ka a S = 0}
    · rw [Set.indicator_of_mem ha]
      have e : Y.dA S a = 0 := by show (Y.ka a S).toReal = 0; rw [(ha : Y.ka a S = 0)]; rfl
      rw [e, zero_sub, neg_sq]
      set t := Y.dA T a
      have : ν / (2 * θ * σ) * (σ / ν * t) ^ 2 + θ / 2 * σ * ν = σ * (t ^ 2 / (2 * (θ * ν)) + θ * ν / 2) := by field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ pos.le
      have r0 : 0 < θ * ν := mul_pos θ0 ν0
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t - θ * ν)]
    · rw [Set.indicator_of_notMem ha, mul_zero]; positivity
  refine h1.trans ?_
  rw [integral_add i1 (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]
  have k2 : Y.mA.real Set.univ * (θ / 2 * σ * ν) ≤ θ / 2 * σ * ν := mul_le_of_le_one_left (by positivity) u1
  have k3 : ν / (2 * θ * σ) * ∫ a, (Y.dA S a - σ / ν * Y.dA T a) ^ 2 ∂Y.mA = ν / (2 * θ) * Y.dev S T := by
    have e : Y.dev S T = (∫ a, (Y.dA S a - σ / ν * Y.dA T a) ^ 2 ∂Y.mA) / σ := rfl
    rw [e]; generalize (∫ a, (Y.dA S a - σ / ν * Y.dA T a) ^ 2 ∂Y.mA) = I; field_simp
  rw [k3]; linarith

/-- **the good set and its typical parts** -/
theorem run {G : Set (Pt Y.M)} (mG : MeasurableSet G) (G0 : Y.mM G ≠ 0) {N : ℕ → Set (Pt Y.M)} (hN : ∀ i, N i ⊆ G) (H : Lam (Y.mM.restrict G) N) {V : ℕ → Set (Pt Y.X)}
    (hV : ∀ i, ∀ᵐ m ∂Y.mM, m ∈ N i → Y.pX m ∈ V i) (hV2 : ∀ J, Dis N J → (∀ j ∈ J, 0 < Y.mM.real (N j)) → ∑ j ∈ J, Y.mX.real (V j) ≤ 1)
    (ρ : ℕ → ℝ) {C0 ξ : ℝ} (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (hρ1 : ∀ i, Y.mM.real (N i) ≤ ρ i) (hρ : ∀ J, Dis N J → (∀ j ∈ J, 0 < Y.mM.real (N j)) → ∑ j ∈ J, ρ j ≤ C0)
    (hC : C0 ≤ (1 + ξ ^ 2 / 100000) * Y.mM.real G) :
    ∃ (i : ℕ) (J : Finset ℕ), 0 < Y.mM.real (N i) ∧ ρ i ≤ (1 + ξ) * Y.mM.real (N i) ∧ Dis N J ∧ (∀ j ∈ J, 0 < Y.mM.real (N j) ∧ Y.mM.real (N j) ≤ ξ * Y.mM.real (N i) ∧ N j ⊆ N i) ∧
      Y.mM.real (N i \ ⋃ j ∈ J, N j) ≤ ξ * Y.mM.real (N i) ∧
      (∀ j ∈ J, ∀ k ∈ J, Y.mM {m | m ∈ N i ∧ (Y.ka (Y.pA m) (N j) ≠ 0 ∧ Y.ka (Y.pA m) (N k) ≠ 0) ∧ Y.kb (Y.pB m) (N j) ≠ 0 ∧ Y.kb (Y.pB m) (N k) ≠ 0} ≠ 0) ∧
      ∀ L ⊆ J, ∀ R ⊆ J, Disjoint L R →
        ∫ a, |Y.dA (⋃ j ∈ L, N j) a - Y.dA (⋃ j ∈ R, N j) a| ∂Y.mA ≤ ξ * Y.mM.real (N i) + |Y.mM.real (⋃ j ∈ L, N j) - Y.mM.real (⋃ j ∈ R, N j)| ∧
        ∫ a, |Y.dB (⋃ j ∈ L, N j) a - Y.dB (⋃ j ∈ R, N j) a| ∂Y.mB ≤ ξ * Y.mM.real (N i) + |Y.mM.real (⋃ j ∈ L, N j) - Y.mM.real (⋃ j ∈ R, N j)| := by
  classical
  have mN := H.meas
  have νr : ∀ i, (Y.mM.restrict G).real (N i) = Y.mM.real (N i) := fun i => by rw [measureReal_restrict_apply (mN i), Set.inter_eq_left.mpr (hN i)]
  have uu : (Y.mM.restrict G).real Set.univ = Y.mM.real G := by simp
  have u0 : 0 < Y.mM.real G := ENNReal.toReal_pos G0 (measure_ne_top _ _)
  set θ := ξ / 100 with hθ
  have θ0 : 0 < θ := by positivity
  set e := θ ^ 2 / 2 with he
  have e0 : 0 < e := by positivity
  have en_le' : ∀ i, Y.en (N i) ≤ 2 * Y.mX.real (V i) := fun i => by
    have h1 : Y.mX.real (toMeasurable Y.mX (V i)) = Y.mX.real (V i) := by simp only [Measure.real, measure_toMeasurable]
    have mV := measurableSet_toMeasurable Y.mX (V i)
    have h2 : Y.mM (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) = 0 := null_ae (hV i) fun m hm h => hm.2 (subset_toMeasurable _ _ (h hm.1))
    have mI := (mN i).inter (Y.mpX mV)
    have eA : ∀ᵐ a ∂Y.mA, Y.dA (N i) a = Y.dA (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) a := by
      have := ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).null ((mN i).diff (Y.mpX mV))).mp h2
      filter_upwards [this] with a ha
      refine le_antisymm ?_ (dA_mono Set.inter_subset_left a)
      have h3 : Y.dA (N i) a ≤ Y.dA (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) a + (Y.ka a).real (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) := by
        refine (measureReal_mono (Set.inter_union_sdiff (N i) _).superset).trans (measureReal_union_le _ _)
      have h4 : (Y.ka a).real (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) = 0 := by rw [Measure.real]; exact (congrArg _ ha).trans rfl
      linarith
    have eB : ∀ᵐ a ∂Y.mB, Y.dB (N i) a = Y.dB (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) a := by
      have := ((fib Y.Z Y.b Y.a Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM).null ((mN i).diff (Y.mpX mV))).mp h2
      filter_upwards [this] with a ha
      refine le_antisymm ?_ (dA_mono (Y := Y.swap) Set.inter_subset_left a)
      have h3 : Y.dB (N i) a ≤ Y.dB (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) a + (Y.kb a).real (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) := by
        refine (measureReal_mono (Set.inter_union_sdiff (N i) _).superset).trans (measureReal_union_le _ _)
      have h4 : (Y.kb a).real (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) = 0 := by rw [Measure.real]; exact (congrArg _ ha).trans rfl
      linarith
    have eM : Y.mM.real (N i) = Y.mM.real (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) := by
      refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
      have h3 := (measureReal_mono (μ := Y.mM) (Set.inter_union_sdiff (N i) (Y.pX ⁻¹' toMeasurable Y.mX (V i))).superset).trans (measureReal_union_le _ _)
      have h4 : Y.mM.real (N i \ Y.pX ⁻¹' toMeasurable Y.mX (V i)) = 0 := by rw [Measure.real, h2]; rfl
      linarith
    have : Y.en (N i) = Y.en (N i ∩ Y.pX ⁻¹' toMeasurable Y.mX (V i)) := by
      unfold en
      rw [eM, integral_congr_ae (eA.mono fun a ha => by show Y.dA (N i) a ^ 2 = _; rw [ha]), integral_congr_ae (eB.mono fun a ha => by show Y.dB (N i) a ^ 2 = _; rw [ha])]
    rw [this, ← h1]; exact en_le mI Set.inter_subset_right
  have en0 : ∀ i, ¬ 0 < Y.mM.real (N i) → Y.en (N i) = 0 := fun i hi => by
    have : Y.mM.real (N i) = 0 := le_antisymm (not_lt.mp hi) measureReal_nonneg
    simp only [en, this, div_zero]
  obtain ⟨i, g1, g2, g3⟩ := H.good (fun i => Y.en (N i)) ρ (C := 2) (C0 := C0) (η := ξ ^ 2 / 100000 * Y.mM.real G) (e := e) (fun i => en_nn _)
    (fun J hJ => by
      let J' := J.filter fun j => 0 < Y.mM.real (N j)
      have h1 : ∑ j ∈ J, Y.en (N j) = ∑ j ∈ J', Y.en (N j) := (sum_subset (filter_subset _ _) fun j hj hj' => en0 j fun h => hj' (mem_filter.mpr ⟨hj, h⟩)).symm
      have h2 := hV2 J' (fun a ha b hb hab => hJ a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) fun j hj => (mem_filter.mp hj).2
      rw [h1]
      calc _ ≤ ∑ j ∈ J', 2 * Y.mX.real (V j) := sum_le_sum fun j _ => en_le' j
        _ ≤ 2 := by rw [← mul_sum]; linarith)
    (fun i => by rw [νr]; exact hρ1 i) (fun J hJ hp => hρ J hJ fun j hj => by rw [← νr]; exact hp j hj) e0 (by rw [uu]; exact u0) (by rw [uu]; linarith)
    (by rw [uu, he, hθ]; nlinarith [mul_pos (pow_pos ξ0 2) u0]) (by positivity)
  rw [νr] at g1 g2
  set ν := Y.mM.real (N i) with hν
  have ν1 : ν ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans (loeb_le_one _))
  have θ1 : θ ≤ 1 / 100 := by rw [hθ]; linarith
  -- small sets that cover nearly all
  set κ := e * ν ^ 2 / 4 with hκ
  have κ0 : 0 < κ := by positivity
  have ν2 : ν ^ 2 ≤ ν := by nlinarith
  have e1 : e ≤ θ / 200 := by rw [he]; nlinarith
  have κξ : κ ≤ θ * ν := by
    have : e * ν ^ 2 ≤ θ / 200 * ν := mul_le_mul e1 ν2 (by positivity) (by positivity)
    rw [hκ]; nlinarith
  have κν : κ < ν := by nlinarith
  obtain ⟨I, dI, pI, cI⟩ := H.cover (J := ∅) κ0 (by simp) (mN i) (fun k hk => by
    rcases H.lam k i with h | h | h
    · exact Or.inl h
    · have := measureReal_mono (μ := Y.mM.restrict G) h
      rw [νr i] at this
      exact absurd (this.trans hk) (not_le.mpr κν)
    · exact Or.inr h) κ0
  have pI1 : ∀ j ∈ I, 0 < Y.mM.real (N j) := fun j hj => by rw [← νr]; exact (pI j hj).1
  have pI2 : ∀ j ∈ I, Y.mM.real (N j) ≤ κ := fun j hj => by rw [← νr]; exact (pI j hj).2.1
  have pI3 : ∀ j ∈ I, N j ⊆ N i := fun j hj => (pI j hj).2.2.1
  have mU : ∀ I : Finset ℕ, MeasurableSet (⋃ j ∈ I, N j) := fun I => Finset.measurableSet_biUnion _ fun j _ => mN j
  have rest : Y.mM.real (N i \ ⋃ j ∈ I, N j) ≤ κ := by
    have h1 : (⋃ j ∈ (∅ : Finset ℕ), N j) ∪ ⋃ j ∈ I, N j = ⋃ j ∈ I, N j := by simp
    rw [h1, measureReal_restrict_apply ((mN i).diff (mU I)), Set.inter_eq_left.mpr (Set.sdiff_subset.trans (hN i))] at cI
    exact cI
  have gain := g3 I dI fun j hj => ⟨(pI j hj).1, pI3 j hj⟩
  rw [νr] at gain
  have sA := star_a (Y := Y) (J := I) (S := N) (T := N i) mN (mN i) dI pI1 pI3 g1
  have sB := star_a (Y := Y.swap) (J := I) (S := N) (T := N i) mN (mN i) dI pI1 pI3 g1
  change _ ≤ ∑ j ∈ I, (∫ b, Y.dB (N j) b ^ 2 ∂Y.mB) / Y.mM.real (N j) - (∫ b, Y.dB (N i) b ^ 2 ∂Y.mB) / ν + 2 / ν * Y.mM.real (N i \ ⋃ j ∈ I, N j) at sB
  have tot : ∑ j ∈ I, Y.dev (N j) (N i) + ∑ j ∈ I, Y.swap.dev (N j) (N i) ≤ θ ^ 2 * ν := by
    have h1 : ∑ j ∈ I, Y.en (N j) = ∑ j ∈ I, (∫ a, Y.dA (N j) a ^ 2 ∂Y.mA) / Y.mM.real (N j) + ∑ j ∈ I, (∫ b, Y.dB (N j) b ^ 2 ∂Y.mB) / Y.mM.real (N j) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => add_div _ _ _
    have h2 : Y.en (N i) = (∫ a, Y.dA (N i) a ^ 2 ∂Y.mA) / ν + (∫ b, Y.dB (N i) b ^ 2 ∂Y.mB) / ν := add_div _ _ _
    have h3 : 2 / ν * Y.mM.real (N i \ ⋃ j ∈ I, N j) ≤ e * ν / 2 := by
      calc _ ≤ 2 / ν * κ := mul_le_mul_of_nonneg_left rest (by positivity)
        _ = _ := by rw [hκ]; field_simp; ring
    have h4 : θ ^ 2 * ν = 2 * (e * ν) := by rw [he]; ring
    rw [h1, h2] at gain
    rw [h4]; linarith
  have dA0 : 0 ≤ ∑ j ∈ I, Y.dev (N j) (N i) := sum_nonneg fun j _ => dev_nn _ _
  have dB0 : 0 ≤ ∑ j ∈ I, Y.swap.dev (N j) (N i) := sum_nonneg fun j _ => dev_nn (Y := Y.swap) _ _
  -- the typical parts
  let bA : ℕ → ℝ := fun j => Y.mM.real (N i ∩ Y.pA ⁻¹' {a | Y.ka a (N j) = 0})
  let bB : ℕ → ℝ := fun j => Y.mM.real (N i ∩ Y.pB ⁻¹' {a | Y.kb a (N j) = 0})
  have sumI : ∑ j ∈ I, Y.mM.real (N j) ≤ ν := by
    rw [← measureReal_biUnion_finset (fun a ha b hb hab => dI a ha b hb hab) fun j _ => mN j]; exact measureReal_mono (Set.iUnion₂_subset pI3)
  have wt : ∑ j ∈ I, Y.mM.real (N j) * (bA j + bB j) ≤ 2 * θ * ν ^ 2 := by
    have h1 : ∀ j ∈ I, Y.mM.real (N j) * (bA j + bB j) ≤ ν / (2 * θ) * (Y.dev (N j) (N i) + Y.swap.dev (N j) (N i)) + θ * ν * Y.mM.real (N j) := fun j hj => by
      have k1 := blind_a (Y := Y) (mN j) (mN i) (pI1 j hj) (pI3 j hj) g1 θ0
      have k2 : Y.mM.real (N j) * bB j ≤ ν / (2 * θ) * Y.swap.dev (N j) (N i) + θ / 2 * Y.mM.real (N j) * ν := blind_a (Y := Y.swap) (mN j) (mN i) (pI1 j hj) (pI3 j hj) g1 θ0
      change Y.mM.real (N j) * bA j ≤ _ at k1
      rw [mul_add, mul_add]; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    have k1 : ν / (2 * θ) * (∑ j ∈ I, Y.dev (N j) (N i) + ∑ j ∈ I, Y.swap.dev (N j) (N i)) ≤ ν / (2 * θ) * (θ ^ 2 * ν) := mul_le_mul_of_nonneg_left tot (by positivity)
    have k2 : ν / (2 * θ) * (θ ^ 2 * ν) = θ / 2 * ν ^ 2 := by field_simp
    have k3 : θ * ν * ∑ j ∈ I, Y.mM.real (N j) ≤ θ * ν * ν := mul_le_mul_of_nonneg_left sumI (by positivity)
    nlinarith
  let J := I.filter fun j => bA j + bB j ≤ ν / 8
  have JI : J ⊆ I := filter_subset _ _
  have atyp : ∑ j ∈ I \ J, Y.mM.real (N j) ≤ 16 * θ * ν := by
    have h1 : ∑ j ∈ I \ J, Y.mM.real (N j) * (ν / 8) ≤ ∑ j ∈ I, Y.mM.real (N j) * (bA j + bB j) := by
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun j _ _ => mul_nonneg measureReal_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg))
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
      have : ν / 8 < bA j + bB j := by by_contra hc; exact h2 (mem_filter.mpr ⟨h1, not_lt.mp hc⟩)
      exact mul_le_mul_of_nonneg_left this.le measureReal_nonneg
    rw [← sum_mul] at h1
    have h2 := h1.trans wt
    have h3 : (∑ j ∈ I \ J, Y.mM.real (N j)) * ν ≤ 16 * θ * ν * ν := by nlinarith
    exact le_of_mul_le_mul_right h3 g1
  have dJ : Dis N J := fun a ha b hb hab => dI a (JI ha) b (JI hb) hab
  have devJ : ∑ j ∈ J, Y.dev (N j) (N i) ≤ θ ^ 2 * ν := (sum_le_sum_of_subset_of_nonneg JI fun j _ _ => dev_nn _ _).trans (by linarith)
  have devJ' : ∑ j ∈ J, Y.swap.dev (N j) (N i) ≤ θ ^ 2 * ν := (sum_le_sum_of_subset_of_nonneg JI fun j _ _ => dev_nn (Y := Y.swap) _ _).trans (by linarith)
  have θξ : θ * ν ≤ ξ * ν := mul_le_mul_of_nonneg_right (by rw [hθ]; linarith) g1.le
  refine ⟨i, J, g1, g2.trans (mul_le_mul_of_nonneg_right (by nlinarith) g1.le), dJ, fun j hj => ⟨pI1 j (JI hj), (pI2 j (JI hj)).trans (κξ.trans θξ), pI3 j (JI hj)⟩, ?_, fun j hj k hk hz => ?_, fun L hL R hR hLR => ⟨?_, ?_⟩⟩
  · have h1 : N i \ ⋃ j ∈ J, N j ⊆ (N i \ ⋃ j ∈ I, N j) ∪ ⋃ j ∈ I \ J, N j := fun m hm => by
      by_cases h : m ∈ ⋃ j ∈ I, N j
      · obtain ⟨j, hj, hmj⟩ := Set.mem_iUnion₂.mp h
        exact Or.inr (Set.mem_biUnion (x := j) (mem_coe.mpr (mem_sdiff.mpr ⟨hj, fun h' => hm.2 (Set.mem_biUnion (x := j) (mem_coe.mpr h') hmj)⟩)) hmj)
      · exact Or.inl ⟨hm.1, h⟩
    refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
    have h2 := (measureReal_biUnion_finset_le (μ := Y.mM) (I \ J) N).trans atyp
    have h3 : 17 * (θ * ν) ≤ ξ * ν := by rw [hθ]; nlinarith
    linarith
  · have b1 := (mem_filter.mp hj).2; have b2 := (mem_filter.mp hk).2
    have h1 : ν ≤ bA j + bB j + (bA k + bB k) := by
      have h2 : Y.mM.real (N i) ≤ Y.mM.real ((N i ∩ Y.pA ⁻¹' {a | Y.ka a (N j) = 0} ∪ N i ∩ Y.pB ⁻¹' {a | Y.kb a (N j) = 0}) ∪ (N i ∩ Y.pA ⁻¹' {a | Y.ka a (N k) = 0} ∪ N i ∩ Y.pB ⁻¹' {a | Y.kb a (N k) = 0})) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with m hm h
        by_contra hc
        simp only [Set.mem_union, not_or] at hc
        exact hm ⟨h, ⟨fun h' => hc.1.1 ⟨h, h'⟩, fun h' => hc.2.1 ⟨h, h'⟩⟩, fun h' => hc.1.2 ⟨h, h'⟩, fun h' => hc.2.2 ⟨h, h'⟩⟩
      exact h2.trans ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
    linarith
  · exact (bal_a (Y := Y) mN (mN i) dJ (fun j hj => pI1 j (JI hj)) (fun j hj => pI3 j (JI hj)) g1 hL hR hLR θ0 devJ).trans (add_le_add_left θξ _)
  · exact (bal_a (Y := Y.swap) mN (mN i) dJ (fun j hj => pI1 j (JI hj)) (fun j hj => pI3 j (JI hj)) g1 hL hR hLR θ0 devJ').trans (add_le_add_left θξ _)
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.run
