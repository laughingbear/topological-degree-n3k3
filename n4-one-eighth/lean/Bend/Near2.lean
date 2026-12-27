import Bend.Cent2

/-!
# P1088, P1099: countably many points of the plane of cuts that are near to almost all pairs of members at one hub (Lemma 2 of P1099)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- the crossing point of two lines -/
noncomputable def kk (α p β q : K) : K := (β - q * α) / (1 - p * q)
noncomputable def ll (α p β q : K) : K := (α - p * β) / (1 - p * q)
lemma kl_a {α p β q : K} (h : 1 - p * q ≠ 0) : α - ll α p β q - kk α p β q * p = 0 := by
  have : (α - p * β) / (1 - p * q) + (β - q * α) / (1 - p * q) * p = α := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  unfold kk ll; linear_combination -this
lemma kl_b {α p β q : K} (h : 1 - p * q ≠ 0) : β - kk α p β q - ll α p β q * q = 0 := by
  have : (β - q * α) / (1 - p * q) + (α - p * β) / (1 - p * q) * q = β := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  unfold kk ll; linear_combination -this

/-- the inequality: `u`, `w` = step from the point of the first member to the point of the sample -/
lemma near_pure {T τ ε u w p q a a' b b' α β : K} (T0 : 0 < T) (h1 : 1000 * τ ≤ T) (h2 : 1000 * (ε * T) ≤ 1) (τ0 : 0 < τ) (ε0 : 0 < ε)
    (hp : |p| ≤ τ) (hq : |q| ≤ ε) (ha : |a| ≤ τ) (ha' : |a'| ≤ τ) (hb : |b| ≤ ε) (hb' : |b'| ≤ ε) (g1 : |u + w * p| ≤ |α|) (g2 : |w + u * q| ≤ |β|) :
    let d := max |(-(u + w * a)) - (α - u - w * a')| |T * ((-(w + u * b)) - (β - w - u * b'))|
    |(-(u + w * a))| ≤ 20 * d ∧ |α - u - w * a'| ≤ 20 * d ∧ |T * (-(w + u * b))| ≤ 20 * d ∧ |T * (β - w - u * b')| ≤ 20 * d := by
  intro d
  obtain ⟨M, hM⟩ : ∃ M, M = max |α| (T * |β|) := ⟨_, rfl⟩
  have M1 : |α| ≤ M := by rw [hM]; exact le_max_left _ _
  have M2 : T * |β| ≤ M := by rw [hM]; exact le_max_right _ _
  have M0 : 0 ≤ M := (abs_nonneg α).trans M1
  have mul_le : ∀ {z y e : K}, |y| ≤ e → |z * y| ≤ |z| * e := fun {z y e} h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have k1 := mul_le (z := w) hp
  have k2 := mul_le (z := u) hq
  have u1 : |u| ≤ |α| + |w| * τ := by
    have : |u| = |(u + w * p) - w * p| := by ring_nf
    rw [this]; exact (abs_sub _ _).trans (add_le_add g1 k1)
  have w1 : |w| ≤ |β| + |u| * ε := by
    have : |w| = |(w + u * q) - u * q| := by ring_nf
    rw [this]; exact (abs_sub _ _).trans (add_le_add g2 k2)
  have u0 := abs_nonneg u; have w0 := abs_nonneg w; have β0 := abs_nonneg β
  have wt : T * |w| ≤ M + |u| / 1000 := by nlinarith
  have wτ : |w| * τ ≤ T * |w| / 1000 := by nlinarith
  have u2 : |u| ≤ 2 * M := by nlinarith
  have w2 : T * |w| ≤ 2 * M := by nlinarith
  have uε : T * (|u| * ε) ≤ |u| / 1000 := by nlinarith
  have c1 := mul_le (z := w) ha; have c2 := mul_le (z := w) ha'; have c3 := mul_le (z := u) hb; have c4 := mul_le (z := u) hb'
  have T3 := mul_le_mul_of_nonneg_left c3 T0.le; have T4 := mul_le_mul_of_nonneg_left c4 T0.le
  have aT : ∀ z : K, |T * z| = T * |z| := fun z => by rw [abs_mul, abs_of_pos T0]
  -- the distance is large
  have big : M ≤ 2 * d := by
    have d1 : |α| - M / 100 ≤ d := by
      refine le_trans ?_ (le_max_left _ _)
      have e : (-(u + w * a)) - (α - u - w * a') = -(α + (w * a - w * a')) := by ring
      rw [e, abs_neg]
      have := abs_sub_abs_le_abs_sub α (-(w * a - w * a'))
      rw [abs_neg, sub_neg_eq_add] at this
      have := abs_sub (w * a) (w * a')
      linarith
    have d2 : T * |β| - M / 100 ≤ d := by
      refine le_trans ?_ (le_max_right _ _)
      have e : T * ((-(w + u * b)) - (β - w - u * b')) = -(T * β + (T * (u * b) - T * (u * b'))) := by ring
      rw [e, abs_neg]
      have := abs_sub_abs_le_abs_sub (T * β) (-(T * (u * b) - T * (u * b')))
      rw [abs_neg, sub_neg_eq_add, aT] at this
      have h3 := abs_sub (T * (u * b)) (T * (u * b'))
      rw [aT, aT] at h3
      linarith
    rcases max_choice |α| (T * |β|) with h | h <;> rw [h] at hM <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_neg]; have := abs_add_le u (w * a); linarith
  · have := abs_sub (α - u) (w * a'); have := abs_sub α u; linarith
  · rw [aT, abs_neg]; have := mul_le_mul_of_nonneg_left (abs_add_le w (u * b)) T0.le; linarith
  · rw [aT]
    have h3 := mul_le_mul_of_nonneg_left (abs_sub (β - w) (u * b')) T0.le
    have h4 := mul_le_mul_of_nonneg_left (abs_sub β w) T0.le
    linarith

lemma s_of_max {z a b : K} (h : |z| ≤ 20 * max |a| |b|) : min (s a) (s b) ≤ s z := by
  by_contra hc
  rw [not_le, lt_min_iff] at hc
  have h1 := Two.s_lt1 hc.1 20; have h2 := Two.s_lt1 hc.2 20
  push_cast at h1 h2
  rcases max_choice |a| |b| with e | e <;> rw [e] at h <;> linarith

namespace Two
variable (Y : Two)

/-- pairs of members at one hub -/
noncomputable def dbl : Wt fun n => Y.M n × Y.M n where
  v n p := ∑ x, (uni Y.Z Y.cX).v n x * (Y.H.s n x p.1 * Y.H.s n x p.2)
  nn n p := sum_nonneg fun x _ => mul_nonneg ((uni Y.Z Y.cX).nn n x) (mul_nonneg (Y.H.nn n x _) (Y.H.nn n x _))
  le n := by
    rw [sum_comm]
    refine (sum_le_sum fun x _ => ?_).trans ((uni Y.Z Y.cX).le n)
    rw [← mul_sum, Fintype.sum_prod_type]
    refine mul_le_of_le_one_right ((uni Y.Z Y.cX).nn n x) ?_
    simp only [← mul_sum]
    exact (sum_le_sum fun m _ => mul_le_of_le_one_right (Y.H.nn n x m) (Y.H.le n x)).trans (Y.H.le n x)
noncomputable def sdbl : Slices Y.dbl (uni Y.Z Y.cX) where
  s n x p := Y.H.s n x p.1 * Y.H.s n x p.2
  nn n x p := mul_nonneg (Y.H.nn n x _) (Y.H.nn n x _)
  le n x := by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum]
    exact (sum_le_sum fun m _ => mul_le_of_le_one_right (Y.H.nn n x m) (Y.H.le n x)).trans (Y.H.le n x)
  eq n p := rfl
lemma sdbl_at (x : Pt Y.X) : Y.sdbl.at x = prW (Y.H.at x) (Y.H.at x) := rfl

variable {Y}
/-- almost every member has many `a` at least as near to a given line -/
lemma strip_a (v : Fin 5 → K) (x : Pt Y.X) (k l : K) : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → Y.mA {y | |Y.a2 y| ≤ Y.τ ∧ |Y.eA v k l y| ≤ |Y.eA v k l (Y.pA m)|} ≠ 0 := by
  have : Y.kx x {m | m ∈ Y.G ∧ Y.mA {y | |Y.a2 y| ≤ Y.τ ∧ |Y.eA v k l y| ≤ |Y.eA v k l (Y.pA m)|} = 0} = 0 := by
    by_contra h0
    obtain ⟨c, hc⟩ := quant (Y.H.at x) ((Y.iA v k l).comp Y.a).abs
    have hc : Qu (Y.kx x) (fun m => |Y.eA v k l (Y.pA m)|) c := hc
    obtain ⟨i, h1, m, hm, h2⟩ := hc.lo h0
    refine h1 (nonpos_iff_eq_zero.mp (le_trans ?_ ((Y.kx_a x _).trans hm.2.le)))
    exact measure_mono fun m' hm' => ⟨Y.aτ m' hm'.1.1, le_trans hm'.2 h2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m h1 h2 h3 using h1 ⟨h2, h3⟩
lemma strip_b (v : Fin 5 → K) (x : Pt Y.X) (k l : K) : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → Y.mB {y | |Y.b1 y| ≤ Y.ε ∧ |Y.eB v k l y| ≤ |Y.eB v k l (Y.pB m)|} ≠ 0 := strip_a (Y := Y.swap) v x l k

lemma prod_ne {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)] (w : Wt A) (w' : Wt B) {S : Set (Pt A)} {T : Set (Pt B)}
    (h1 : loeb w S ≠ 0) (h2 : loeb w' T ≠ 0) {E : Set (Pt fun n => A n × B n)} (mE : MeasurableSet E) (h : ∀ a ∈ S, ∀ b ∈ T, pr a b ∈ E) : loeb (prW w w') E ≠ 0 := fun hz => by
  refine h1 (null_ae (((sl1 w w').null mE).mp hz) fun a ha h3 => h2 ?_)
  rw [sl1_at w w' a mE] at h3
  exact measure_mono_null (fun b hb => h a ha b hb) h3

set_option maxHeartbeats 1000000 in
/-- **near points from a countable list** -/
theorem near_pts (v : Fin 5 → K) : ∃ C : Set K, C.Countable ∧ ∀ᵐ x ∂Y.mX, ∀ᵐ m ∂Y.kx x, ∀ᵐ m' ∂Y.kx x, m ∈ Y.G → m' ∈ Y.G → ∃ k ∈ C, ∃ l ∈ C, Y.Nr v x k l m m' := by
  classical
  let P2 : ℕ → Type := fun n => Y.M n × Y.M n
  let p1 : Pt P2 → Pt Y.M := mp fun n (q : Y.M n × Y.M n) => q.1
  let p2 : Pt P2 → Pt Y.M := mp fun n (q : Y.M n × Y.M n) => q.2
  let T : Set (Pt P2) := p1 ⁻¹' Y.G ∩ p2 ⁻¹' Y.G
  have mT : MeasurableSet T := (meas_mp _ Y.mG).inter (meas_mp _ Y.mG)
  -- the point of the first member
  let Kp : Pt P2 → K := fun p => kk (Y.fa v (Y.pA (p1 p))) (Y.a2 (Y.pA (p1 p))) (Y.fb v (Y.pB (p1 p))) (Y.b1 (Y.pB (p1 p)))
  let Lp : Pt P2 → K := fun p => ll (Y.fa v (Y.pA (p1 p))) (Y.a2 (Y.pA (p1 p))) (Y.fb v (Y.pB (p1 p))) (Y.b1 (Y.pB (p1 p)))
  have i1 : Int fun p : Pt P2 => Y.fa v (Y.pA (p1 p)) := ((Y.ia v).comp Y.a).comp _
  have i2 : Int fun p : Pt P2 => Y.a2 (Y.pA (p1 p)) := ((Y.ia Y.z2).comp Y.a).comp _
  have i3 : Int fun p : Pt P2 => Y.fb v (Y.pB (p1 p)) := ((Y.ib v).comp Y.b).comp _
  have i4 : Int fun p : Pt P2 => Y.b1 (Y.pB (p1 p)) := ((Y.ib Y.z1).comp Y.b).comp _
  have iK : Int Kp := (i3.sub (i4.mul i1)).div ((Int.const 1).sub (i2.mul i4))
  have iL : Int Lp := (i1.sub (i2.mul i3)).div ((Int.const 1).sub (i2.mul i4))
  -- the point of a pair of samples
  let Ka : Pt Y.A × Pt Y.B → K := fun i => kk (Y.fa v i.1) (Y.a2 i.1) (Y.fb v i.2) (Y.b1 i.2)
  let La : Pt Y.A × Pt Y.B → K := fun i => ll (Y.fa v i.1) (Y.a2 i.1) (Y.fb v i.2) (Y.b1 i.2)
  let P : Pt Y.A × Pt Y.B → Set (Pt P2) := fun i => {p | Y.Nr v (Y.pX (p1 p)) (Ka i) (La i) (p1 p) (p2 p)}
  have mP : ∀ i, MeasurableSet (P i) := fun i => by
    have ia : ∀ q : Pt P2 → Pt Y.M, (∃ φ : ∀ n, P2 n → Y.M n, q = mp φ) → Int fun p => Y.eA v (Ka i) (La i) (Y.pA (q p)) := by rintro _ ⟨φ, rfl⟩; exact ((Y.iA v _ _).comp Y.a).comp φ
    have ib : ∀ q : Pt P2 → Pt Y.M, (∃ φ : ∀ n, P2 n → Y.M n, q = mp φ) → Int fun p => Y.eB v (Ka i) (La i) (Y.pB (q p)) := by rintro _ ⟨φ, rfl⟩; exact ((Y.iB v _ _).comp Y.b).comp φ
    have it : Int fun p : Pt P2 => Y.t (Y.pX (p1 p)) := ((Y.ix Y.z2).comp Y.x).comp _
    have a1 := ia p1 ⟨_, rfl⟩; have a2 := ia p2 ⟨_, rfl⟩; have b1 := ib p1 ⟨_, rfl⟩; have b2 := ib p2 ⟨_, rfl⟩
    have mm : ∀ {f g h : Pt P2 → K}, Int f → Int g → Int h → MeasurableSet {p | min (s (f p)) (s (g p)) ≤ s (h p)} := fun hf hg hh => by
      simp only [min_le_iff]; exact (meas_sle hf hh).union (meas_sle hg hh)
    have d1 := a1.sub a2; have d2 := it.mul (b1.sub b2)
    exact (mm d1 d2 a1).inter ((mm d1 d2 a2).inter ((mm d1 d2 (it.mul b1)).inter (mm d1 d2 (it.mul b2))))
  -- strips
  let EA : Set (Pt fun n => P2 n × Y.A n) := {w | |Y.a2 (mp (fun _ q => q.2) w)| ≤ Y.τ} ∩
    {w | |Y.fa v (mp (fun _ q => q.2) w) - Lp (mp (fun _ q => q.1) w) - Kp (mp (fun _ q => q.1) w) * Y.a2 (mp (fun _ q => q.2) w)| ≤
      |Y.fa v (Y.pA (p2 (mp (fun _ q => q.1) w))) - Lp (mp (fun _ q => q.1) w) - Kp (mp (fun _ q => q.1) w) * Y.a2 (Y.pA (p2 (mp (fun _ q => q.1) w)))|}
  let EB : Set (Pt fun n => P2 n × Y.B n) := {w | |Y.b1 (mp (fun _ q => q.2) w)| ≤ Y.ε} ∩
    {w | |Y.fb v (mp (fun _ q => q.2) w) - Kp (mp (fun _ q => q.1) w) - Lp (mp (fun _ q => q.1) w) * Y.b1 (mp (fun _ q => q.2) w)| ≤
      |Y.fb v (Y.pB (p2 (mp (fun _ q => q.1) w))) - Kp (mp (fun _ q => q.1) w) - Lp (mp (fun _ q => q.1) w) * Y.b1 (Y.pB (p2 (mp (fun _ q => q.1) w)))|}
  have mEA : MeasurableSet EA := by
    have j1 : Int fun w : Pt (fun n => P2 n × Y.A n) => Lp (mp (fun _ q => q.1) w) := iL.comp _
    have j2 : Int fun w : Pt (fun n => P2 n × Y.A n) => Kp (mp (fun _ q => q.1) w) := iK.comp _
    have j3 : Int fun w : Pt (fun n => P2 n × Y.A n) => Y.fa v (mp (fun _ q => q.2) w) := (Y.ia v).comp _
    have j4 : Int fun w : Pt (fun n => P2 n × Y.A n) => Y.a2 (mp (fun _ q => q.2) w) := (Y.ia Y.z2).comp _
    have j5 : Int fun w : Pt (fun n => P2 n × Y.A n) => Y.fa v (Y.pA (p2 (mp (fun _ q => q.1) w))) := (((Y.ia v).comp Y.a).comp (fun n (q : P2 n) => q.2)).comp _
    have j6 : Int fun w : Pt (fun n => P2 n × Y.A n) => Y.a2 (Y.pA (p2 (mp (fun _ q => q.1) w))) := (((Y.ia Y.z2).comp Y.a).comp (fun n (q : P2 n) => q.2)).comp _
    exact (meas_le j4.abs (Int.const _)).inter (meas_le ((j3.sub j1).sub (j2.mul j4)).abs ((j5.sub j1).sub (j2.mul j6)).abs)
  have mEB : MeasurableSet EB := by
    have j1 : Int fun w : Pt (fun n => P2 n × Y.B n) => Lp (mp (fun _ q => q.1) w) := iL.comp _
    have j2 : Int fun w : Pt (fun n => P2 n × Y.B n) => Kp (mp (fun _ q => q.1) w) := iK.comp _
    have j3 : Int fun w : Pt (fun n => P2 n × Y.B n) => Y.fb v (mp (fun _ q => q.2) w) := (Y.ib v).comp _
    have j4 : Int fun w : Pt (fun n => P2 n × Y.B n) => Y.b1 (mp (fun _ q => q.2) w) := (Y.ib Y.z1).comp _
    have j5 : Int fun w : Pt (fun n => P2 n × Y.B n) => Y.fb v (Y.pB (p2 (mp (fun _ q => q.1) w))) := (((Y.ib v).comp Y.b).comp (fun n (q : P2 n) => q.2)).comp _
    have j6 : Int fun w : Pt (fun n => P2 n × Y.B n) => Y.b1 (Y.pB (p2 (mp (fun _ q => q.1) w))) := (((Y.ib Y.z1).comp Y.b).comp (fun n (q : P2 n) => q.2)).comp _
    exact (meas_le j4.abs (Int.const _)).inter (meas_le ((j3.sub j2).sub (j1.mul j4)).abs ((j5.sub j2).sub (j1.mul j6)).abs)
  have zA : loeb Y.dbl (T ∩ {p | Y.mA (pr p ⁻¹' EA) = 0}) = 0 := by
    have mS : MeasurableSet (T ∩ {p | Y.mA (pr p ⁻¹' EA) = 0}) := mT.inter ((meas_sec (uni Y.Z Y.cA) Y.dbl mEA) (measurableSet_singleton 0))
    refine (Y.sdbl.null mS).mpr (ae_of_all _ fun x => ?_)
    rw [sdbl_at]
    refine ((sl1 _ _).null mS).mpr (ae_of_all _ fun m => ?_)
    rw [sl1_at _ _ m mS]
    exact null_ae (strip_a v x (Kp (pr m m)) (Lp (pr m m))) fun m' hm' h => h hm'.1.2 hm'.2
  have zB : loeb Y.dbl (T ∩ {p | Y.mB (pr p ⁻¹' EB) = 0}) = 0 := by
    have mS : MeasurableSet (T ∩ {p | Y.mB (pr p ⁻¹' EB) = 0}) := mT.inter ((meas_sec (uni Y.Z Y.cB) Y.dbl mEB) (measurableSet_singleton 0))
    refine (Y.sdbl.null mS).mpr (ae_of_all _ fun x => ?_)
    rw [sdbl_at]
    refine ((sl1 _ _).null mS).mpr (ae_of_all _ fun m => ?_)
    rw [sl1_at _ _ m mS]
    exact null_ae (strip_b v x (Kp (pr m m)) (Lp (pr m m))) fun m' hm' h => h hm'.1.2 hm'.2
  -- samples in the strips are near
  have good : ∀ p ∈ T, ∀ y ∈ pr p ⁻¹' EA, ∀ z ∈ pr p ⁻¹' EB, p ∈ P (y, z) := fun p hp y hy z hz => by
    have t0 : 0 < Y.t (Y.pX (p1 p)) := Y.tp _
    have h1 := s_lt1 (Y.tτ _ hp.1) 1000
    have h2 := s_lt1 (Y.tε _ hp.1) 1000
    change _ * |Y.τ| < |Y.t (Y.pX (p1 p))| at h1
    change _ * |Y.ε * Y.t (Y.pX (p1 p))| < |1| at h2
    rw [abs_of_pos Y.τ0, abs_of_pos t0] at h1
    rw [abs_one, abs_of_pos (mul_pos Y.ε0 t0)] at h2
    push_cast at h1 h2
    have te := te_small t0 h1.le h2.le Y.ε0
    have a1 : |Y.a2 (Y.pA (p1 p))| ≤ Y.τ := Y.aτ _ hp.1
    have a2 : |Y.a2 (Y.pA (p2 p))| ≤ Y.τ := Y.aτ _ hp.2
    have b1 : |Y.b1 (Y.pB (p1 p))| ≤ Y.ε := Y.bε _ hp.1
    have b2 : |Y.b1 (Y.pB (p2 p))| ≤ Y.ε := Y.bε _ hp.2
    have y1 : |Y.a2 y| ≤ Y.τ := hy.1
    have z1 : |Y.b1 z| ≤ Y.ε := hz.1
    have dt : ∀ {p q : K}, |p| ≤ Y.τ → |q| ≤ Y.ε → 1 - p * q ≠ 0 := fun {p q} h3 h4 => by
      have : |p * q| ≤ Y.τ * Y.ε := by rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) Y.τ0.le
      have := (abs_le.mp this).2
      intro h5; linarith
    have e1 := kl_a (α := Y.fa v (Y.pA (p1 p))) (β := Y.fb v (Y.pB (p1 p))) (dt a1 b1)
    have e2 := kl_b (α := Y.fa v (Y.pA (p1 p))) (β := Y.fb v (Y.pB (p1 p))) (dt a1 b1)
    have e3 := kl_a (α := Y.fa v y) (β := Y.fb v z) (dt y1 z1)
    have e4 := kl_b (α := Y.fa v y) (β := Y.fb v z) (dt y1 z1)
    change Y.fa v (Y.pA (p1 p)) - Lp p - Kp p * Y.a2 (Y.pA (p1 p)) = 0 at e1
    change Y.fb v (Y.pB (p1 p)) - Kp p - Lp p * Y.b1 (Y.pB (p1 p)) = 0 at e2
    change Y.fa v y - La (y, z) - Ka (y, z) * Y.a2 y = 0 at e3
    change Y.fb v z - Ka (y, z) - La (y, z) * Y.b1 z = 0 at e4
    have y2 : |Y.fa v y - Lp p - Kp p * Y.a2 y| ≤ |Y.fa v (Y.pA (p2 p)) - Lp p - Kp p * Y.a2 (Y.pA (p2 p))| := hy.2
    have z2 : |Y.fb v z - Kp p - Lp p * Y.b1 z| ≤ |Y.fb v (Y.pB (p2 p)) - Kp p - Lp p * Y.b1 (Y.pB (p2 p))| := hz.2
    have key := near_pure (u := La (y, z) - Lp p) (w := Ka (y, z) - Kp p) t0 h1.le h2.le Y.τ0 Y.ε0 y1 z1 a1 a2 b1 b2
      (α := Y.fa v (Y.pA (p2 p)) - Lp p - Kp p * Y.a2 (Y.pA (p2 p))) (β := Y.fb v (Y.pB (p2 p)) - Kp p - Lp p * Y.b1 (Y.pB (p2 p)))
      (by rw [show La (y, z) - Lp p + (Ka (y, z) - Kp p) * Y.a2 y = Y.fa v y - Lp p - Kp p * Y.a2 y by linear_combination -e3]; exact y2)
      (by rw [show Ka (y, z) - Kp p + (La (y, z) - Lp p) * Y.b1 z = Y.fb v z - Kp p - Lp p * Y.b1 z by linear_combination -e4]; exact z2)
    have r1 : -(La (y, z) - Lp p + (Ka (y, z) - Kp p) * Y.a2 (Y.pA (p1 p))) = Y.eA v (Ka (y, z)) (La (y, z)) (Y.pA (p1 p)) := by unfold eA; linear_combination -e1
    have r2 : -(Ka (y, z) - Kp p + (La (y, z) - Lp p) * Y.b1 (Y.pB (p1 p))) = Y.eB v (Ka (y, z)) (La (y, z)) (Y.pB (p1 p)) := by unfold eB; linear_combination -e2
    have r3 : Y.fa v (Y.pA (p2 p)) - Lp p - Kp p * Y.a2 (Y.pA (p2 p)) - (La (y, z) - Lp p) - (Ka (y, z) - Kp p) * Y.a2 (Y.pA (p2 p)) = Y.eA v (Ka (y, z)) (La (y, z)) (Y.pA (p2 p)) := by unfold eA; ring
    have r4 : Y.fb v (Y.pB (p2 p)) - Kp p - Lp p * Y.b1 (Y.pB (p2 p)) - (Ka (y, z) - Kp p) - (La (y, z) - Lp p) * Y.b1 (Y.pB (p2 p)) = Y.eB v (Ka (y, z)) (La (y, z)) (Y.pB (p2 p)) := by unfold eB; ring
    simp only [r1, r2, r3, r4] at key
    exact ⟨s_of_max key.1, s_of_max key.2.1, s_of_max key.2.2.1, s_of_max key.2.2.2⟩
  -- every part that is not null meets one of the sets
  have meet : ∀ E ⊆ T, MeasurableSet E → loeb Y.dbl E ≠ 0 → ∃ i, loeb Y.dbl (E ∩ P i) ≠ 0 := fun E hE mE h0 => by
    let W : ∀ n, Type := fun n => P2 n × (Y.A n × Y.B n)
    let F : Set (Pt W) := mp (fun n (q : W n) => q.1) ⁻¹' E ∩ (mp (fun n (q : W n) => (q.1, q.2.1)) ⁻¹' EA ∩ mp (fun n (q : W n) => (q.1, q.2.2)) ⁻¹' EB)
    have mF : MeasurableSet F := (meas_mp _ mE).inter ((meas_mp (fun n (q : W n) => (q.1, q.2.1)) mEA).inter (meas_mp (fun n (q : W n) => (q.1, q.2.2)) mEB))
    have F0 : loeb (prW Y.dbl (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) F ≠ 0 := fun hz => by
      have h1 := ((sl1 Y.dbl (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))).null mF).mp hz
      refine h0 (null_ae (h1.and ((measure_eq_zero_iff_ae_notMem.mp zA).and (measure_eq_zero_iff_ae_notMem.mp zB))) fun p hp ⟨h2, h3, h4⟩ => ?_)
      rw [sl1_at _ _ p mF] at h2
      exact prod_ne (uni Y.Z Y.cA) (uni Y.Z Y.cB) (S := pr p ⁻¹' EA) (T := pr p ⁻¹' EB) (fun h => h3 ⟨hE hp, h⟩) (fun h => h4 ⟨hE hp, h⟩) (meas_pr1 p mF) (fun y hy z hz => ⟨hp, hy, hz⟩) h2
    obtain ⟨i, hi⟩ : ∃ i : Pt fun n => Y.A n × Y.B n, loeb Y.dbl ((fun p => pr p i) ⁻¹' F) ≠ 0 := by
      by_contra hc; push Not at hc
      exact F0 (((sl2 Y.dbl (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))).null mF).mpr (ae_of_all _ fun i => by rw [sl2_at _ _ i mF]; exact hc i))
    refine ⟨(fun n => (i n).1, fun n => (i n).2), fun hz => hi (measure_mono_null (t := E ∩ P (fun n => (i n).1, fun n => (i n).2)) (fun p hp => ⟨hp.1, ?_⟩) hz)⟩
    exact good p (hE hp.1) _ hp.2.1 _ hp.2.2
  choose J hJ using fun n : ℕ => exhaust mT P mP meet (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let I : Set (Pt Y.A × Pt Y.B) := ⋃ n, (J n : Set _)
  have cI : I.Countable := Set.countable_iUnion fun n => (J n).countable_toSet
  have cov : loeb Y.dbl (T \ ⋃ i ∈ I, P i) = 0 := by
    have : (loeb Y.dbl).real (T \ ⋃ i ∈ I, P i) ≤ 0 := by
      refine ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n => (measureReal_mono ?_).trans (hJ n)
      exact Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Set.subset_iUnion (fun n => (J n : Set (Pt Y.A × Pt Y.B))) n))
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm this measureReal_nonneg)
  have mR : MeasurableSet (T \ ⋃ i ∈ I, P i) := mT.diff (MeasurableSet.biUnion cI fun i _ => mP i)
  refine ⟨Ka '' I ∪ La '' I, (cI.image _).union (cI.image _), ?_⟩
  filter_upwards [(Y.sdbl.null mR).mp cov] with x h1
  rw [sdbl_at] at h1
  filter_upwards [((sl1 _ _).null mR).mp h1, Y.kx_at x] with m h2 h3
  rw [sl1_at _ _ m mR] at h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with m' h4 g g'
  have h5 : pr m m' ∈ ⋃ i ∈ I, P i := by by_contra hc; exact h4 ⟨⟨g, g'⟩, hc⟩
  obtain ⟨i, hi, h6⟩ := Set.mem_iUnion₂.mp h5
  refine ⟨_, Or.inl ⟨i, hi, rfl⟩, _, Or.inr ⟨i, hi, rfl⟩, ?_⟩
  have e : Y.t (Y.pX m) = Y.t x := h3.ev (Y.ix _)
  have h6 : Y.Nr v (Y.pX m) (Ka i) (La i) m m' := h6
  unfold Nr at h6 ⊢; rw [e] at h6; exact h6
end Two
end Shapes.Loeb
