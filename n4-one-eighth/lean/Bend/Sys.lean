import Bend.Fib

/-!
# The setting of P1080 in the limit; the sign rule for planes that depend on a corner (this replaces (Sg) and Lemma R)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- shapes with families of members, in the sum form, `n = 0, 1, 2, …` -/
structure Sys where
  Z : Size
  A : ℕ → Type
  B : ℕ → Type
  X : ℕ → Type
  M : ℕ → Type
  [fA : ∀ n, Fintype (A n)]
  [fB : ∀ n, Fintype (B n)]
  [fX : ∀ n, Fintype (X n)]
  [fM : ∀ n, Fintype (M n)]
  [nA : ∀ n, Nonempty (A n)]
  [nB : ∀ n, Nonempty (B n)]
  [nX : ∀ n, Nonempty (X n)]
  [nM : ∀ n, Nonempty (M n)]
  cA : ∀ n, Fintype.card (A n) ≤ Z.N n
  cB : ∀ n, Fintype.card (B n) ≤ Z.N n
  cX : ∀ n, Fintype.card (X n) ≤ Z.N n
  a : ∀ n, M n → A n
  b : ∀ n, M n → B n
  x : ∀ n, M n → X n
  ab : ∀ n m m', a n m = a n m' → b n m = b n m' → m = m'
  ax : ∀ n m m', a n m = a n m' → x n m = x n m' → m = m'
  bx : ∀ n m m', b n m = b n m' → x n m = x n m' → m = m'
  pa : ∀ n, A n → Fin 4 → ℝ
  pb : ∀ n, B n → Fin 4 → ℝ
  px : ∀ n, X n → Fin 4 → ℝ
  pa3 : ∀ n i, 0 < pa n i 3
  pb3 : ∀ n i, 0 < pb n i 3
  px3 : ∀ n i, 0 < px n i 3
  /-- planes of one pencil that depend on `b` do not separate hub and crossing point, up to few members -/
  penb : ∀ (f g : ∀ _ : ℕ, Fin 4 → ℝ) (τ : ∀ n, B n → ℝ) (S : ∀ n, Finset (M n)),
    (∀ n, ∀ m ∈ S n, 0 < ∑ i, g n i * px n (x n m) i ∧ 0 < ∑ i, g n i * (pa n (a n m) i + pb n (b n m) i) ∧
      (((∑ i, f n i * px n (x n m) i) / (∑ i, g n i * px n (x n m) i) < τ n (b n m) ∧
        τ n (b n m) < (∑ i, f n i * (pa n (a n m) i + pb n (b n m) i)) / ∑ i, g n i * (pa n (a n m) i + pb n (b n m) i)) ∨
       ((∑ i, f n i * (pa n (a n m) i + pb n (b n m) i)) / (∑ i, g n i * (pa n (a n m) i + pb n (b n m) i)) < τ n (b n m) ∧
        τ n (b n m) < (∑ i, f n i * px n (x n m) i) / ∑ i, g n i * px n (x n m) i))) →
    Tendsto (fun n => (#(S n) : ℝ) / (Z.N n * Z.N n)) U (𝓝 0)
  /-- the same with `a` -/
  pena : ∀ (f g : ∀ _ : ℕ, Fin 4 → ℝ) (τ : ∀ n, A n → ℝ) (S : ∀ n, Finset (M n)),
    (∀ n, ∀ m ∈ S n, 0 < ∑ i, g n i * px n (x n m) i ∧ 0 < ∑ i, g n i * (pa n (a n m) i + pb n (b n m) i) ∧
      (((∑ i, f n i * px n (x n m) i) / (∑ i, g n i * px n (x n m) i) < τ n (a n m) ∧
        τ n (a n m) < (∑ i, f n i * (pa n (a n m) i + pb n (b n m) i)) / ∑ i, g n i * (pa n (a n m) i + pb n (b n m) i)) ∨
       ((∑ i, f n i * (pa n (a n m) i + pb n (b n m) i)) / (∑ i, g n i * (pa n (a n m) i + pb n (b n m) i)) < τ n (a n m) ∧
        τ n (a n m) < (∑ i, f n i * px n (x n m) i) / ∑ i, g n i * px n (x n m) i))) →
    Tendsto (fun n => (#(S n) : ℝ) / (Z.N n * Z.N n)) U (𝓝 0)
  /-- three different hubs are not on a line -/
  gen : ∀ n (i j k : M n), x n i ≠ x n j → x n i ≠ x n k → x n j ≠ x n k → LinearIndependent ℝ ![px n (x n i), px n (x n j), px n (x n k)]

namespace Sys
variable (Y : Sys)
attribute [instance] fA fB fX fM nA nB nX nM

/-- exchange of the `a` and the `b` -/
def swap : Sys := { Y with
  A := Y.B, B := Y.A, fA := Y.fB, fB := Y.fA, nA := Y.nB, nB := Y.nA, cA := Y.cB, cB := Y.cA, a := Y.b, b := Y.a
  ab := fun n m m' h1 h2 => Y.ab n m m' h2 h1, ax := Y.bx, bx := Y.ax, pa := Y.pb, pb := Y.pa, pa3 := Y.pb3, pb3 := Y.pa3
  penb := fun f g τ S h => Y.pena f g τ S fun n m hm => by have := h n m hm; simpa only [add_comm (Y.pb n _ _)] using this
  pena := fun f g τ S h => Y.penb f g τ S fun n m hm => by have := h n m hm; simpa only [add_comm (Y.pb n _ _)] using this }

lemma cM (n : ℕ) : Fintype.card (Y.M n) ≤ Y.Z.N n * Y.Z.N n := card_M Y.Z Y.cA Y.cB Y.ab n
noncomputable def mA := loeb (uni Y.Z Y.cA)
noncomputable def mB := loeb (uni Y.Z Y.cB)
noncomputable def mX := loeb (uni Y.Z Y.cX)
/-- the measure on the members (weight `1/N²`) -/
noncomputable def mM := loeb (uniM Y.Z Y.cM)
instance : IsFiniteMeasure Y.mA := by unfold mA; infer_instance
instance : IsFiniteMeasure Y.mB := by unfold mB; infer_instance
instance : IsFiniteMeasure Y.mX := by unfold mX; infer_instance
instance : IsFiniteMeasure Y.mM := by unfold mM; infer_instance
def pA (m : Pt Y.M) : Pt Y.A := mp Y.a m
def pB (m : Pt Y.M) : Pt Y.B := mp Y.b m
def pX (m : Pt Y.M) : Pt Y.X := mp Y.x m

/-- value of the form `v` at the points `a^`, `b^`, `x^`, `s` -/
noncomputable def vA (v : Fin 4 → K) (i : Pt Y.A) : K := ∑ j, v j * ev (fun n i => Y.pa n i j) i
noncomputable def vB (v : Fin 4 → K) (i : Pt Y.B) : K := ∑ j, v j * ev (fun n i => Y.pb n i j) i
noncomputable def vX (v : Fin 4 → K) (i : Pt Y.X) : K := ∑ j, v j * ev (fun n i => Y.px n i j) i
noncomputable def vS (v : Fin 4 → K) (m : Pt Y.M) : K := Y.vA v (Y.pA m) + Y.vB v (Y.pB m)

lemma iA (v) : Int (Y.vA v) := Int.sum _ fun j _ => (Int.const _).mul ⟨_, fun _ => rfl⟩
lemma iB (v) : Int (Y.vB v) := Int.sum _ fun j _ => (Int.const _).mul ⟨_, fun _ => rfl⟩
lemma iX (v) : Int (Y.vX v) := Int.sum _ fun j _ => (Int.const _).mul ⟨_, fun _ => rfl⟩
lemma iXm (v) : Int fun m => Y.vX v (Y.pX m) := (Y.iX v).comp Y.x
lemma iS (v) : Int (Y.vS v) := ((Y.iA v).comp Y.a).add ((Y.iB v).comp Y.b)

lemma vX_sub (v w : Fin 4 → K) (c : K) (i) : Y.vX (v - c • w) i = Y.vX v i - c * Y.vX w i := by
  simp only [vX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
lemma vA_sub (v w : Fin 4 → K) (c : K) (i) : Y.vA (v - c • w) i = Y.vA v i - c * Y.vA w i := by
  simp only [vA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
lemma vB_sub (v w : Fin 4 → K) (c : K) (i) : Y.vB (v - c • w) i = Y.vB v i - c * Y.vB w i := by
  simp only [vB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
lemma vS_sub (v w : Fin 4 → K) (c : K) (i) : Y.vS (v - c • w) i = Y.vS v i - c * Y.vS w i := by
  simp only [vS, vA_sub, vB_sub]; ring
lemma vX_neg (v : Fin 4 → K) (i) : Y.vX (-v) i = - Y.vX v i := by simp [vX]
lemma vS_neg (v : Fin 4 → K) (i) : Y.vS (-v) i = - Y.vS v i := by simp only [vS, vA, vB, Pi.neg_apply, neg_mul, sum_neg_distrib]; ring

/-- representatives -/
lemma rep (v : Fin 4 → K) : ∃ f : ℕ → Fin 4 → ℝ, (∀ i, Y.vX v i = ev (fun n i => ∑ j, f n j * Y.px n i j) i) ∧
    ∀ m, Y.vS v m = ev (fun n m => ∑ j, f n j * (Y.pa n (Y.a n m) j + Y.pb n (Y.b n m) j)) m := by
  have : ∀ c : K, ∃ f : ℕ → ℝ, ((f : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = c := fun c => by
    induction c using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose f hf using fun j => this (v j)
  refine ⟨fun n j => f j n, fun i => ?_, fun m => ?_⟩
  · simp only [vX, Fin.sum_univ_four, ← hf]; rfl
  · simp only [vS, vA, vB, Fin.sum_univ_four, ← hf]
    have : ∀ a b c d a' b' c' d' p q r t : K, (p * a + q * b + r * c + t * d) + (p * a' + q * b' + r * c' + t * d') = p * (a + a') + q * (b + b') + r * (c + c') + t * (d + d') := by intros; ring
    exact (this _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

lemma null_of (S : ∀ n, Finset (Y.M n)) (h : Tendsto (fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 0)) : Y.mM (int fun n => (S n : Set (Y.M n))) = 0 := by
  classical
  unfold mM
  rw [loeb_int, ENNReal.ofReal_eq_zero]
  refine (ulim_eq (h.congr fun n => ?_)).le
  simp only [cnt, uniM, mem_coe]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_mem_eq_inter, univ_inter]

/-- **the sign rule** -/
theorem sgn (v : Fin 4 → K) : ∀ᵐ m ∂Y.mM, 0 < Y.vX v (Y.pX m) → 0 < Y.vS v m := by
  classical
  obtain ⟨f, h1, h2⟩ := Y.rep v
  let l : Fin 4 → ℝ := ![0, 0, 0, 1]
  have lx : ∀ n i, ∑ j, l j * Y.px n i j = Y.px n i 3 := fun n i => by simp [l, Fin.sum_univ_four]
  have ls : ∀ n m, ∑ j, l j * (Y.pa n (Y.a n m) j + Y.pb n (Y.b n m) j) = Y.pa n (Y.a n m) 3 + Y.pb n (Y.b n m) 3 := fun n m => by simp [l, Fin.sum_univ_four]
  let fx : ∀ n, Y.X n → ℝ := fun n i => ∑ j, f n j * Y.px n i j
  let fs : ∀ n, Y.M n → ℝ := fun n m => ∑ j, f n j * (Y.pa n (Y.a n m) j + Y.pb n (Y.b n m) j)
  have ex : ∀ n, ∃ e > 0, ∀ i, 0 < fx n i → e < fx n i / Y.px n i 3 := fun n => by
    by_cases h : (univ.filter fun i => 0 < fx n i).Nonempty
    · obtain ⟨i0, h1, h2⟩ := exists_min_image _ (fun i => fx n i / Y.px n i 3) h
      have p := div_pos (mem_filter.mp h1).2 (Y.px3 n i0)
      exact ⟨fx n i0 / Y.px n i0 3 / 2, half_pos p, fun i hi => (half_lt_self p).trans_le (h2 i (mem_filter.mpr ⟨mem_univ _, hi⟩))⟩
    · exact ⟨1, one_pos, fun i hi => absurd ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ h⟩
  choose e e0 he using ex
  let S : ∀ n, Finset (Y.M n) := fun n => univ.filter fun m => 0 < fx n (Y.x n m) ∧ fs n m ≤ 0
  have := Y.null_of S (Y.penb f (fun _ => l) (fun n _ => e n) S fun n m hm => by
    obtain ⟨_, h3, h4⟩ := mem_filter.mp hm
    rw [lx, ls]
    have p : 0 < Y.pa n (Y.a n m) 3 + Y.pb n (Y.b n m) 3 := add_pos (Y.pa3 n _) (Y.pb3 n _)
    exact ⟨Y.px3 n _, p, Or.inr ⟨(div_nonpos_of_nonpos_of_nonneg h4 p.le).trans_lt (e0 n), he n _ h3⟩⟩)
  rw [ae_iff]
  refine measure_mono_null (fun m hm => ?_) this
  simp only [Set.mem_setOf_eq, Classical.not_imp, not_lt] at hm
  obtain ⟨h3, h4⟩ := hm
  rw [h1] at h3; rw [h2] at h4
  have h3 : ∀ᶠ n in (U : Filter ℕ), 0 < fx n (Y.x n (m n)) := Germ.coe_lt.mp h3
  have h4 : ∀ᶠ n in (U : Filter ℕ), fs n (m n) ≤ 0 := Germ.coe_le.mp h4
  filter_upwards [h3, h4] with n h5 h6
  exact mem_filter.mpr ⟨mem_univ _, h5, h6⟩

lemma sgn' (v : Fin 4 → K) : ∀ᵐ m ∂Y.mM, (0 < Y.vX v (Y.pX m) → 0 < Y.vS v m) ∧ (Y.vX v (Y.pX m) < 0 → Y.vS v m < 0) := by
  filter_upwards [Y.sgn v, Y.sgn (-v)] with m h1 h2
  refine ⟨h1, fun h => ?_⟩
  rw [vX_neg, vS_neg] at h2; have := h2 (by linarith); linarith

/-- **planes that depend on `b`** -/
theorem pen (u w : Fin 4 → K) {τ : Pt Y.B → K} (hτ : Int τ) : ∀ᵐ m ∂Y.mM, Y.vX w (Y.pX m) ≠ 0 → Y.vS w m ≠ 0 ∧
    (Y.vS u m / Y.vS w m < τ (Y.pB m) → Y.vX u (Y.pX m) / Y.vX w (Y.pX m) ≤ τ (Y.pB m)) ∧
    (τ (Y.pB m) < Y.vS u m / Y.vS w m → τ (Y.pB m) ≤ Y.vX u (Y.pX m) / Y.vX w (Y.pX m)) := by
  classical
  obtain ⟨t, ht⟩ := hτ
  have key : ∀ u w : Fin 4 → K, ∀ᵐ m ∂Y.mM, 0 < Y.vX w (Y.pX m) → 0 < Y.vS w m →
      (Y.vS u m / Y.vS w m < τ (Y.pB m) → Y.vX u (Y.pX m) / Y.vX w (Y.pX m) ≤ τ (Y.pB m)) ∧
      (τ (Y.pB m) < Y.vS u m / Y.vS w m → τ (Y.pB m) ≤ Y.vX u (Y.pX m) / Y.vX w (Y.pX m)) := fun u w => by
    obtain ⟨f, f1, f2⟩ := Y.rep u
    obtain ⟨g, g1, g2⟩ := Y.rep w
    let S : ∀ n, Finset (Y.M n) := fun n => univ.filter fun m => 0 < ∑ i, g n i * Y.px n (Y.x n m) i ∧ 0 < ∑ i, g n i * (Y.pa n (Y.a n m) i + Y.pb n (Y.b n m) i) ∧
      (((∑ i, f n i * Y.px n (Y.x n m) i) / (∑ i, g n i * Y.px n (Y.x n m) i) < t n (Y.b n m) ∧
        t n (Y.b n m) < (∑ i, f n i * (Y.pa n (Y.a n m) i + Y.pb n (Y.b n m) i)) / ∑ i, g n i * (Y.pa n (Y.a n m) i + Y.pb n (Y.b n m) i)) ∨
       ((∑ i, f n i * (Y.pa n (Y.a n m) i + Y.pb n (Y.b n m) i)) / (∑ i, g n i * (Y.pa n (Y.a n m) i + Y.pb n (Y.b n m) i)) < t n (Y.b n m) ∧
        t n (Y.b n m) < (∑ i, f n i * Y.px n (Y.x n m) i) / ∑ i, g n i * Y.px n (Y.x n m) i))
    have := Y.null_of S (Y.penb f g t S fun n m hm => (mem_filter.mp hm).2)
    have ae : ∀ᵐ m ∂Y.mM, m ∉ int fun n => (S n : Set (Y.M n)) := measure_eq_zero_iff_ae_notMem.mp this
    filter_upwards [ae] with m hm p1 p2
    rw [ht]
    rw [g1] at p1; rw [g2] at p2
    constructor
    · intro h
      by_contra hh
      rw [not_le] at hh
      rw [f2, g2] at h; rw [f1, g1] at hh
      have p1 := Germ.coe_lt.mp p1; have p2 := Germ.coe_lt.mp p2; have h := Germ.coe_lt.mp h; have hh := Germ.coe_lt.mp hh
      refine hm ?_
      filter_upwards [p1, p2, h, hh] with n q1 q2 q3 q4
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q1, q2, Or.inr ⟨q3, q4⟩⟩)
    · intro h
      by_contra hh
      rw [not_le] at hh
      rw [f2, g2] at h; rw [f1, g1] at hh
      have p1 := Germ.coe_lt.mp p1; have p2 := Germ.coe_lt.mp p2; have h := Germ.coe_lt.mp h; have hh := Germ.coe_lt.mp hh
      refine hm ?_
      filter_upwards [p1, p2, h, hh] with n q1 q2 q3 q4
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q1, q2, Or.inl ⟨q4, q3⟩⟩)
  filter_upwards [key u w, key (-u) (-w), Y.sgn' w] with m h1 h2 h3 h4
  rcases lt_or_gt_of_ne h4 with h | h
  · have h5 := h3.2 h
    refine ⟨h5.ne, ?_⟩
    simp only [vX_neg, vS_neg, neg_div_neg_eq] at h2
    exact h2 (by linarith) (by linarith)
  · exact ⟨(h3.1 h).ne', h1 h (h3.1 h)⟩

/-- how far the ratios at the hub and at the crossing point can differ -/
structure Near (rs rx t : K) : Prop where
  lt : ∀ q : ℚ, rs < q * t → rx ≤ q * t
  gt : ∀ q : ℚ, (q : K) * t < rs → (q : K) * t ≤ rx

lemma Near.ap {rs rx t : K} (h : Near rs rx t) (h1 : ap rs t) : ap rx t := by
  rw [ap_iff] at h1 ⊢
  intro k
  have t0 : 0 < |t| := by have := h1 0; simpa using this
  have h2 := h1 (k + 1)
  push_cast at h2
  have k1 : (0 : K) < (k : K) + 1 := by positivity
  let q1 : ℚ := 1 + 1 / ((k : ℚ) + 1)
  let q2 : ℚ := 1 - 1 / ((k : ℚ) + 1)
  have c1 : ((q1 : ℚ) : K) = 1 + 1 / ((k : K) + 1) := by simp [q1]
  have c2 : ((q2 : ℚ) : K) = 1 - 1 / ((k : K) + 1) := by simp [q2]
  have d : |rs - t| < |t| / ((k : K) + 1) := by rw [lt_div_iff₀ k1]; linarith
  have key : |rx - t| ≤ |t| / ((k : K) + 1) := by
    obtain ⟨d1, d2⟩ := abs_lt.mp d
    rcases lt_or_gt_of_ne (abs_pos.mp t0) with hn | hp
    · rw [abs_of_neg hn] at d1 d2 ⊢
      have a1 := h.lt q2 (by rw [c2]; have : (1 - 1 / ((k : K) + 1)) * t = t + -t / ((k : K) + 1) := by ring
                             rw [this]; linarith)
      have a2 := h.gt q1 (by rw [c1]; have : (1 + 1 / ((k : K) + 1)) * t = t - -t / ((k : K) + 1) := by ring
                             rw [this]; linarith)
      rw [c2, show (1 - 1 / ((k : K) + 1)) * t = t + -t / ((k : K) + 1) by ring] at a1
      rw [c1, show (1 + 1 / ((k : K) + 1)) * t = t - -t / ((k : K) + 1) by ring] at a2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hp] at d1 d2 ⊢
      have a1 := h.lt q1 (by rw [c1]; have : (1 + 1 / ((k : K) + 1)) * t = t + t / ((k : K) + 1) := by ring
                             rw [this]; linarith)
      have a2 := h.gt q2 (by rw [c2]; have : (1 - 1 / ((k : K) + 1)) * t = t - t / ((k : K) + 1) := by ring
                             rw [this]; linarith)
      rw [c1, show (1 + 1 / ((k : K) + 1)) * t = t + t / ((k : K) + 1) by ring] at a1
      rw [c2, show (1 - 1 / ((k : K) + 1)) * t = t - t / ((k : K) + 1) by ring] at a2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have k0 : (0 : K) ≤ k := by positivity
  calc (k : K) * |rx - t| ≤ k * (|t| / ((k : K) + 1)) := mul_le_mul_of_nonneg_left key k0
    _ = |t| * (k / ((k : K) + 1)) := by ring
    _ < |t| * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one k1]; linarith) t0
    _ = _ := mul_one _

/-- small against `t` at the crossing point: small at the hub -/
lemma Near.small {rs rx t : K} (h : Near rs rx t) (h1 : s t < s rs) : s t < s rx := by
  rw [s_lt] at h1 ⊢
  intro k
  have t0 : 0 < |t| := by have := h1 0; simpa using this
  have k1 : (0 : K) < (k : K) + 1 := by positivity
  have h2 := h1 (k + 1)
  push_cast at h2
  let q1 : ℚ := 1 / ((k : ℚ) + 1)
  have c1 : ((q1 : ℚ) : K) = 1 / ((k : K) + 1) := by simp [q1]
  have c2 : ((-q1 : ℚ) : K) = - (1 / ((k : K) + 1)) := by push_cast; rw [c1]
  have d : |rs| < |t| / ((k : K) + 1) := by rw [lt_div_iff₀ k1]; linarith
  have key : |rx| ≤ |t| / ((k : K) + 1) := by
    obtain ⟨d1, d2⟩ := abs_lt.mp d
    rcases lt_or_gt_of_ne (abs_pos.mp t0) with hn | hp
    · rw [abs_of_neg hn] at d1 d2 ⊢
      have e1 : -(1 / ((k : K) + 1)) * t = -t / ((k : K) + 1) := by ring
      have e2 : 1 / ((k : K) + 1) * t = -(-t / ((k : K) + 1)) := by ring
      have a1 := h.lt (-q1) (by rw [c2, e1]; exact d2)
      have a2 := h.gt q1 (by rw [c1, e2]; exact d1)
      rw [c2, e1] at a1; rw [c1, e2] at a2
      exact abs_le.mpr ⟨a2, a1⟩
    · rw [abs_of_pos hp] at d1 d2 ⊢
      have e1 : (1 / ((k : K) + 1)) * t = t / ((k : K) + 1) := by ring
      have e2 : -(1 / ((k : K) + 1)) * t = -(t / ((k : K) + 1)) := by ring
      have a1 := h.lt q1 (by rw [c1, e1]; exact d2)
      have a2 := h.gt (-q1) (by rw [c2, e2]; exact d1)
      rw [c1, e1] at a1; rw [c2, e2] at a2
      exact abs_le.mpr ⟨a2, a1⟩
  have k0 : (0 : K) ≤ k := by positivity
  calc (k : K) * |rx| ≤ k * (|t| / ((k : K) + 1)) := mul_le_mul_of_nonneg_left key k0
    _ = |t| * (k / ((k : K) + 1)) := by ring
    _ < |t| * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one k1]; linarith) t0
    _ = _ := mul_one _

/-- at least of the size of `t` at the crossing point: the same at the hub -/
lemma Near.big {rs rx t : K} (h : Near rs rx t) (t0 : t ≠ 0) (h1 : s rs ≤ s t) : s rx ≤ s t := by
  rw [← not_lt, s_lt] at h1
  push Not at h1
  obtain ⟨k, hk⟩ := h1
  have tp : 0 < |t| := abs_pos.mpr t0
  have k1 : (0 : K) < (k : K) + 1 := by positivity
  rw [← not_lt, s_lt]
  push Not
  refine ⟨k + 1, ?_⟩
  push_cast
  let q1 : ℚ := 1 / ((k : ℚ) + 1)
  have c1 : ((q1 : ℚ) : K) = 1 / ((k : K) + 1) := by simp [q1]
  have c2 : ((-q1 : ℚ) : K) = - (1 / ((k : K) + 1)) := by push_cast; rw [c1]
  have r0 : 0 < |rs| := by
    by_contra hh
    have : |rs| = 0 := le_antisymm (not_lt.mp hh) (abs_nonneg _)
    rw [this, mul_zero] at hk; exact absurd tp (not_lt.mpr hk)
  have d : |t| / ((k : K) + 1) < |rs| := by rw [div_lt_iff₀ k1]; linarith
  have key : |t| / ((k : K) + 1) ≤ |rx| := by
    rcases lt_or_gt_of_ne (abs_pos.mp r0) with r1 | r1 <;> rcases lt_or_gt_of_ne t0 with hn | hp
    · rw [abs_of_neg r1, abs_of_neg hn] at d; rw [abs_of_neg hn]
      have e2 : 1 / ((k : K) + 1) * t = -(-t / ((k : K) + 1)) := by ring
      have a2 := h.lt q1 (by rw [c1, e2]; linarith)
      rw [c1, e2] at a2; exact (by linarith : -t / ((k : K) + 1) ≤ -rx).trans (neg_le_abs _)
    · rw [abs_of_neg r1, abs_of_pos hp] at d; rw [abs_of_pos hp]
      have e2 : -(1 / ((k : K) + 1)) * t = -(t / ((k : K) + 1)) := by ring
      have a2 := h.lt (-q1) (by rw [c2, e2]; linarith)
      rw [c2, e2] at a2; exact (by linarith : t / ((k : K) + 1) ≤ -rx).trans (neg_le_abs _)
    · rw [abs_of_pos r1, abs_of_neg hn] at d; rw [abs_of_neg hn]
      have e2 : -(1 / ((k : K) + 1)) * t = -t / ((k : K) + 1) := by ring
      have a2 := h.gt (-q1) (by rw [c2, e2]; linarith)
      rw [c2, e2] at a2; exact a2.trans (le_abs_self _)
    · rw [abs_of_pos r1, abs_of_pos hp] at d; rw [abs_of_pos hp]
      have e2 : (1 / ((k : K) + 1)) * t = t / ((k : K) + 1) := by ring
      have a2 := h.gt q1 (by rw [c1, e2]; linarith)
      rw [c1, e2] at a2; exact a2.trans (le_abs_self _)
  rw [div_le_iff₀ k1] at key; linarith

/-- the ratio at the hub is near the ratio at the crossing point, against every function of `b` -/
theorem near (u w : Fin 4 → K) {τ : Pt Y.B → K} (hτ : Int τ) : ∀ᵐ m ∂Y.mM, Y.vX w (Y.pX m) ≠ 0 → Y.vS w m ≠ 0 ∧
    Near (Y.vS u m / Y.vS w m) (Y.vX u (Y.pX m) / Y.vX w (Y.pX m)) (τ (Y.pB m)) := by
  have h : ∀ q : ℚ, _ := fun q => Y.pen u w (τ := fun b => (q : K) * τ b) ((Int.const _).mul hτ)
  filter_upwards [ae_all_iff.mpr h] with m hm hw
  exact ⟨(hm 0 hw).1, fun q => (hm q hw).2.1, fun q => (hm q hw).2.2⟩

/-- the same for functions of `a` -/
theorem near_a (u w : Fin 4 → K) {τ : Pt Y.A → K} (hτ : Int τ) : ∀ᵐ m ∂Y.mM, Y.vX w (Y.pX m) ≠ 0 → Y.vS w m ≠ 0 ∧
    Near (Y.vS u m / Y.vS w m) (Y.vX u (Y.pX m) / Y.vX w (Y.pX m)) (τ (Y.pA m)) := by
  have h := Y.swap.near u w (τ := τ) hτ
  have e : ∀ v m, Y.swap.vS v m = Y.vS v m := fun v m => add_comm _ _
  simp only [e] at h
  exact h
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.near_a
