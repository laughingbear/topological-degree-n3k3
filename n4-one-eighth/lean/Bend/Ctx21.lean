import Bend.Hub
import Bend.Beta1

/-!
# P1082: the limit of a sequence of configurations with vectors of `ℝ^5` (groups `0 = a`, `1 = b`, `2 = hubs`)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- scalar product of five numbers -/
def dot (v w : Fin 5 → ℝ) : ℝ := ∑ l, v l * w l
/-- the square of the area of the parallelogram -/
def gram (v w : Fin 5 → ℝ) : ℝ := dot v v * dot w w - dot v w ^ 2

/-- configurations with families of members, `n = 0, 1, 2, …`, and what is used of them -/
structure Ctx where
  Z : Size
  P : Fin 3 → ℕ → Type
  M : ℕ → Type
  [fP : ∀ i n, Fintype (P i n)]
  [nP : ∀ i n, Nonempty (P i n)]
  [fM : ∀ n, Fintype (M n)]
  [nM : ∀ n, Nonempty (M n)]
  cP : ∀ i n, Fintype.card (P i n) ≤ Z.N n
  φ : ∀ i n, M n → P i n
  inj : ∀ i j, i ≠ j → ∀ n m m', φ i n m = φ i n m' → φ j n m = φ j n m' → m = m'
  pt : ∀ i n, P i n → Fin 5 → ℝ
  bd : ∀ i n y l, |pt i n y l| ≤ 1
  /-- **(Cut)** -/
  cut : ∀ (v : ℕ → Fin 5 → ℝ) (S : ∀ n, Finset (M n)), (∀ n, ∀ m ∈ S n, 0 < dot (v n) (pt 0 n (φ 0 n m)) ∧ 0 < dot (v n) (pt 1 n (φ 1 n m)) ∧ dot (v n) (pt 2 n (φ 2 n m)) < 0) →
    Tendsto (fun n => (#(S n) : ℝ) / (Z.N n * Z.N n)) U (𝓝 0)
  /-- **(Q)** -/
  qq : ∀ c : ℝ, 0 < c → ∃ del : ℝ, 0 < del ∧ ∀ s r0 : ℝ, 0 < s → 0 < r0 → ∀ᶠ n in (U : Filter ℕ), ∀ (g : Matrix (Fin 5) (Fin 5) ℝ), g.det ≠ 0 → ∀ S : Finset (M n),
    c * (Z.N n * Z.N n) ≤ #S → (∀ m ∈ S, (∀ i l, |g.mulVec (pt i n (φ i n m)) l| ≤ 1 / s) ∧ ∀ i j, i ≠ j → s ≤ gram (g.mulVec (pt i n (φ i n m))) (g.mulVec (pt j n (φ j n m)))) →
    ∃ w : Fin 5 → ℝ, w 4 = 0 ∧ dot w w = 1 ∧ ∃ G ⊆ S, del * (Z.N n * Z.N n) ≤ #G ∧ ∀ m ∈ G, ∀ i, |dot w (g.mulVec (pt i n (φ i n m)))| ≤ r0
  /-- few members in a 3-dimensional subspace -/
  pl : ∀ n (v1 v2 : Fin 5 → ℝ), LinearIndependent ℝ ![v1, v2] → ∀ S : Finset (M n), (∀ m ∈ S, ∀ i, dot v1 (pt i n (φ i n m)) = 0 ∧ dot v2 (pt i n (φ i n m)) = 0) → #S ≤ 2 * Z.N n

namespace Ctx
variable (Y : Ctx)
attribute [instance] fP nP fM nM

lemma cM (n : ℕ) : Fintype.card (Y.M n) ≤ Y.Z.N n * Y.Z.N n := card_M Y.Z (Y.cP 0) (Y.cP 1) (Y.inj 0 1 (by decide)) n
/-- measure on a group, and on the members -/
noncomputable def mu (i : Fin 3) := loeb (uni Y.Z (Y.cP i))
noncomputable def mM := loeb (uniM Y.Z Y.cM)
instance (i) : IsFiniteMeasure (Y.mu i) := by unfold mu; infer_instance
instance : IsFiniteMeasure Y.mM := by unfold mM; infer_instance
/-- corner of a member -/
def pi (i : Fin 3) (m : Pt Y.M) : Pt (Y.P i) := mp (Y.φ i) m
lemma mpi (i) : Measurable (Y.pi i) := meas_mp _

lemma ne1 (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
/-- the members at a corner -/
noncomputable def sl (i : Fin 3) (y : Pt (Y.P i)) : Measure (Pt Y.M) := loeb ((fib Y.Z (Y.φ i) (Y.φ (i + 1)) (Y.cP i) (Y.cP (i + 1)) (Y.inj i (i + 1) (ne1 i)) Y.cM).at y)

/-- corners that are used -/
def used (G : Set (Pt Y.M)) (i : Fin 3) : Set (Pt (Y.P i)) := {y | Y.sl i y G ≠ 0}
lemma mused {G : Set (Pt Y.M)} (hG : MeasurableSet G) (i) : MeasurableSet (Y.used G i) := (((fib Y.Z (Y.φ i) (Y.φ (i + 1)) (Y.cP i) (Y.cP (i + 1)) (Y.inj i (i + 1) (ne1 i)) Y.cM).fub hG).1 (measurableSet_singleton 0)).compl
lemma used_ae {G : Set (Pt Y.M)} (hG : MeasurableSet G) (i) : ∀ᵐ m ∂Y.mM, m ∈ G → Y.pi i m ∈ Y.used G i := fib_pos Y.Z (Y.cP i) (Y.cP (i + 1)) (Y.inj i (i + 1) (ne1 i)) Y.cM hG
lemma used_ex {G : Set (Pt Y.M)} {i} {y : Pt (Y.P i)} (h : y ∈ Y.used G i) : ∃ m ∈ G, eqv (Y.pi i m) y := by
  by_contra hc; push Not at hc
  exact h (null_ae (fib_supp Y.Z (Y.cP i) (Y.cP (i + 1)) (Y.inj i (i + 1) (ne1 i)) Y.cM y) fun m hm h' => hc m hm h')
lemma used_pos {G : Set (Pt Y.M)} (hG : MeasurableSet G) {i} {S : Set (Pt (Y.P i))} (hS : MeasurableSet S) (h : S ⊆ Y.used G i) (h0 : Y.mu i S ≠ 0) : Y.mM (G ∩ Y.pi i ⁻¹' S) ≠ 0 :=
  pos_slice Y.Z (Y.cP i) (Y.cP (i + 1)) (Y.inj i (i + 1) (ne1 i)) Y.cM hG hS h0 fun a ha => h ha

/-- **a box has at most as many members as pairs of corners** -/
lemma rect {i j : Fin 3} (hij : i ≠ j) {S : Set (Pt (Y.P i))} {T : Set (Pt (Y.P j))} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Y.mM (Y.pi i ⁻¹' S ∩ Y.pi j ⁻¹' T) ≤ Y.mu i S * Y.mu j T := by
  classical
  let H := fib Y.Z (Y.φ i) (Y.φ j) (Y.cP i) (Y.cP j) (Y.inj i j hij) Y.cM
  have mE : MeasurableSet (Y.pi i ⁻¹' S ∩ Y.pi j ⁻¹' T) := (Y.mpi i hS).inter (Y.mpi j hT)
  unfold mM
  rw [← (H.fub mE).2]
  calc _ ≤ ∫⁻ a, S.indicator (fun _ => Y.mu j T) a ∂(loeb (uni Y.Z (Y.cP i))) := lintegral_mono fun a => by
        by_cases ha : a ∈ S
        · rw [Set.indicator_of_mem ha]
          exact (measure_mono Set.inter_subset_right).trans (fib_le Y.Z (Y.cP i) (Y.cP j) (Y.inj i j hij) Y.cM a T)
        · rw [Set.indicator_of_notMem ha, nonpos_iff_eq_zero]
          exact null_ae (fib_supp Y.Z (Y.cP i) (Y.cP j) (Y.inj i j hij) Y.cM a) fun m hm h => ha ((meas_inv hS (a := Y.pi i m) (a' := a) h).mp hm.1)
    _ = _ := by rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]; rfl

lemma rectR {i j : Fin 3} (hij : i ≠ j) {S : Set (Pt (Y.P i))} {T : Set (Pt (Y.P j))} (hS : MeasurableSet S) (hT : MeasurableSet T) {E : Set (Pt Y.M)} (hE : E ⊆ Y.pi i ⁻¹' S ∩ Y.pi j ⁻¹' T) :
    Y.mM.real E ≤ (Y.mu i).real S * (Y.mu j).real T := by
  rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ((measure_mono hE).trans (Y.rect hij hS hT))

/-! ### forms with coefficients in `K` -/
/-- value of a form at a corner -/
noncomputable def val (i : Fin 3) (v : Fin 5 → K) (y : Pt (Y.P i)) : K := ∑ l, v l * ev (fun n y => Y.pt i n y l) y
lemma iv (i v) : Int (Y.val i v) := Int.sum _ fun _ _ => (Int.const _).mul ⟨_, fun _ => rfl⟩
lemma ivm (i v) : Int fun m => Y.val i v (Y.pi i m) := (Y.iv i v).comp (Y.φ i)
lemma val_add (i) (v w : Fin 5 → K) (y) : Y.val i (v + w) y = Y.val i v y + Y.val i w y := by simp only [val, Pi.add_apply, add_mul, sum_add_distrib]
lemma val_smul (i) (c : K) (v : Fin 5 → K) (y) : Y.val i (c • v) y = c * Y.val i v y := by simp only [val, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma val_sub (i) (v w : Fin 5 → K) (y) : Y.val i (v - w) y = Y.val i v y - Y.val i w y := by simp only [val, Pi.sub_apply, sub_mul, sum_sub_distrib]
lemma val_neg (i) (v : Fin 5 → K) (y) : Y.val i (-v) y = - Y.val i v y := by simp only [val, Pi.neg_apply, neg_mul, sum_neg_distrib]
lemma val_sum {ι : Type} (i) (t : Finset ι) (c : ι → K) (v : ι → Fin 5 → K) (y) : Y.val i (∑ k ∈ t, c k • v k) y = ∑ k ∈ t, c k * Y.val i (v k) y := by
  classical
  induction t using Finset.induction with
  | empty => simp [val]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, val_add, val_smul, ih]

/-- the coefficients of a form for every `n` -/
lemma rep (v : Fin 5 → K) : ∃ f : ℕ → Fin 5 → ℝ, (∀ l, v l = ((fun n => f n l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) ∧ ∀ i y, Y.val i v y = ev (fun n y => dot (f n) (Y.pt i n y)) y := by
  have : ∀ c : K, ∃ f : ℕ → ℝ, ((f : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = c := fun c => by
    induction c using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose f hf using fun j => this (v j)
  refine ⟨fun n j => f j n, fun l => (hf l).symm, fun i y => ?_⟩
  have e : (fun n y => dot (fun j => f j n) (Y.pt i n y)) = fun n y => f 0 n * Y.pt i n y 0 + f 1 n * Y.pt i n y 1 + f 2 n * Y.pt i n y 2 + f 3 n * Y.pt i n y 3 + f 4 n * Y.pt i n y 4 := by
    funext n y; simp only [dot, Fin.sum_univ_five]
  rw [e]
  simp only [val, Fin.sum_univ_five, ← hf]; rfl

lemma cnt_uni (S : ∀ n, Finset (Y.M n)) (n : ℕ) : cnt (uniM Y.Z Y.cM) (fun n => (S n : Set (Y.M n))) n = (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) := by
  classical
  simp only [cnt, uniM, mem_coe]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_mem_eq_inter, univ_inter]

lemma mM_int (S : ∀ n, Finset (Y.M n)) : Y.mM.real (int fun n => (S n : Set (Y.M n))) = ulim fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) := by
  unfold mM; rw [loeb_real]; exact congrArg _ (funext fun n => Y.cnt_uni S n)

lemma null_of (S : ∀ n, Finset (Y.M n)) (h : Tendsto (fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 0)) : Y.mM (int fun n => (S n : Set (Y.M n))) = 0 := by
  have := Y.mM_int S; rw [ulim_eq h] at this
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp this

/-- **(Cut)** in the limit -/
theorem cut1 (v : Fin 5 → K) : ∀ᵐ m ∂Y.mM, ¬ (0 < Y.val 0 v (Y.pi 0 m) ∧ 0 < Y.val 1 v (Y.pi 1 m) ∧ Y.val 2 v (Y.pi 2 m) < 0) := by
  classical
  obtain ⟨f, _, hf⟩ := Y.rep v
  let S : ∀ n, Finset (Y.M n) := fun n => univ.filter fun m => 0 < dot (f n) (Y.pt 0 n (Y.φ 0 n m)) ∧ 0 < dot (f n) (Y.pt 1 n (Y.φ 1 n m)) ∧ dot (f n) (Y.pt 2 n (Y.φ 2 n m)) < 0
  have := Y.null_of S (Y.cut f S fun n m hm => (mem_filter.mp hm).2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm ⟨h1, h2, h3⟩
  rw [hf] at h1 h2 h3
  have h1 := Germ.coe_lt.mp h1; have h2 := Germ.coe_lt.mp h2; have h3 := Germ.coe_lt.mp h3
  refine hm ?_
  filter_upwards [h1, h2, h3] with n q1 q2 q3
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q1, q2, q3⟩)

theorem cut2 (v : Fin 5 → K) : ∀ᵐ m ∂Y.mM, ¬ (0 < Y.val 0 v (Y.pi 0 m) ∧ 0 < Y.val 1 v (Y.pi 1 m) ∧ Y.val 2 v (Y.pi 2 m) < 0) ∧
    ¬ (Y.val 0 v (Y.pi 0 m) < 0 ∧ Y.val 1 v (Y.pi 1 m) < 0 ∧ 0 < Y.val 2 v (Y.pi 2 m)) := by
  filter_upwards [Y.cut1 v, Y.cut1 (-v)] with m h1 h2
  refine ⟨h1, fun h => h2 ?_⟩
  simp only [val_neg]; exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
end Ctx

/-! ### standard parts -/
/-- the real number next to a finite element of `K` -/
noncomputable def st (x : K) : ℝ := ArchimedeanClass.stdPart x
/-- finite -/
def Fi (x : K) : Prop := (0 : ArchimedeanClass K) ≤ s x
/-- infinitely small -/
def Sm (x : K) : Prop := (0 : ArchimedeanClass K) < s x

noncomputable def cK : ℝ →+*o K where
  __ := (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ)
  monotone' := fun _ _ h => Germ.coe_le.mpr (Eventually.of_forall fun _ => h)

lemma Sm.fi {x : K} (h : Sm x) : Fi x := le_of_lt h
lemma Fi.add {x y : K} (h : Fi x) (h' : Fi y) : Fi (x + y) := s_add h h'
lemma Fi.sub {x y : K} (h : Fi x) (h' : Fi y) : Fi (x - y) := s_sub h h'
lemma Fi.mul {x y : K} (h : Fi x) (h' : Fi y) : Fi (x * y) := by unfold Fi at *; rw [s_mul]; exact add_nonneg h h'
lemma Fi.neg {x : K} (h : Fi x) : Fi (-x) := by unfold Fi at *; rwa [s_neg]
lemma Fi.cK (r : ℝ) : Fi (cK r) := ArchimedeanClass.mk_map_nonneg_of_archimedean Shapes.Loeb.cK r
lemma Fi.zero : Fi 0 := by unfold Fi; rw [s_top.mpr rfl]; exact le_top
lemma Fi.sum {ι : Type} {t : Finset ι} {f : ι → K} (h : ∀ i ∈ t, Fi (f i)) : Fi (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Fi.zero
  | insert a t ha ih => rw [sum_insert ha]; exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma st_add {x y : K} (h : Fi x) (h' : Fi y) : st (x + y) = st x + st y := ArchimedeanClass.stdPart_add h h'
lemma st_sub {x y : K} (h : Fi x) (h' : Fi y) : st (x - y) = st x - st y := ArchimedeanClass.stdPart_sub h h'
lemma st_mul {x y : K} (h : Fi x) (h' : Fi y) : st (x * y) = st x * st y := ArchimedeanClass.stdPart_mul h h'
lemma st_neg (x : K) : st (-x) = - st x := ArchimedeanClass.stdPart_neg x
lemma st_cK (r : ℝ) : st (cK r) = r := ArchimedeanClass.stdPart_map_real cK r
lemma st_zero : st 0 = 0 := ArchimedeanClass.stdPart_zero
lemma st_sum {ι : Type} {t : Finset ι} {f : ι → K} (h : ∀ i ∈ t, Fi (f i)) : st (∑ i ∈ t, f i) = ∑ i ∈ t, st (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using st_zero
  | insert a t ha ih =>
    have h' : ∀ i ∈ t, Fi (f i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, st_add (h a (mem_insert_self _ _)) (Fi.sum h'), ih h']
lemma lt_of_st {x : K} {r : ℝ} (hx : Fi x) (h : r < st x) : cK r < x := ArchimedeanClass.lt_of_lt_stdPart cK hx h
lemma of_st_lt {x : K} {r : ℝ} (hx : Fi x) (h : st x < r) : x < cK r := ArchimedeanClass.lt_of_stdPart_lt cK hx h
lemma pos_of_st {x : K} (hx : Fi x) (h : 0 < st x) : 0 < x := by have := lt_of_st hx h; rwa [map_zero] at this
lemma neg_of_st {x : K} (hx : Fi x) (h : st x < 0) : x < 0 := by have := of_st_lt hx h; rwa [map_zero] at this
lemma sm_iff {x : K} (hx : Fi x) : Sm x ↔ st x = 0 := by
  unfold st Sm; rw [ArchimedeanClass.stdPart_eq_zero]
  exact ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne hx (Ne.symm h)⟩
lemma Sm.st {x : K} (h : Sm x) : st x = 0 := (sm_iff h.fi).mp h
lemma one_ne : (1 : K) ≠ 0 := one_ne_zero
lemma s_one : s (1 : K) = 0 := ArchimedeanClass.mk_one
/-- not finite = larger than all whole numbers -/
lemma not_fi {x : K} (h : ¬ Fi x) (k : ℕ) : (k : K) < |x| := by
  have : s x < s (1 : K) := by rw [s_one]; exact not_le.mp h
  have := s_lt.mp this k; rwa [abs_one, mul_one] at this
lemma fi_of_le {x : K} {k : ℕ} (h : |x| ≤ k) : Fi x := by by_contra hc; exact absurd (not_fi hc k) (not_lt.mpr h)
lemma fi_ex {x : K} (h : Fi x) : ∃ k : ℕ, |x| ≤ k := by
  by_contra hc; push Not at hc
  have : s x < s (1 : K) := s_lt.mpr fun k => by rw [abs_one, mul_one]; exact hc k
  rw [s_one] at this; exact absurd h (not_le.mpr this)
/-- small: below every `1/k` -/
lemma sm_lt {x : K} (h : Sm x) {r : ℝ} (hr : 0 < r) : |x| < cK r := by
  have hf := h.fi
  refine abs_lt.mpr ⟨?_, of_st_lt hf (by rw [h.st]; exact hr)⟩
  rw [← map_neg]; exact lt_of_st hf (by rw [h.st]; linarith)

section
variable {A : ℕ → Type} {g : Pt A → K}
lemma meas_fi (hg : Int g) : MeasurableSet {a | Fi (g a)} := by
  have := meas_sle (Int.const (A := A) 1) hg; rwa [s_one] at this
lemma meas_sm (hg : Int g) : MeasurableSet {a | Sm (g a)} := by
  have := meas_slt (Int.const (A := A) 1) hg; rwa [s_one] at this
lemma meas_st (hg : Int g) : Measurable fun a => st (g a) := by
  refine measurable_of_Ioi fun r => ?_
  have e : (fun a => st (g a)) ⁻¹' Set.Ioi r = ({a | Fi (g a)} ∩ ⋃ q : {q : ℚ // r < q}, {a | cK (q.1 : ℝ) < g a}) ∪ ({a | Fi (g a)}ᶜ ∩ {_a | r < 0}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
    by_cases h : Fi (g a)
    · simp only [h, true_and, not_true, false_and, or_false]
      constructor
      · intro h1; obtain ⟨q, q1, q2⟩ := exists_rat_btwn h1; exact ⟨⟨q, q1⟩, lt_of_st h q2⟩
      · rintro ⟨⟨q, q1⟩, h1⟩; exact lt_of_lt_of_le q1 (ArchimedeanClass.le_stdPart_of_le cK h h1.le)
    · have : st (g a) = 0 := ArchimedeanClass.stdPart_eq_zero.mpr (ne_of_lt (not_le.mp h))
      simp [h, this]
  rw [e]
  refine ((meas_fi hg).inter (MeasurableSet.iUnion fun q => meas_lt (Int.const _) hg)).union ((meas_fi hg).compl.inter (MeasurableSet.const _))
end

/-- **countably many sets of a family that cover** -/
theorem exhaust {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : Set α} (hT : MeasurableSet T) (P : ι → Set α) (mP : ∀ i, MeasurableSet (P i))
    (h : ∀ E ⊆ T, MeasurableSet E → μ E ≠ 0 → ∃ i, μ (E ∩ P i) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ J : Finset ι, μ.real (T \ ⋃ i ∈ J, P i) ≤ ε := by
  classical
  by_contra hc; push Not at hc
  have mU : ∀ J : Finset ι, MeasurableSet (T \ ⋃ i ∈ J, P i) := fun J => hT.diff (Finset.measurableSet_biUnion _ fun i _ => mP i)
  let v : Finset ι → ℝ := fun J => μ.real (T \ ⋃ i ∈ J, P i)
  have bd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨J, rfl⟩; exact measureReal_nonneg⟩
  set δ := sInf (Set.range v) with hδ
  have ex : ∀ k : ℕ, ∃ J, v J < δ + 1 / (k + 1) := fun k => by
    obtain ⟨_, ⟨J, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Set.range_nonempty v) (show sInf (Set.range v) < δ + 1 / ((k : ℝ) + 1) by rw [← hδ]; exact lt_add_of_pos_right _ (by positivity))
    exact ⟨J, h⟩
  choose J hJ using ex
  let R : Set α := ⋂ k, T \ ⋃ i ∈ J k, P i
  have mR : MeasurableSet R := MeasurableSet.iInter fun k => mU _
  have RT : R ⊆ T := (Set.iInter_subset _ 0).trans Set.sdiff_subset
  -- the rest keeps a mass
  have pos : μ R ≠ 0 := fun hz => by
    let I : ℕ → Finset ι := fun k => (Finset.range (k + 1)).biUnion J
    have anti : Antitone fun k => T \ ⋃ i ∈ I k, P i := fun a b hab => Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun i hi => by
      obtain ⟨j, hj, hi⟩ := mem_biUnion.mp (mem_coe.mp hi)
      exact mem_coe.mpr (mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), hi⟩))
    have e : ⋂ k, (T \ ⋃ i ∈ I k, P i) ⊆ R := fun a ha => Set.mem_iInter.mpr fun k => by
      obtain ⟨h1, h2⟩ := Set.mem_iInter.mp ha k
      refine ⟨h1, fun h3 => h2 ?_⟩
      obtain ⟨i, hi, h4⟩ := Set.mem_iUnion₂.mp h3
      exact Set.mem_biUnion (x := i) (mem_coe.mpr (mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hi⟩)) h4
    have t := tendsto_measure_iInter_atTop (μ := μ) (fun k => (mU (I k)).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    rw [measure_mono_null e hz] at t
    have t2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
    obtain ⟨k, hk⟩ := (t2.eventually (gt_mem_nhds ε0)).exists
    exact absurd (hc (I k)) (not_lt.mpr hk.le)
  obtain ⟨i, hi⟩ := h R RT mR pos
  have q : 0 < μ.real (R ∩ P i) := ENNReal.toReal_pos hi (measure_ne_top _ _)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt q
  have h1 : v (insert i (J k)) ≤ v (J k) - μ.real (R ∩ P i) := by
    have d : Disjoint (T \ ⋃ a ∈ insert i (J k), P a) (R ∩ P i) := Set.disjoint_left.mpr fun a ha hb => ha.2 (Set.mem_biUnion (x := i) (mem_coe.mpr (mem_insert_self _ _)) hb.2)
    have := measureReal_union (μ := μ) d (mR.inter (mP i))
    have h2 : (T \ ⋃ a ∈ insert i (J k), P a) ∪ R ∩ P i ⊆ T \ ⋃ a ∈ J k, P a := Set.union_subset (Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun a ha => mem_coe.mpr (mem_insert_of_mem (mem_coe.mp ha))))
      (Set.inter_subset_left.trans (Set.iInter_subset _ k))
    have := measureReal_mono (μ := μ) h2
    show μ.real _ ≤ μ.real _ - _
    linarith
  have h2 : δ ≤ v (insert i (J k)) := csInf_le bd ⟨_, rfl⟩
  have := hJ k; linarith
end Shapes.Loeb
