import Bend.Base21

/-!
# P1082, Lemma 1: a base has dimension at most 3 (this is the only use of (Q))
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- polynomials of internal functions -/
lemma ev_gram {A B M : ℕ → Type} (f : Fin 5 → ∀ n, A n → ℝ) (g : Fin 5 → ∀ n, B n → ℝ) (a : Pt A) (b : Pt B) :
    ((fun n => gram (fun k => f k n (a n)) (fun k => g k n (b n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) =
      (∑ k, ev (f k) a * ev (f k) a) * (∑ k, ev (g k) b * ev (g k) b) - (∑ k, ev (f k) a * ev (g k) b) ^ 2 := by
  simp only [gram, dot, Fin.sum_univ_five]; rfl

lemma germ_dot (c v : Fin 5 → ℕ → ℝ) : ((fun n => dot (fun k => c k n) (fun k => v k n) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = ∑ k, (((c k : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) : K) * ((v k : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := by
  simp only [dot, Fin.sum_univ_five]; rfl

/-- the determinants of representatives -/
lemma det_rep {u : Fin 5 → Fin 5 → K} {f : Fin 5 → ℕ → Fin 5 → ℝ} (hf : ∀ k l, u k l = ((fun n => f k n l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) (h : Matrix.det (u : Matrix (Fin 5) (Fin 5) K) ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), Matrix.det (Matrix.of fun k l => f k n l) ≠ 0 := by
  let F : Matrix (Fin 5) (Fin 5) (ℕ → ℝ) := Matrix.of fun k l n => f k n l
  have e1 : (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) F.det = Matrix.det (u : Matrix (Fin 5) (Fin 5) K) := by
    rw [RingHom.map_det]; congr 1; ext k l; exact (hf k l).symm
  have e2 : ∀ n, F.det n = Matrix.det (Matrix.of fun k l => f k n l) := fun n => (RingHom.map_det (Pi.evalRingHom (fun _ => ℝ) n) F).trans rfl
  by_contra hc
  have hc := Ultrafilter.eventually_not.mpr hc
  refine h (e1.symm.trans ?_)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hc] with n hn
  rw [e2]; exact not_not.mp hn

namespace Ctx
variable {Y : Ctx} {u : Fin 5 → Fin 5 → K}

/-- limit of a sequence of sets that all have mass at least `δ` -/
lemma limsup_mass {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {E : ℕ → Set α} (mE : ∀ j, MeasurableSet (E j)) {δ : ℝ} (δ0 : 0 < δ) (h : ∀ j, δ ≤ μ.real (E j)) :
    μ (⋂ k, ⋃ j, E (k + j)) ≠ 0 := fun hz => by
  have anti : Antitone fun k => ⋃ j, E (k + j) := fun a b hab => Set.iUnion_subset fun j => by
    have : E (b + j) = E (a + (b - a + j)) := by congr 1; omega
    rw [this]; exact Set.subset_iUnion (fun j => E (a + j)) _
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun k => (MeasurableSet.iUnion fun j => mE (k + j)).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [hz] at t
  have t2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  obtain ⟨k, hk⟩ := (t2.eventually (gt_mem_nhds δ0)).exists
  have := (h (k + 0)).trans (measureReal_mono (μ := μ) (Set.subset_iUnion (fun j => E (k + j)) 0))
  exact absurd hk (not_lt.mpr this)

/-- mass of internal sets, compared with numbers for almost all `n` -/
lemma mass_ge (S : ∀ n, Finset (Y.M n)) {c : ℝ} (h : ∀ᶠ n in (U : Filter ℕ), c * (Y.Z.N n * Y.Z.N n) ≤ #(S n)) : c ≤ Y.mM.real (int fun n => (S n : Set (Y.M n))) := by
  rw [mM_int]
  have t : Tendsto (fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 (ulim fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n))) := by
    have := cnt_tendsto (uniM Y.Z Y.cM) fun n => (S n : Set (Y.M n))
    simpa only [show cnt (uniM Y.Z Y.cM) (fun n => (S n : Set (Y.M n))) = fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) from funext fun n => Y.cnt_uni S n] using this
  refine ge_of_tendsto t (h.mono fun n hn => ?_)
  have p : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
  rwa [le_div_iff₀ (by positivity)]

lemma mass_lt (S : ∀ n, Finset (Y.M n)) {c : ℝ} (h : c < Y.mM.real (int fun n => (S n : Set (Y.M n)))) : ∀ᶠ n in (U : Filter ℕ), c * (Y.Z.N n * Y.Z.N n) ≤ #(S n) := by
  by_contra hc
  have hc := Ultrafilter.eventually_not.mpr hc
  rw [mM_int] at h
  have t : Tendsto (fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 (ulim fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n))) := by
    have := cnt_tendsto (uniM Y.Z Y.cM) fun n => (S n : Set (Y.M n))
    simpa only [show cnt (uniM Y.Z Y.cM) (fun n => (S n : Set (Y.M n))) = fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) from funext fun n => Y.cnt_uni S n] using this
  refine absurd (le_of_tendsto t (hc.mono fun n hn => ?_)) (not_le.mpr h)
  have p : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
  rw [div_le_iff₀ (by positivity)]; exact (not_le.mp hn).le

lemma int_fin (S : ∀ n, Set (Y.M n)) : ∃ S' : ∀ n, Finset (Y.M n), int S = int fun n => (S' n : Set (Y.M n)) := by
  classical
  exact ⟨fun n => univ.filter (· ∈ S n), congrArg int (funext fun n => by ext m; simp)⟩

/-- **a base has dimension at most 3** -/
theorem Base.dim {d : ℕ} {G : Set (Pt Y.M)} (h : Y.Base d u G) : d ≤ 3 := by
  classical
  by_contra hd; push Not at hd
  choose f f1 f2 using fun k => Y.rep (u k)
  let g : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun n => Matrix.of fun k l => f k n l
  have gd : ∀ᶠ n in (U : Filter ℕ), (g n).det ≠ 0 := det_rep f1 h.det
  let q : ∀ i n, Y.M n → Fin 5 → ℝ := fun i n m => (g n).mulVec (Y.pt i n (Y.φ i n m))
  have qv : ∀ i k m, Y.val i (u k) (Y.pi i m) = ((fun n => q i n (m n) k : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun i k m => f2 k i _
  -- all members with bounded numbers and not small areas
  let W : ℕ → ∀ n, Finset (Y.M n) := fun p n => univ.filter fun m => (∀ i l, |q i n m l| ≤ 1 / (1 / ((p : ℝ) + 1))) ∧ ∀ i j, i ≠ j → 1 / ((p : ℝ) + 1) ≤ gram (q i n m) (q j n m)
  have cov : G ⊆ ⋃ p, int fun n => (W p n : Set (Y.M n)) := fun m hm => by
    have e1 : ∀ i l, ∃ p : ℕ, ∀ p' ≥ p, ∀ᶠ n in (U : Filter ℕ), |q i n (m n) l| ≤ 1 / (1 / ((p' : ℝ) + 1)) := fun i l => by
      obtain ⟨p, hp⟩ := fi_ex (h.fin m hm i l)
      refine ⟨p, fun p' h' => ?_⟩
      rw [qv] at hp
      have : ∀ᶠ n in (U : Filter ℕ), |q i n (m n) l| ≤ (p : ℝ) := Germ.coe_le.mp hp
      refine this.mono fun n hn => hn.trans ?_
      rw [one_div_one_div]; have : (p : ℝ) ≤ p' := by exact_mod_cast h'
      linarith
    have e2 : ∀ i j, ∃ p : ℕ, ∀ p' ≥ p, i ≠ j → ∀ᶠ n in (U : Filter ℕ), 1 / ((p' : ℝ) + 1) ≤ gram (q i n (m n)) (q j n (m n)) := fun i j => by
      by_cases hij : i = j
      · exact ⟨0, fun _ _ h => absurd hij h⟩
      have g0 := h.par m hm i j hij
      obtain ⟨p, hp⟩ := exists_nat_one_div_lt g0
      refine ⟨p, fun p' h' _ => ?_⟩
      have fa := h.fin m hm i; have fb := h.fin m hm j
      have e := ev_gram (M := Y.M) (fun k n m => q i n m k) (fun k n m => q j n m k) m m
      have va : ∀ k, ev (fun n m => q i n m k) m = Y.val i (u k) (Y.pi i m) := fun k => (qv i k m).symm
      have vb : ∀ k, ev (fun n m => q j n m k) m = Y.val j (u k) (Y.pi j m) := fun k => (qv j k m).symm
      simp only [va, vb] at e
      have s1 := Fi.sum (t := univ) fun k _ => (fa k).mul (fa k)
      have s2 := Fi.sum (t := univ) fun k _ => (fb k).mul (fb k)
      have s3 := Fi.sum (t := univ) fun k _ => (fa k).mul (fb k)
      have F : Fi ((fun n => gram (q i n (m n)) (q j n (m n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := by
        refine (congrArg Fi e).mpr ?_; rw [sq]; exact (s1.mul s2).sub (s3.mul s3)
      have S : st ((fun n => gram (q i n (m n)) (q j n (m n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = gram (Y.ub u i (Y.pi i m)) (Y.ub u j (Y.pi j m)) := by
        refine (congrArg st e).trans ?_
        rw [sq, st_sub (s1.mul s2) (s3.mul s3), st_mul s1 s2, st_mul s3 s3, st_sum fun k _ => (fa k).mul (fa k), st_sum fun k _ => (fb k).mul (fb k), st_sum fun k _ => (fa k).mul (fb k)]
        simp only [st_mul (fa _) (fa _), st_mul (fb _) (fb _), st_mul (fa _) (fb _)]; unfold gram dot ub; rw [sq]
      have := lt_of_st F (by rw [S]; exact hp)
      have : ∀ᶠ n in (U : Filter ℕ), 1 / ((p : ℝ) + 1) < gram (q i n (m n)) (q j n (m n)) := Germ.coe_lt.mp this
      refine this.mono fun n hn => le_trans ?_ hn.le
      have : (p : ℝ) ≤ p' := by exact_mod_cast h'
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    choose p1 hp1 using e1
    choose p2 hp2 using e2
    let p := (∑ i, ∑ l, p1 i l) + ∑ i, ∑ j, p2 i j
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    have a1 : ∀ i l, p1 i l ≤ p := fun i l => ((single_le_sum (f := fun l => p1 i l) (fun _ _ => Nat.zero_le _) (mem_univ l)).trans (single_le_sum (f := fun i => ∑ l, p1 i l) (fun _ _ => Nat.zero_le _) (mem_univ i))).trans (Nat.le_add_right _ _)
    have a2 : ∀ i l, p2 i l ≤ p := fun i l => ((single_le_sum (f := fun l => p2 i l) (fun _ _ => Nat.zero_le _) (mem_univ l)).trans (single_le_sum (f := fun i => ∑ l, p2 i l) (fun _ _ => Nat.zero_le _) (mem_univ i))).trans (Nat.le_add_left _ _)
    have b1 : ∀ᶠ n in (U : Filter ℕ), ∀ i l, |q i n (m n) l| ≤ 1 / (1 / ((p : ℝ) + 1)) := eventually_all.mpr fun i => eventually_all.mpr fun l => hp1 i l p (a1 i l)
    have b2 : ∀ᶠ n in (U : Filter ℕ), ∀ i j, i ≠ j → 1 / ((p : ℝ) + 1) ≤ gram (q i n (m n)) (q j n (m n)) := eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun n h => absurd hij h
      · exact (hp2 i j p (a2 i j) hij).mono fun n hn _ => hn
    filter_upwards [b1, b2] with n h1 h2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
  obtain ⟨p, hp⟩ := exists_nonnull h.G0 _ cov
  set H := G ∩ int fun n => (W p n : Set (Y.M n)) with hH
  have mH : MeasurableSet H := h.mG.inter (meas_int _)
  obtain ⟨S0, hS0⟩ := approx (uniM Y.Z Y.cM) mH
  let S : ∀ n, Finset (Y.M n) := fun n => (W p n).filter (· ∈ S0 n)
  have ap : ∀ᵐ m ∂Y.mM, m ∈ H ↔ m ∈ int S0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with m hm
    rw [Set.mem_symmDiff] at hm; tauto
  have eS : ∀ m, m ∈ int (fun n => (S n : Set (Y.M n))) ↔ m ∈ int (fun n => (W p n : Set (Y.M n))) ∧ m ∈ int S0 := fun m => by
    have : (fun n => (S n : Set (Y.M n))) = fun n => (W p n : Set (Y.M n)) ∩ S0 n := by funext n; ext m; simp [S]
    rw [this, ← int_inter]; rfl
  have aS : ∀ᵐ m ∂Y.mM, m ∈ int (fun n => (S n : Set (Y.M n))) ↔ m ∈ H := by
    filter_upwards [ap] with m hm
    rw [eS, ← hm]; exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
  have mass : 0 < Y.mM.real (int fun n => (S n : Set (Y.M n))) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [measure_congr (eventuallyEq_set.mpr aS)]; exact hp
  have big := mass_lt S (half_lt_self mass)
  obtain ⟨del, d0, Q⟩ := Y.qq _ (half_pos mass)
  -- one hyperplane for every `j`
  have step : ∀ j : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ w : Fin 5 → ℝ, w 4 = 0 ∧ dot w w = 1 ∧ ∃ G ⊆ S n, del * (Y.Z.N n * Y.Z.N n) ≤ #G ∧ ∀ m ∈ G, ∀ i, |dot w (q i n m)| ≤ 1 / ((j : ℝ) + 1) := fun j => by
    filter_upwards [Q (1 / ((p : ℝ) + 1)) (1 / ((j : ℝ) + 1)) (by positivity) (by positivity), gd, big] with n h1 h2 h3
    exact h1 (g n) h2 (S n) h3 fun m hm => (mem_filter.mp (mem_filter.mp hm).1).2
  have tot : ∀ j n, ∃ (w : Fin 5 → ℝ) (G : Finset (Y.M n)), (∃ w : Fin 5 → ℝ, w 4 = 0 ∧ dot w w = 1 ∧ ∃ G ⊆ S n, del * (Y.Z.N n * Y.Z.N n) ≤ #G ∧ ∀ m ∈ G, ∀ i, |dot w (q i n m)| ≤ 1 / ((j : ℝ) + 1)) →
      w 4 = 0 ∧ dot w w = 1 ∧ G ⊆ S n ∧ del * (Y.Z.N n * Y.Z.N n) ≤ #G ∧ ∀ m ∈ G, ∀ i, |dot w (q i n m)| ≤ 1 / ((j : ℝ) + 1) := fun j n => by
    by_cases hh : ∃ w : Fin 5 → ℝ, w 4 = 0 ∧ dot w w = 1 ∧ ∃ G ⊆ S n, del * (Y.Z.N n * Y.Z.N n) ≤ #G ∧ ∀ m ∈ G, ∀ i, |dot w (q i n m)| ≤ 1 / ((j : ℝ) + 1)
    · obtain ⟨w, h1, h2, G, h3, h4, h5⟩ := hh; exact ⟨w, G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, ∅, fun h => absurd h hh⟩
  choose w T hwT using tot
  have hw : ∀ j, ∀ᶠ n in (U : Filter ℕ), _ := fun j => (step j).mono fun n hn => hwT j n hn
  let W' : ℕ → Fin 5 → K := fun j k => ((fun n => w j n k : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  have Wf : ∀ j k, Fi (W' j k) := fun j k => fi_of_le (k := 1) (by
    refine Germ.coe_le.mpr ((hw j).mono fun n hn => ?_)
    have h1 : w j n k * w j n k ≤ 1 := by rw [← hn.2.1]; exact single_le_sum (f := fun k => w j n k * w j n k) (fun _ _ => mul_self_nonneg _) (mem_univ k)
    show |w j n k| ≤ ((1 : ℕ) : ℝ)
    rw [Nat.cast_one]; exact abs_le_one_iff_mul_self_le_one.mpr h1)
  let z : ℕ → Fin 5 → ℝ := fun j k => st (W' j k)
  have z4 : ∀ j, z j 4 = 0 := fun j => by
    have : W' j 4 = 0 := Germ.coe_eq.mpr ((hw j).mono fun n hn => hn.1)
    show st (W' j 4) = 0; rw [this, st_zero]
  have z1 : ∀ j, dot (z j) (z j) = 1 := fun j => by
    have e := germ_dot (fun k n => w j n k) (fun k n => w j n k)
    have e' : ((fun n => dot (fun k => w j n k) (fun k => w j n k) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = (cK 1 : K) := Germ.coe_eq.mpr ((hw j).mono fun n hn => hn.2.1)
    rw [e'] at e
    have := congrArg st e
    rw [st_cK, st_sum fun k _ => (Wf j k).mul (Wf j k)] at this
    rw [this]; exact sum_congr rfl fun k _ => (st_mul (Wf j k) (Wf j k)).symm
  -- members near the hyperplane number `j`
  let E : ℕ → Set (Pt Y.M) := fun j => (int fun n => (T j n : Set (Y.M n))) ∩ H
  have mE : ∀ j, MeasurableSet (E j) := fun j => (meas_int _).inter mH
  have E1 : ∀ j, del ≤ Y.mM.real (E j) := fun j => by
    refine (mass_ge (T j) ((hw j).mono fun n hn => hn.2.2.2.1)).trans (le_of_eq ?_)
    refine measureReal_congr (eventuallyEq_set.mpr ?_)
    filter_upwards [aS] with m hm
    refine ⟨fun h => ⟨h, hm.mp ?_⟩, fun h => h.1⟩
    filter_upwards [h, hw j] with n h1 h2 using h2.2.2.1 h1
  have E2 : ∀ j, ∀ m ∈ E j, ∀ i, |dot (z j) (Y.ub u i (Y.pi i m))| ≤ 1 / ((j : ℝ) + 1) := fun j m hm i => by
    have fa := h.fin m hm.2.1 i
    have e := germ_dot (fun k n => w j n k) (fun k n => q i n (m n) k)
    have fs : ∀ k ∈ univ, Fi (W' j k * Y.val i (u k) (Y.pi i m)) := fun k _ => (Wf j k).mul (fa k)
    have ve : ((fun n => dot (w j n) (q i n (m n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = ∑ k, W' j k * Y.val i (u k) (Y.pi i m) := e.trans (sum_congr rfl fun k _ => by rw [qv])
    have s1 : st (∑ k, W' j k * Y.val i (u k) (Y.pi i m)) = dot (z j) (Y.ub u i (Y.pi i m)) := by
      rw [st_sum fs]; exact sum_congr rfl fun k _ => st_mul (Wf j k) (fa k)
    have b : ∀ᶠ n in (U : Filter ℕ), |dot (w j n) (q i n (m n))| ≤ 1 / ((j : ℝ) + 1) := by filter_upwards [hm.1, hw j] with n h1 h2 using h2.2.2.2.2 _ h1 i
    rw [← s1, abs_le]
    constructor
    · refine ArchimedeanClass.le_stdPart_of_le cK (Fi.sum fs) ?_
      rw [← ve]; exact Germ.coe_le.mpr (b.mono fun n hn => (abs_le.mp hn).1)
    · refine ArchimedeanClass.stdPart_le_of_le cK (Fi.sum fs) ?_
      rw [← ve]; exact Germ.coe_le.mpr (b.mono fun n hn => (abs_le.mp hn).2)
  -- a limit of the hyperplanes
  have zb : ∀ j, z j ∈ Set.Icc (fun _ => (-1 : ℝ)) fun _ => 1 := fun j => by
    have : ∀ k, |z j k| ≤ 1 := fun k => abs_le_one_iff_mul_self_le_one.mpr (by rw [← z1 j]; exact single_le_sum (f := fun k => z j k * z j k) (fun _ _ => mul_self_nonneg _) (mem_univ k))
    exact ⟨fun k => (abs_le.mp (this k)).1, fun k => (abs_le.mp (this k)).2⟩
  obtain ⟨c, _, ψ, hψ, lim⟩ := isCompact_Icc.tendsto_subseq zb
  have ck : ∀ k, Tendsto (fun j => z (ψ j) k) atTop (𝓝 (c k)) := fun k => (continuous_apply k).tendsto c |>.comp lim
  have c4 : c 4 = 0 := tendsto_nhds_unique (ck 4) (by simp only [z4]; exact tendsto_const_nhds)
  have c1 : dot c c = 1 := by
    have : Tendsto (fun j => dot (z (ψ j)) (z (ψ j))) atTop (𝓝 (dot c c)) := tendsto_finsetSum _ fun k _ => (ck k).mul (ck k)
    simp only [z1] at this; exact tendsto_nhds_unique this tendsto_const_nhds
  refine absurd (h.gen c (fun k hk => ?_) fun e => ?_) (fun hz => limsup_mass (fun j => mE (ψ j)) d0 (fun j => E1 (ψ j)) (measure_mono_null (fun m hm => ?_) hz))
  · have : k = 4 := Fin.ext (show (k : ℕ) = 4 by omega)
    rw [this, c4]
  · rw [e] at c1; simp [dot] at c1
  · have fr : ∀ k, ∃ j ≥ k, m ∈ E (ψ j) := fun k => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hm k); exact ⟨k + j, Nat.le_add_right _ _, hj⟩
    obtain ⟨j0, _, hj0⟩ := fr 0
    refine ⟨hj0.2.1, fun i => ?_⟩
    have t1 : Tendsto (fun j => |dot (z (ψ j)) (Y.ub u i (Y.pi i m))|) atTop (𝓝 |dot c (Y.ub u i (Y.pi i m))|) := (tendsto_finsetSum _ fun k _ => (ck k).mul_const _).abs
    have t2 : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
    refine abs_nonpos_iff.mp (le_of_tendsto_of_frequently (t1.sub t2 |>.congr fun j => rfl) ?_ |>.trans' (by rw [sub_zero]))
    refine Filter.frequently_atTop.mpr fun k => ?_
    obtain ⟨j, h1, h2⟩ := fr k
    exact ⟨j, h1, sub_nonpos.mpr (E2 _ m h2 i)⟩

/-- **a base of largest dimension** -/
theorem exists_max {G : Set (Pt Y.M)} {d : ℕ} (H : Y.Pre d u G) : ∃ d u G, Y.Base d u G ∧ d ≤ 3 ∧ ∀ u' G', ¬ Y.Base (d + 1) u' G' := by
  classical
  have ex := exists_base H
  have b : ∀ d, (∃ u G, Y.Base d u G) → d ≤ 3 := fun d ⟨u, G, h⟩ => h.dim
  obtain ⟨d0, h0⟩ := ex
  have hs := Nat.findGreatest_spec (P := fun d => ∃ u G, Y.Base d u G) (b d0 h0) h0
  obtain ⟨u, G, h⟩ := hs
  refine ⟨_, u, G, h, h.dim, fun u' G' h' => ?_⟩
  have := Nat.le_findGreatest (P := fun d => ∃ u G, Y.Base d u G) h'.dim ⟨u', G', h'⟩
  omega
end Ctx
end Shapes.Loeb
