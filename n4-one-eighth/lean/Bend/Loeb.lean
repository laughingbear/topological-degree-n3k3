import Mathlib

/-!
# Counting measures on "infinitely large" finite sets (Loeb measure), for P1080

`U` = a fixed ultrafilter on `ℕ` that contains no finite set. A point of the limit set is a sequence of points; a set is internal if it is given by a sequence of sets.
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

noncomputable abbrev U : Ultrafilter ℕ := hyperfilter ℕ
lemma U_le : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

/-- points of the limit set -/
def Pt (A : ℕ → Type) := ∀ n, A n

variable {A B : ℕ → Type}

/-- the internal set given by the sets `S n` -/
def int (S : ∀ n, Set (A n)) : Set (Pt A) := {a | ∀ᶠ n in (U : Filter ℕ), a n ∈ S n}

lemma mem_int {S : ∀ n, Set (A n)} {a : Pt A} : a ∈ int S ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ S n := Iff.rfl

lemma int_union (S T : ∀ n, Set (A n)) : int S ∪ int T = int fun n => S n ∪ T n := by
  ext a; simp only [Set.mem_union, mem_int]; exact Ultrafilter.eventually_or.symm
lemma int_inter (S T : ∀ n, Set (A n)) : int S ∩ int T = int fun n => S n ∩ T n := by
  ext a; simp only [Set.mem_inter_iff, mem_int]; exact eventually_and.symm
lemma int_compl (S : ∀ n, Set (A n)) : (int S)ᶜ = int fun n => (S n)ᶜ := by
  ext a; simp only [Set.mem_compl_iff, mem_int]; exact Ultrafilter.eventually_not.symm
lemma int_diff (S T : ∀ n, Set (A n)) : int S \ int T = int fun n => S n \ T n := by
  rw [Set.diff_eq, int_compl, int_inter]; rfl
lemma int_univ : int (fun n => (Set.univ : Set (A n))) = Set.univ := by ext a; simp [mem_int]
lemma int_empty : int (fun n => (∅ : Set (A n))) = ∅ := by
  ext a; simp only [mem_int, Set.mem_empty_iff_false, iff_false]
  intro h; obtain ⟨n, hn⟩ := h.exists; exact hn

section
variable [∀ n, Nonempty (A n)]

/-- **saturation** -/
lemma sat (S : ℕ → ∀ n, Set (A n)) (h : ∀ k, ∀ᶠ n in (U : Filter ℕ), ∃ a, ∀ j ≤ k, a ∈ S j n) : ∃ a : Pt A, ∀ k, a ∈ int (S k) := by
  classical
  let P : ℕ → ℕ → Prop := fun n k => ∃ a, ∀ j ≤ k, a ∈ S j n
  let K : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have : ∀ n, ∃ a : A n, P n (K n) → ∀ j ≤ K n, a ∈ S j n := fun n => by
    by_cases hp : P n (K n)
    · obtain ⟨a, ha⟩ := hp; exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hp⟩
  choose a ha using this
  refine ⟨a, fun k => ?_⟩
  filter_upwards [h k, U_le (eventually_ge_atTop k)] with n h1 h2
  have h3 : k ≤ K n := Nat.le_findGreatest h2 h1
  exact ha n (Nat.findGreatest_spec (P := P n) h2 h1) k h3

lemma int_sub {S T : ∀ n, Set (A n)} (h : int S ⊆ int T) : ∀ᶠ n in (U : Filter ℕ), S n ⊆ T n := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have : ∀ n, ∃ a : A n, ¬ S n ⊆ T n → a ∈ S n ∧ a ∉ T n := fun n => by
    by_cases hh : S n ⊆ T n
    · exact ⟨Classical.arbitrary _, fun h => absurd hh h⟩
    · obtain ⟨a, h1, h2⟩ := Set.not_subset.mp hh; exact ⟨a, fun _ => ⟨h1, h2⟩⟩
  choose a ha using this
  have h1 : a ∈ int S := by filter_upwards [hc] with n hn using (ha n hn).1
  have h2 := h h1
  obtain ⟨n, h3, h4⟩ := (hc.and h2).exists
  exact (ha n h3).2 h4

lemma int_eq {S T : ∀ n, Set (A n)} (h : int S = int T) : ∀ᶠ n in (U : Filter ℕ), S n = T n := by
  filter_upwards [int_sub h.subset, int_sub h.superset] with n h1 h2 using h1.antisymm h2
end

/-- the limit along `U` -/
noncomputable def ulim (f : ℕ → ℝ) : ℝ := limUnder (U : Filter ℕ) f

lemma ulim_spec {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in (U : Filter ℕ), |f n| ≤ C) : Tendsto f U (𝓝 (ulim f)) := by
  have : ∃ x ∈ Set.Icc (-C) C, Tendsto f U (𝓝 x) := by
    refine isCompact_Icc.ultrafilter_le_nhds (U.map f) ?_
    rw [le_principal_iff]
    exact h.mono fun n hn => abs_le.mp hn
  obtain ⟨x, _, hx⟩ := this
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma ulim_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f U (𝓝 x)) : ulim f = x := h.limUnder_eq

/-- weights on the sets `A n`, of total at most `1` -/
structure Wt (A : ℕ → Type) [∀ n, Fintype (A n)] where
  v : ∀ n, A n → ℝ
  nn : ∀ n a, 0 ≤ v n a
  le : ∀ n, ∑ a, v n a ≤ 1

variable [∀ n, Fintype (A n)]

open Classical in
/-- the weight of a set -/
noncomputable def cnt (w : Wt A) (S : ∀ n, Set (A n)) (n : ℕ) : ℝ := ∑ a, if a ∈ S n then w.v n a else 0

lemma cnt_nn (w : Wt A) (S) (n) : 0 ≤ cnt w S n := by
  classical
  exact sum_nonneg fun a _ => by split_ifs; exacts [w.nn n a, le_rfl]
lemma cnt_mono (w : Wt A) {S T : ∀ n, Set (A n)} {n} (h : S n ⊆ T n) : cnt w S n ≤ cnt w T n := by
  classical
  refine sum_le_sum fun a _ => ?_
  by_cases h1 : a ∈ S n
  · simp [h1, h h1]
  · rw [if_neg h1]; split_ifs; exacts [w.nn n a, le_rfl]
lemma cnt_le (w : Wt A) (S) (n) : cnt w S n ≤ 1 := by
  classical
  refine (sum_le_sum fun a _ => ?_).trans (w.le n)
  split_ifs; exacts [le_rfl, w.nn n a]
lemma cnt_abs (w : Wt A) (S) (n) : |cnt w S n| ≤ 1 := by rw [abs_of_nonneg (cnt_nn w S n)]; exact cnt_le w S n
lemma cnt_union (w : Wt A) {S T : ∀ n, Set (A n)} {n} (h : Disjoint (S n) (T n)) : cnt w (fun n => S n ∪ T n) n = cnt w S n + cnt w T n := by
  classical
  unfold cnt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h1 : a ∈ S n
  · have h2 : a ∉ T n := Set.disjoint_left.mp h h1
    simp [h1, h2]
  · simp [h1]
lemma cnt_congr (w : Wt A) {S T : ∀ n, Set (A n)} {n} (h : S n = T n) : cnt w S n = cnt w T n := by unfold cnt; rw [h]
lemma cnt_tendsto (w : Wt A) (S) : Tendsto (cnt w S) U (𝓝 (ulim (cnt w S))) := ulim_spec (C := 1) (Eventually.of_forall (cnt_abs w S))
lemma lcnt_nn (w : Wt A) (S) : 0 ≤ ulim (cnt w S) := ge_of_tendsto' (cnt_tendsto w S) (cnt_nn w S)
lemma lcnt_le (w : Wt A) (S) : ulim (cnt w S) ≤ 1 := le_of_tendsto' (cnt_tendsto w S) (cnt_le w S)

/-- the internal sets -/
def ints (A : ℕ → Type) : Set (Set (Pt A)) := {s | ∃ S, s = int S}

instance : MeasurableSpace (Pt A) := MeasurableSpace.generateFrom (ints A)

omit [∀ n, Fintype (A n)] in
lemma meas_int (S : ∀ n, Set (A n)) : MeasurableSet (int S) := MeasurableSpace.measurableSet_generateFrom ⟨S, rfl⟩

omit [∀ n, Fintype (A n)] in
lemma ring_ints : IsSetRing (ints A) where
  empty_mem := ⟨_, int_empty.symm⟩
  union_mem := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, int_union S T⟩
  sdiff_mem := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, int_diff S T⟩

variable [∀ n, Nonempty (A n)]

open Classical in
noncomputable def con0 (w : Wt A) (s : Set (Pt A)) : ℝ≥0∞ := if h : s ∈ ints A then ENNReal.ofReal (ulim (cnt w h.choose)) else 0

lemma ulim_congr {f g : ℕ → ℝ} (h : ∀ᶠ n in (U : Filter ℕ), f n = g n) : ulim f = ulim g := by
  unfold ulim limUnder; rw [map_congr h]

lemma con0_int (w : Wt A) (S : ∀ n, Set (A n)) : con0 w (int S) = ENNReal.ofReal (ulim (cnt w S)) := by
  have h : int S ∈ ints A := ⟨S, rfl⟩
  rw [con0, dif_pos h]
  congr 1
  refine ulim_congr ?_
  filter_upwards [int_eq h.choose_spec] with n hn using cnt_congr w hn.symm

noncomputable def con (w : Wt A) : AddContent ℝ≥0∞ (ints A) := ring_ints.addContent_of_union (con0 w)
  (by rw [← int_empty, con0_int]
      have : cnt w (fun n => (∅ : Set (A n))) = fun _ => 0 := by funext n; simp [cnt]
      rw [this, ulim_eq tendsto_const_nhds, ENNReal.ofReal_zero])
  (by
    rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩ hd
    rw [int_union, con0_int, con0_int, con0_int, ← ENNReal.ofReal_add (lcnt_nn w S) (lcnt_nn w T)]
    congr 1
    refine ulim_eq (((cnt_tendsto w S).add (cnt_tendsto w T)).congr' ?_)
    have h : int (fun n => S n ∩ T n) = int fun n => (∅ : Set (A n)) := by rw [← int_inter, int_empty]; exact Set.disjoint_iff_inter_eq_empty.mp hd
    filter_upwards [int_eq h] with n hn
    exact (cnt_union w (Set.disjoint_iff_inter_eq_empty.mpr hn)).symm)

lemma con_int (w : Wt A) (S : ∀ n, Set (A n)) : con w (int S) = ENNReal.ofReal (ulim (cnt w S)) := con0_int w S

lemma con_sub (w : Wt A) : (con w).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum ring_ints fun f hf hU hd => ?_
  refine addContent_iUnion_eq_sum_of_tendsto_zero ring_ints (con w) (by rintro _ ⟨S, rfl⟩; rw [con_int]; exact ENNReal.ofReal_ne_top) ?_ hf hU hd
  intro s hs anti emp
  choose S hS using hs
  obtain ⟨k, hk⟩ : ∃ k, s k = ∅ := by
    by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := sat S fun k => by
      obtain ⟨a, ha⟩ := hc k
      have : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in (U : Filter ℕ), a n ∈ S j n := fun j hj => by
        have := anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ha; rw [hS] at this; exact this
      filter_upwards [(Filter.eventually_all_finset _).mpr this] with n hn
      exact ⟨a n, fun j hj => hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
    have : a ∈ ⋂ n, s n := Set.mem_iInter.mpr fun k => by rw [hS]; exact ha k
    rw [emp] at this; exact this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  have : s j = ∅ := Set.subset_empty_iff.mp ((anti hj).trans hk.subset)
  rw [this]; simp

/-- **the measure** -/
noncomputable def loeb (w : Wt A) : Measure (Pt A) := (con w).measure ring_ints.isSetSemiring le_rfl (con_sub w)

lemma loeb_int (w : Wt A) (S : ∀ n, Set (A n)) : loeb w (int S) = ENNReal.ofReal (ulim (cnt w S)) := by
  rw [← con_int]; exact (con w).measure_eq ring_ints.isSetSemiring rfl (con_sub w) ⟨S, rfl⟩

lemma loeb_le_one (w : Wt A) : loeb w Set.univ ≤ 1 := by
  rw [← int_univ, loeb_int]; exact ENNReal.ofReal_le_one.mpr (lcnt_le w _)

instance (w : Wt A) : IsFiniteMeasure (loeb w) := ⟨(loeb_le_one w).trans_lt ENNReal.one_lt_top⟩

lemma loeb_real (w : Wt A) (S : ∀ n, Set (A n)) : (loeb w).real (int S) = ulim (cnt w S) := by
  rw [Measure.real, loeb_int, ENNReal.toReal_ofReal (lcnt_nn w S)]

/-! ### integrals of internal functions -/
omit [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] in
lemma ulim_meas (f : ∀ n, A n → ℝ) (h0 : ∀ n a, 0 ≤ f n a) (h1 : ∀ n a, f n a ≤ 1) : Measurable fun a : Pt A => ulim fun n => f n (a n) := by
  refine measurable_of_Ioi fun q => ?_
  have ab : ∀ a : Pt A, Tendsto (fun n => f n (a n)) U (𝓝 (ulim fun n => f n (a n))) := fun a =>
    ulim_spec (C := 1) (Eventually.of_forall fun n => by rw [abs_of_nonneg (h0 _ _)]; exact h1 _ _)
  have : (fun a : Pt A => ulim fun n => f n (a n)) ⁻¹' Set.Ioi q = ⋃ r : {r : ℚ // q < r}, int fun n => {a | (r.1 : ℝ) ≤ f n a} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, mem_int, Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn h
      exact ⟨⟨r, r1⟩, ((ab a).eventually (lt_mem_nhds r2)).mono fun n hn => hn.le⟩
    · rintro ⟨⟨r, r1⟩, h⟩
      exact lt_of_lt_of_le r1 (ge_of_tendsto (ab a) h)
  rw [this]
  exact MeasurableSet.iUnion fun r => meas_int _

set_option maxHeartbeats 1000000 in
lemma ulim_integral (w : Wt A) (f : ∀ n, A n → ℝ) (h0 : ∀ n a, 0 ≤ f n a) (h1 : ∀ n a, f n a ≤ 1) :
    ∫ a : Pt A, (ulim fun n => f n (a n)) ∂(loeb w) = ulim fun n => ∑ a, w.v n a * f n a := by
  classical
  have ab : ∀ a : Pt A, Tendsto (fun n => f n (a n)) U (𝓝 (ulim fun n => f n (a n))) := fun a =>
    ulim_spec (C := 1) (Eventually.of_forall fun n => by rw [abs_of_nonneg (h0 _ _)]; exact h1 _ _)
  have sb : ∀ n, |∑ a, w.v n a * f n a| ≤ 1 := fun n => by
    rw [abs_of_nonneg (sum_nonneg fun a _ => mul_nonneg (w.nn n a) (h0 n a))]
    exact (sum_le_sum fun a _ => mul_le_of_le_one_right (w.nn n a) (h1 n a)).trans (w.le n)
  have sl := ulim_spec (C := 1) (Eventually.of_forall sb)
  have F0 : ∀ a : Pt A, 0 ≤ ulim fun n => f n (a n) := fun a => ge_of_tendsto' (ab a) fun n => h0 _ _
  have F1 : ∀ a : Pt A, (ulim fun n => f n (a n)) ≤ 1 := fun a => le_of_tendsto' (ab a) fun n => h1 _ _
  have Fi : Integrable (fun a : Pt A => ulim fun n => f n (a n)) (loeb w) := by
    refine Integrable.of_bound (ulim_meas f h0 h1).aestronglyMeasurable 1 (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (F0 a)]; exact F1 a
  have key : ∀ K : ℕ, 0 < K → |(∫ a : Pt A, (ulim fun n => f n (a n)) ∂(loeb w)) - ulim fun n => ∑ a, w.v n a * f n a| ≤ 1 / K := fun K hK => by
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    let L : ℕ → ∀ n, Set (A n) := fun j n => {a | ⌊K * f n a⌋₊ = j}
    let s : Pt A → ℝ := fun a => ∑ j ∈ range (K + 1), (j / K : ℝ) * (int (L j)).indicator 1 a
    have fl : ∀ n a, ((⌊K * f n a⌋₊ : ℕ) : ℝ) / K ≤ f n a ∧ f n a ≤ ((⌊K * f n a⌋₊ : ℕ) : ℝ) / K + 1 / K := fun n a => by
      have p : 0 ≤ K * f n a := mul_nonneg K0.le (h0 n a)
      constructor
      · rw [div_le_iff₀ K0, mul_comm (f n a)]; exact Nat.floor_le p
      · rw [← add_div, le_div_iff₀ K0, mul_comm (f n a)]; exact (Nat.lt_floor_add_one _).le
    have fr : ∀ n a, ⌊K * f n a⌋₊ ∈ range (K + 1) := fun n a => by
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
      exact mul_le_of_le_one_right K0.le (h1 n a)
    have sF : ∀ a, s a ≤ (ulim fun n => f n (a n)) ∧ (ulim fun n => f n (a n)) ≤ s a + 1 / K := fun a => by
      obtain ⟨j0, hj0⟩ : ∃ j, a ∈ int (L j) := by
        by_contra hc
        push Not at hc
        have : ∀ j ∈ range (K + 1), ∀ᶠ n in (U : Filter ℕ), a n ∉ L j n := fun j _ => Ultrafilter.eventually_not.mpr (hc j)
        obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).mpr this).exists
        exact hn _ (fr n (a n)) rfl
      have un : ∀ j, a ∈ int (L j) → j = j0 := fun j hj => by
        obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and hj hj0).exists
        exact h1.symm.trans h2
      have j0m : j0 ∈ range (K + 1) := by
        obtain ⟨n, hn⟩ := (show ∀ᶠ n in (U : Filter ℕ), a n ∈ L j0 n from hj0).exists
        have := fr n (a n); rwa [show ⌊K * f n (a n)⌋₊ = j0 from hn] at this
      have e : s a = j0 / K := by
        simp only [s]
        rw [sum_eq_single_of_mem j0 j0m fun j _ hj => by rw [Set.indicator_of_notMem fun h => hj (un j h), mul_zero], Set.indicator_of_mem hj0]; simp
      rw [e]
      constructor
      · refine ge_of_tendsto (ab a) ?_
        filter_upwards [(show ∀ᶠ n in (U : Filter ℕ), a n ∈ L j0 n from hj0)] with n hn
        have := (fl n (a n)).1; rwa [show ⌊K * f n (a n)⌋₊ = j0 from hn] at this
      · refine le_of_tendsto (ab a) ?_
        filter_upwards [(show ∀ᶠ n in (U : Filter ℕ), a n ∈ L j0 n from hj0)] with n hn
        have := (fl n (a n)).2; rwa [show ⌊K * f n (a n)⌋₊ = j0 from hn] at this
    have si : ∀ j ∈ range (K + 1), Integrable (fun a => (j / K : ℝ) * (int (L j)).indicator (1 : Pt A → ℝ) a) (loeb w) := fun j _ =>
      ((integrable_const (1 : ℝ)).indicator (meas_int _)).const_mul _
    have sI : ∫ a, s a ∂(loeb w) = ∑ j ∈ range (K + 1), (j / K : ℝ) * ulim (cnt w (L j)) := by
      simp only [s]
      rw [integral_finsetSum _ si]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator_one (meas_int _), loeb_real]
    have sIi : Integrable s (loeb w) := integrable_finsetSum _ si
    have i1 : ∫ a, s a ∂(loeb w) ≤ ∫ a : Pt A, (ulim fun n => f n (a n)) ∂(loeb w) := integral_mono sIi Fi fun a => (sF a).1
    have i2 : ∫ a : Pt A, (ulim fun n => f n (a n)) ∂(loeb w) ≤ (∫ a, s a ∂(loeb w)) + 1 / K := by
      refine (integral_mono Fi (sIi.add (integrable_const (1 / K : ℝ)) : Integrable (fun a => s a + (1 / K : ℝ)) (loeb w)) fun a => (sF a).2).trans ?_
      have : ∫ a, (s a + (1 / K : ℝ)) ∂(loeb w) = (∫ a, s a ∂(loeb w)) + ∫ _a : Pt A, (1 / K : ℝ) ∂(loeb w) := integral_add sIi (integrable_const _)
      refine this.le.trans ?_
      rw [integral_const, smul_eq_mul]
      have : (loeb w).real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact loeb_le_one w)
      have := mul_le_mul_of_nonneg_right this (one_div_pos.mpr K0).le
      linarith
    -- the same for the finite sums
    have t : Tendsto (fun n => ∑ j ∈ range (K + 1), (j / K : ℝ) * cnt w (L j) n) U (𝓝 (∑ j ∈ range (K + 1), (j / K : ℝ) * ulim (cnt w (L j)))) :=
      tendsto_finsetSum _ fun j _ => (cnt_tendsto w (L j)).const_mul _
    have te : ∀ n, ∑ j ∈ range (K + 1), (j / K : ℝ) * cnt w (L j) n = ∑ a, w.v n a * (((⌊K * f n a⌋₊ : ℕ) : ℝ) / K) := fun n => by
      simp only [cnt, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single_of_mem _ (fr n a) fun j _ hj => by rw [if_neg fun h => hj h.symm, mul_zero], if_pos (show a ∈ L ⌊K * f n a⌋₊ n from rfl), mul_comm]
    have j1 : (∑ j ∈ range (K + 1), (j / K : ℝ) * ulim (cnt w (L j))) ≤ ulim fun n => ∑ a, w.v n a * f n a := by
      refine le_of_tendsto_of_tendsto' t sl fun n => ?_
      rw [te]; exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (fl n a).1 (w.nn n a)
    have j2 : (ulim fun n => ∑ a, w.v n a * f n a) ≤ (∑ j ∈ range (K + 1), (j / K : ℝ) * ulim (cnt w (L j))) + 1 / K := by
      refine le_of_tendsto_of_tendsto' sl (t.add_const _) fun n => ?_
      rw [te]
      calc _ ≤ ∑ a, (w.v n a * (((⌊K * f n a⌋₊ : ℕ) : ℝ) / K) + w.v n a * (1 / K)) := sum_le_sum fun a _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (fl n a).2 (w.nn n a)
        _ = _ := by rw [sum_add_distrib, ← sum_mul]
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right (w.le n) (one_div_pos.mpr K0).le; linarith
    rw [abs_le]; constructor <;> linarith
  have : |(∫ a : Pt A, (ulim fun n => f n (a n)) ∂(loeb w)) - ulim fun n => ∑ a, w.v n a * f n a| ≤ 0 := by
    refine ge_of_tendsto (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_
    filter_upwards [eventually_gt_atTop 0] with K hK using key K hK
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-! ### slices (Fubini) -/
variable {M : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]

/-- weights on `M` cut into slices over `A` -/
structure Slices (wM : Wt M) (wA : Wt A) where
  s : ∀ n, A n → M n → ℝ
  nn : ∀ n a m, 0 ≤ s n a m
  le : ∀ n a, ∑ m, s n a m ≤ 1
  eq : ∀ n m, wM.v n m = ∑ a, wA.v n a * s n a m

variable {wM : Wt M} {wA : Wt A}

/-- the measure on the slice at `a` -/
def Slices.at (K : Slices wM wA) (a : Pt A) : Wt M := ⟨fun n => K.s n (a n), fun n => K.nn n _, fun n => K.le n _⟩

/-- **Fubini** -/
theorem Slices.fub (K : Slices wM wA) {E : Set (Pt M)} (hE : MeasurableSet E) :
    Measurable (fun a => loeb (K.at a) E) ∧ ∫⁻ a, loeb (K.at a) E ∂(loeb wA) = loeb wM E := by
  classical
  have base : ∀ S : ∀ n, Set (M n), Measurable (fun a => loeb (K.at a) (int S)) ∧ ∫⁻ a, loeb (K.at a) (int S) ∂(loeb wA) = loeb wM (int S) := fun S => by
    let f : ∀ n, A n → ℝ := fun n a => ∑ m, if m ∈ S n then K.s n a m else 0
    have h0 : ∀ n a, 0 ≤ f n a := fun n a => sum_nonneg fun m _ => by split_ifs; exacts [K.nn n a m, le_rfl]
    have h1 : ∀ n a, f n a ≤ 1 := fun n a => (sum_le_sum fun m _ => by split_ifs; exacts [le_rfl, K.nn n a m]).trans (K.le n a)
    have e : ∀ a : Pt A, loeb (K.at a) (int S) = ENNReal.ofReal (ulim fun n => f n (a n)) := fun a => loeb_int _ _
    simp only [e]
    have mf := ulim_meas f h0 h1
    refine ⟨mf.ennreal_ofReal, ?_⟩
    have ab : ∀ a : Pt A, Tendsto (fun n => f n (a n)) U (𝓝 (ulim fun n => f n (a n))) := fun a =>
      ulim_spec (C := 1) (Eventually.of_forall fun n => by rw [abs_of_nonneg (h0 _ _)]; exact h1 _ _)
    have F0 : ∀ a : Pt A, 0 ≤ ulim fun n => f n (a n) := fun a => ge_of_tendsto' (ab a) fun n => h0 _ _
    have F1 : ∀ a : Pt A, (ulim fun n => f n (a n)) ≤ 1 := fun a => le_of_tendsto' (ab a) fun n => h1 _ _
    have Fi : Integrable (fun a : Pt A => ulim fun n => f n (a n)) (loeb wA) := by
      refine Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (F0 a)]; exact F1 a
    rw [← ofReal_integral_eq_lintegral_ofReal Fi (ae_of_all _ F0), ulim_integral wA f h0 h1, loeb_int]
    congr 2; funext n
    simp only [f, cnt, K.eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    split_ifs
    · rfl
    · simp
  refine MeasurableSpace.induction_on_inter (C := fun E _ => Measurable (fun a => loeb (K.at a) E) ∧ ∫⁻ a, loeb (K.at a) E ∂(loeb wA) = loeb wM E) rfl ?_ ?_ ?_ ?_ ?_ E hE
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · simp
  · rintro _ ⟨S, rfl⟩; exact base S
  · intro t ht ⟨h1, h2⟩
    have hu := base fun n => Set.univ
    rw [int_univ] at hu
    have e : ∀ a, loeb (K.at a) tᶜ = loeb (K.at a) Set.univ - loeb (K.at a) t := fun a => measure_compl ht (measure_ne_top _ _)
    simp only [e]
    refine ⟨hu.1.sub h1, ?_⟩
    rw [lintegral_sub h1 (by rw [h2]; exact measure_ne_top _ _) (ae_of_all _ fun a => measure_mono (Set.subset_univ _)), hu.2, h2, measure_compl ht (measure_ne_top _ _)]
  · intro f hd hf h
    have e : ∀ a, loeb (K.at a) (⋃ i, f i) = ∑' i, loeb (K.at a) (f i) := fun a => measure_iUnion hd hf
    simp only [e]
    refine ⟨Measurable.tsum fun i => (h i).1, ?_⟩
    rw [lintegral_tsum fun i => (h i).1.aemeasurable, measure_iUnion hd hf]
    exact tsum_congr fun i => (h i).2
end Shapes.Loeb
#print axioms Shapes.Loeb.Slices.fub
