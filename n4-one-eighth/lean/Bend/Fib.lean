import Bend.NS

/-!
# Uniform counting measures, projections of a set of members, null sets on slices
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

section general
variable {A M : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]

lemma loeb_ext {w w1 w2 : Wt A} (h : ∀ n a, w.v n a = w1.v n a + w2.v n a) : loeb w = loeb w1 + loeb w2 := by
  classical
  refine Measure.ext_of_generateFrom_of_iUnion (ints A) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · rintro _ ⟨S, rfl⟩
    rw [Measure.add_apply, loeb_int, loeb_int, loeb_int, ← ENNReal.ofReal_add (lcnt_nn _ _) (lcnt_nn _ _)]
    congr 1
    refine ulim_eq (((cnt_tendsto w1 S).add (cnt_tendsto w2 S)).congr fun n => ?_)
    unfold cnt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs; exacts [(h n a).symm, add_zero 0]

lemma loeb_mono {w w1 : Wt A} (h : ∀ n a, w1.v n a ≤ w.v n a) (T : Set (Pt A)) : loeb w1 T ≤ loeb w T := by
  let w2 : Wt A := ⟨fun n a => w.v n a - w1.v n a, fun n a => sub_nonneg.mpr (h n a), fun n => (sum_le_sum fun a _ => sub_le_self _ (w1.nn n a)).trans (w.le n)⟩
  rw [loeb_ext (w := w) (w1 := w1) (w2 := w2) fun n a => by simp [w2], Measure.add_apply]
  exact le_self_add

open Classical in
/-- image of weights -/
noncomputable def push (φ : ∀ n, M n → A n) (w : Wt M) : Wt A := ⟨fun n a => ∑ m, if φ n m = a then w.v n m else 0,
  fun n a => sum_nonneg fun m _ => by split_ifs; exacts [w.nn n m, le_rfl], fun n => by rw [sum_comm]; simpa using w.le n⟩

lemma loeb_push (φ : ∀ n, M n → A n) (w : Wt M) : (loeb w).map (mp φ) = loeb (push φ w) := by
  classical
  refine Measure.ext_of_generateFrom_of_iUnion (ints A) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · rintro _ ⟨S, rfl⟩
    rw [Measure.map_apply (meas_mp φ) (meas_int S)]
    have : mp φ ⁻¹' int S = int fun n => φ n ⁻¹' S n := rfl
    rw [this, loeb_int, loeb_int]
    congr 2; funext n
    simp only [cnt, push]
    have : ∀ a, (if a ∈ S n then ∑ m, (if φ n m = a then w.v n m else 0) else 0) = ∑ m, if φ n m = a then (if φ n m ∈ S n then w.v n m else 0) else 0 := fun a => by
      split_ifs with h
      · refine sum_congr rfl fun m _ => ?_
        by_cases e : φ n m = a
        · rw [if_pos e, if_pos e, e, if_pos h]
        · rw [if_neg e, if_neg e]
      · refine (sum_eq_zero fun m _ => ?_).symm
        by_cases e : φ n m = a
        · rw [if_pos e, e, if_neg h]
        · rw [if_neg e]
    simp only [this]
    rw [sum_comm]; simp

lemma loeb_push_le (φ : ∀ n, M n → A n) {w : Wt M} {w' : Wt A} (h : ∀ n a, (push φ w).v n a ≤ w'.v n a) (T : Set (Pt A)) : loeb w (mp φ ⁻¹' T) ≤ loeb w' T := by
  calc _ ≤ loeb w (mp φ ⁻¹' toMeasurable (loeb w') T) := measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
    _ = loeb (push φ w) (toMeasurable (loeb w') T) := by rw [← loeb_push, Measure.map_apply (meas_mp φ) (measurableSet_toMeasurable _ _)]
    _ ≤ loeb w' (toMeasurable (loeb w') T) := loeb_mono h _
    _ = _ := measure_toMeasurable _

/-- null on almost every slice = null -/
lemma Slices.null {wM : Wt M} {wA : Wt A} (H : Slices wM wA) {E : Set (Pt M)} (hE : MeasurableSet E) : loeb wM E = 0 ↔ ∀ᵐ a ∂(loeb wA), loeb (H.at a) E = 0 := by
  obtain ⟨h1, h2⟩ := H.fub hE
  rw [← h2, lintegral_eq_zero_iff h1]; rfl
lemma Slices.ae {wM : Wt M} {wA : Wt A} (H : Slices wM wA) {P : Pt M → Prop} (h : ∀ᵐ m ∂(loeb wM), P m) : ∀ᵐ a ∂(loeb wA), ∀ᵐ m ∂(loeb (H.at a)), P m := by
  have h1 : loeb wM (toMeasurable (loeb wM) {m | ¬ P m}) = 0 := by rw [measure_toMeasurable]; exact h
  filter_upwards [(H.null (measurableSet_toMeasurable _ _)).mp h1] with a ha
  exact measure_mono_null (subset_toMeasurable _ _) ha
end general

/-- `N n` = the size of the sets -/
structure Size where
  N : ℕ → ℕ
  pos : ∀ n, 0 < N n
  lim : Tendsto N atTop atTop

variable (Z : Size) {A B M : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]

/-- at most `N` points of weight `1/N` -/
noncomputable def uni (h : ∀ n, Fintype.card (A n) ≤ Z.N n) : Wt A := ⟨fun n _ => 1 / Z.N n, fun n _ => by positivity, fun n => by
  have p : (0 : ℝ) < Z.N n := by exact_mod_cast Z.pos n
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_le_one p]; exact_mod_cast h n⟩

/-- single points are null -/
lemma uni_point (h : ∀ n, Fintype.card (A n) ≤ Z.N n) (a : Pt A) : loeb (uni Z h) {b | ∀ᶠ n in (U : Filter ℕ), b n = a n} = 0 := by
  classical
  have : {b : Pt A | ∀ᶠ n in (U : Filter ℕ), b n = a n} = int fun n => {a n} := rfl
  rw [this, loeb_int, ENNReal.ofReal_eq_zero]
  refine (ulim_eq (x := 0) ?_).le
  have t : Tendsto (fun n => (1 : ℝ) / Z.N n) U (𝓝 0) := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Z.lim).mono_left U_le
  refine t.congr fun n => ?_
  simp only [cnt, uni, Set.mem_singleton_iff]
  simp

section fib
variable {π : ∀ n, M n → A n} {ψ : ∀ n, M n → B n} (hA : ∀ n, Fintype.card (A n) ≤ Z.N n) (hB : ∀ n, Fintype.card (B n) ≤ Z.N n)
  (inj : ∀ n m m', π n m = π n m' → ψ n m = ψ n m' → m = m')

include hA hB inj in
lemma card_M (n : ℕ) : Fintype.card (M n) ≤ Z.N n * Z.N n := by
  refine (Fintype.card_le_of_injective (fun m => (π n m, ψ n m)) fun m m' h => inj n m m' (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2).trans ?_
  rw [Fintype.card_prod]; exact Nat.mul_le_mul (hA n) (hB n)

/-- weights `1/N²` on the members -/
noncomputable def uniM (h : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n) : Wt M := ⟨fun n _ => 1 / (Z.N n * Z.N n), fun n _ => by positivity, fun n => by
  have p : (0 : ℝ) < Z.N n := by exact_mod_cast Z.pos n
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]; exact_mod_cast h n⟩

open Classical in
/-- members cut into slices by `π` -/
noncomputable def fib (π : ∀ n, M n → A n) (ψ : ∀ n, M n → B n) (hA : ∀ n, Fintype.card (A n) ≤ Z.N n) (hB : ∀ n, Fintype.card (B n) ≤ Z.N n)
    (inj : ∀ n m m', π n m = π n m' → ψ n m = ψ n m' → m = m') (hM : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n) : Slices (uniM Z hM) (uni Z hA) where
  s n a m := if π n m = a then 1 / Z.N n else 0
  nn n a m := by split_ifs <;> positivity
  le n a := by
    have p : (0 : ℝ) < Z.N n := by exact_mod_cast Z.pos n
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_le_one p]
    have : #(univ.filter fun m => π n m = a) ≤ Fintype.card (B n) := card_le_card_of_injOn (ψ n) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' h =>
      inj n m m' ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm) h
    exact_mod_cast this.trans (hB n)
  eq n m := by simp [uniM, uni]

variable (hM : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n)

/-- the slice at `a` lies over `a` -/
lemma fib_supp (a : Pt A) : ∀ᵐ m ∂(loeb ((fib Z π ψ hA hB inj hM).at a)), ∀ᶠ n in (U : Filter ℕ), π n (m n) = a n := by
  classical
  have : {m : Pt M | ¬ ∀ᶠ n in (U : Filter ℕ), π n (m n) = a n} = int fun n => {m | ¬ π n m = a n} := by
    ext m; simp only [Set.mem_setOf_eq, mem_int]; exact Ultrafilter.eventually_not.symm
  rw [ae_iff, this, loeb_int, ENNReal.ofReal_eq_zero]
  refine (ulim_eq (x := 0) (tendsto_const_nhds.congr fun n => ?_)).le
  refine (sum_eq_zero fun m _ => ?_).symm
  by_cases h : π n m = a n
  · rw [if_neg fun h' => h' h]
  · split_ifs <;> simp [fib, Slices.at, h]

/-- a slice projects injectively -/
lemma fib_le (a : Pt A) (T : Set (Pt B)) : loeb ((fib Z π ψ hA hB inj hM).at a) (mp ψ ⁻¹' T) ≤ loeb (uni Z hB) T := by
  classical
  refine loeb_push_le ψ (fun n b => ?_) T
  have p : (0 : ℝ) < Z.N n := by exact_mod_cast Z.pos n
  simp only [push, fib, Slices.at, uni]
  by_cases h : ∃ m, π n m = a n ∧ ψ n m = b
  · obtain ⟨m0, h1, h2⟩ := h
    rw [sum_eq_single_of_mem m0 (mem_univ _) fun m _ hm => ?_]
    · rw [if_pos h2, if_pos h1]
    · by_cases h3 : ψ n m = b
      · rw [if_pos h3, if_neg fun h4 => hm (inj n _ _ (h4.trans h1.symm) (h3.trans h2.symm))]
      · rw [if_neg h3]
  · push Not at h
    refine (sum_eq_zero fun m _ => ?_).le.trans (by positivity)
    by_cases h3 : ψ n m = b
    · rw [if_pos h3, if_neg fun h4 => h m h4 h3]
    · rw [if_neg h3]

/-- almost every member of `E` has a slice on which `E` is not null -/
lemma fib_pos {E : Set (Pt M)} (hE : MeasurableSet E) : ∀ᵐ m ∂(loeb (uniM Z hM)), m ∈ E → loeb ((fib Z π ψ hA hB inj hM).at (mp π m)) E ≠ 0 := by
  classical
  let H := fib Z π ψ hA hB inj hM
  have mE := (H.fub hE).1
  let Z0 : Set (Pt A) := {a | loeb (H.at a) E = 0}
  have mZ : MeasurableSet Z0 := mE (measurableSet_singleton 0)
  have m0 : MeasurableSet (E ∩ mp π ⁻¹' Z0) := hE.inter (meas_mp π mZ)
  have : loeb (uniM Z hM) (E ∩ mp π ⁻¹' Z0) = 0 := by
    rw [H.null m0]
    refine ae_of_all _ fun a => ?_
    by_cases ha : a ∈ Z0
    · exact measure_mono_null Set.inter_subset_left ha
    · refine measure_mono_null (t := {m | ¬ ∀ᶠ n in (U : Filter ℕ), π n (m n) = a n}) (fun m hm h => ha ?_) (fib_supp Z hA hB inj hM a)
      have e : H.at (mp π m) = H.at (mp π m) := rfl
      -- the weights agree along `U`
      have : loeb (H.at a) E = loeb (H.at (mp π m)) E := by
        have : loeb (H.at a) = loeb (H.at (mp π m)) := by
          refine Measure.ext_of_generateFrom_of_iUnion (ints M) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
          · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
          · rintro _ ⟨S, rfl⟩
            rw [loeb_int, loeb_int]; congr 1
            refine ulim_congr ?_
            filter_upwards [h] with n hn
            simp only [cnt, Slices.at]
            rw [show mp π m n = a n from hn]
        rw [this]
      exact this.trans hm.2
  rw [ae_iff]
  refine measure_mono_null (fun m hm => ?_) this
  simp only [Set.mem_setOf_eq, Classical.not_imp, not_not] at hm
  exact hm

/-- equal base points: equal slices -/
lemma fib_congr {a a' : Pt A} (h : ∀ᶠ n in (U : Filter ℕ), a n = a' n) : loeb ((fib Z π ψ hA hB inj hM).at a) = loeb ((fib Z π ψ hA hB inj hM).at a') := by
  refine Measure.ext_of_generateFrom_of_iUnion (ints M) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · rintro _ ⟨S, rfl⟩
    rw [loeb_int, loeb_int]; congr 1
    refine ulim_congr ?_
    filter_upwards [h] with n hn
    simp only [cnt, Slices.at]; rw [hn]

include hA inj in
/-- **classes**: if for members in `E` the second corner lies in a set that depends on the first corner only, this set is not null for almost all members of `E` -/
lemma cls {E : Set (Pt M)} (hE : MeasurableSet E) (T : Pt A → Set (Pt B)) (hT : ∀ m ∈ E, ∀ a, (∀ᶠ n in (U : Filter ℕ), π n (m n) = a n) → mp ψ m ∈ T a) :
    ∀ᵐ m ∂(loeb (uniM Z hM)), m ∈ E → loeb (uni Z hB) (T (mp π m)) ≠ 0 := by
  filter_upwards [fib_pos Z hA hB inj hM hE] with m h hm h0
  refine h hm ?_
  have h1 := fib_le Z hA hB inj hM (mp π m) (T (mp π m))
  rw [h0, nonpos_iff_eq_zero] at h1
  refine measure_mono_null (fun m' hm' => ?_) (measure_union_null h1 (fib_supp Z hA hB inj hM (mp π m)))
  by_cases h2 : ∀ᶠ n in (U : Filter ℕ), π n (m' n) = mp π m n
  · exact Or.inl (hT m' hm' _ h2)
  · exact Or.inr h2
end fib
end Shapes.Loeb
#print axioms Shapes.Loeb.cls
