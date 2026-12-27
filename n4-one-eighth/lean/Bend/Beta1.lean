import Bend.Alpha
import Bend.Approx

/-!
# P1080, section 6, step 1: for hubs of type (beta) one form has values of one size on a dense part
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- a non-null set can be made smaller so that a property that holds almost everywhere holds everywhere -/
lemma trim {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α} (hE : MeasurableSet E) (h0 : μ E ≠ 0) {P : α → Prop} (h : ∀ᵐ m ∂μ, m ∈ E → P m) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ μ E' ≠ 0 ∧ ∀ m ∈ E', P m := by
  let N := toMeasurable μ {m | ¬ (m ∈ E → P m)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact h
  refine ⟨E \ N, Set.sdiff_subset, hE.diff (measurableSet_toMeasurable _ _), by rwa [measure_sdiff_null hN], fun m hm => ?_⟩
  by_contra hc
  exact hm.2 (subset_toMeasurable _ _ fun h' => hc (h' hm.1))

lemma exists_nonnull {α ι : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α} {E : Set α} (h0 : μ E ≠ 0) (F : ι → Set α) (h : E ⊆ ⋃ i, F i) : ∃ i, μ (E ∩ F i) ≠ 0 := by
  by_contra hc; push Not at hc
  refine h0 (measure_mono_null (fun m hm => ?_) (measure_iUnion_null hc))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hm)
  exact Set.mem_iUnion.mpr ⟨i, hm, hi⟩

/-! ### balls in `K` -/
def Bal (c D : K) : Set K := {z | s D < s (z - c)}

lemma Bal.lam (c D c' D' : K) : Bal c D ⊆ Bal c' D' ∨ Bal c' D' ⊆ Bal c D ∨ Disjoint (Bal c D) (Bal c' D') := by
  by_cases h : Disjoint (Bal c D) (Bal c' D')
  · exact Or.inr (Or.inr h)
  obtain ⟨z0, h1, h2⟩ := Set.not_disjoint_iff.mp h
  have key : ∀ c D c' D', z0 ∈ Bal c D → z0 ∈ Bal c' D' → s D ≤ s D' → Bal c' D' ⊆ Bal c D := fun c D c' D' h1 h2 h3 z hz => by
    show s D < s (z - c)
    have : z - c = ((z - c') - (z0 - c')) + (z0 - c) := by ring
    rw [this]; exact s_add' (s_sub' (h3.trans_lt hz) (h3.trans_lt h2)) h1
  rcases le_total (s D) (s D') with h3 | h3
  · exact Or.inr (Or.inl (key _ _ _ _ h1 h2 h3))
  · exact Or.inl (key _ _ _ _ h2 h1 h3)

/-- a quantile between two balls with the same centre -/
lemma Qu.ring {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] {μ : Measure (Pt A)} {g : Pt A → K} {c : ℕ → K} (h : Qu μ g c) (p : K) {t t' : ArchimedeanClass K} (ht : t' ≠ ⊤)
    (h0 : μ {a | t < s (g a - p) ∧ s (g a - p) ≤ t'} ≠ 0) : ∃ l, t < s (c l - p) ∧ s (c l - p) ≤ t' := by
  have cov : {a | t < s (g a - p) ∧ s (g a - p) ≤ t'} ⊆ g ⁻¹' {z | p < z ∧ t < s (z - p) ∧ s (z - p) ≤ t'} ∪ g ⁻¹' {z | z < p ∧ t < s (z - p) ∧ s (z - p) ≤ t'} := fun a ha => by
    rcases lt_trichotomy (g a) p with h1 | h1 | h1
    · exact Or.inr ⟨h1, ha⟩
    · refine absurd ha.2 ?_
      rw [h1, sub_self, s_top.mpr rfl]; exact fun h => ht (top_le_iff.mp h)
    · exact Or.inl ⟨h1, ha⟩
  have : μ (g ⁻¹' {z | p < z ∧ t < s (z - p) ∧ s (z - p) ≤ t'}) ≠ 0 ∨ μ (g ⁻¹' {z | z < p ∧ t < s (z - p) ∧ s (z - p) ≤ t'}) ≠ 0 := by
    by_contra hc; push Not at hc
    exact h0 (measure_mono_null cov (measure_union_null hc.1 hc.2))
  rcases this with h1 | h1
  · obtain ⟨l, hl⟩ := h _ ⟨fun x hx y hy z hz => by
      have hz1 : p < z := hx.1.trans_le hz.1
      refine ⟨hz1, hy.2.1.trans_le (s_le_of_abs ?_), le_trans (s_le_of_abs ?_) hx.2.2⟩
      · rw [abs_of_pos (sub_pos.mpr hy.1), abs_of_pos (sub_pos.mpr hz1)]; linarith [hz.2]
      · rw [abs_of_pos (sub_pos.mpr hx.1), abs_of_pos (sub_pos.mpr hz1)]; linarith [hz.1]⟩ h1
    exact ⟨l, hl.2⟩
  · obtain ⟨l, hl⟩ := h _ ⟨fun x hx y hy z hz => by
      have hz1 : z < p := lt_of_le_of_lt hz.2 hy.1
      refine ⟨hz1, hx.2.1.trans_le (s_le_of_abs ?_), le_trans (s_le_of_abs ?_) hy.2.2⟩
      · rw [abs_of_neg (sub_neg.mpr hx.1), abs_of_neg (sub_neg.mpr hz1)]; linarith [hz.1]
      · rw [abs_of_neg (sub_neg.mpr hy.1), abs_of_neg (sub_neg.mpr hz1)]; linarith [hz.2]⟩ h1
    exact ⟨l, hl.2⟩

namespace Sys
variable (Y : Sys)

/-- far larger than `t` at the crossing point: far larger at the hub -/
lemma Near.large {rs rx t : K} (h : Near rs rx t) (t0 : t ≠ 0) (h1 : s rs < s t) : s rx < s t := by
  rw [s_lt] at h1 ⊢
  intro k
  have tp : 0 < |t| := abs_pos.mpr t0
  have h2 := h1 (k + 1)
  push_cast at h2
  have c1 : (((k : ℚ) + 1 : ℚ) : K) = (k : K) + 1 := by push_cast; rfl
  have c2 : ((-((k : ℚ) + 1) : ℚ) : K) = -((k : K) + 1) := by push_cast; rfl
  have k0 : (0 : K) ≤ k := by positivity
  have r0 : 0 < |rs| := lt_of_le_of_lt (by positivity) h2
  have key : ((k : K) + 1) * |t| ≤ |rx| := by
    rcases lt_or_gt_of_ne (abs_pos.mp r0) with r1 | r1 <;> rcases lt_or_gt_of_ne t0 with hn | hp
    · rw [abs_of_neg r1, abs_of_neg hn] at h2; rw [abs_of_neg hn]
      have := h.lt ((k : ℚ) + 1) (by rw [c1]; linarith)
      rw [c1] at this; exact (by linarith : _ ≤ -rx).trans (neg_le_abs _)
    · rw [abs_of_neg r1, abs_of_pos hp] at h2; rw [abs_of_pos hp]
      have := h.lt (-((k : ℚ) + 1)) (by rw [c2]; linarith)
      rw [c2] at this; exact (by linarith : _ ≤ -rx).trans (neg_le_abs _)
    · rw [abs_of_pos r1, abs_of_neg hn] at h2; rw [abs_of_neg hn]
      have := h.gt (-((k : ℚ) + 1)) (by rw [c2]; linarith)
      rw [c2] at this; exact (by linarith : _ ≤ rx).trans (le_abs_self _)
    · rw [abs_of_pos r1, abs_of_pos hp] at h2; rw [abs_of_pos hp]
      have := h.gt ((k : ℚ) + 1) (by rw [c1]; linarith)
      rw [c1] at this; exact this.trans (le_abs_self _)
  linarith

/-- the size against `t` is the same at the hub and at the crossing point -/
lemma Near.sizes {rs rx t : K} (h : Near rs rx t) (t0 : t ≠ 0) : (s t < s rx ↔ s t < s rs) ∧ (s rx = s t → s rs = s t) := by
  have a1 : s t < s rx → s t < s rs := fun h1 => by by_contra hc; exact absurd h1 (not_lt.mpr (h.big t0 (not_lt.mp hc)))
  refine ⟨⟨a1, h.small⟩, fun h1 => ?_⟩
  rcases lt_trichotomy (s rs) (s t) with h2 | h2 | h2
  · exact absurd h1 (h.large t0 h2).ne
  · exact h2
  · exact absurd h1 (h.small h2).ne'

/-- type (beta): balls inside balls without end around the value at `x` -/
def Beta (g : Pt Y.X → K) (x : Pt Y.X) : Prop := ∀ D : ArchimedeanClass K, Y.mX {x' | D ≤ s (g x' - g x)} ≠ 0 → Y.mX {x' | D < s (g x' - g x)} ≠ 0

variable {Y}
lemma Beta.half {g : Pt Y.X → K} (hg : Int g) {x : Pt Y.X} (h : Y.Beta g x) (h0 : Y.mX Set.univ ≠ 0) {e : ℝ} (e0 : 0 < e) :
    ∃ D : ArchimedeanClass K, Y.mX {x' | D < s (g x' - g x)} ≠ 0 ∧ Y.mX.real {x' | D < s (g x' - g x)} ≤ e := by
  have u0 : 0 < Y.mX.real Set.univ := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have u1 : Y.mX.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (loeb_le_one _)
  have r0 : 0 < min 1 e := lt_min one_pos e0
  obtain ⟨t, h1, h2⟩ := level (uni Y.Z Y.cX) MeasurableSet.univ ((hg.sub (Int.const (g x))).abs) r0.le (min_le_left _ _)
  rw [Set.univ_inter] at h1 h2
  change Y.mX.real _ ≤ _ * Y.mX.real _ at h1
  change _ * Y.mX.real _ ≤ Y.mX.real _ at h2
  have p : 0 < Y.mX.real {a | |g a - g x| ≤ t} := (mul_pos r0 u0).trans_le h2
  have t0 : 0 ≤ t := by
    by_contra hc
    have : {a | |g a - g x| ≤ t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha => hc ((abs_nonneg _).trans ha)
    rw [this, measureReal_empty] at p; exact lt_irrefl _ p
  refine ⟨s t, h _ fun hz => ?_, ?_⟩
  · have : Y.mX {a | |g a - g x| ≤ t} = 0 := measure_mono_null (fun a ha => s_le_of_abs (by rw [abs_of_nonneg t0]; exact ha)) hz
    rw [Measure.real, this] at p; exact lt_irrefl _ p
  · calc _ ≤ Y.mX.real {a | |g a - g x| < t} := measureReal_mono fun a ha => by
          by_contra hc
          exact absurd ha (not_lt.mpr (s_le_of_abs (by rw [abs_of_nonneg t0]; exact not_lt.mp hc)))
      _ ≤ _ := h1
      _ ≤ min 1 e := mul_le_of_le_one_right r0.le u1
      _ ≤ e := min_le_right _ _

/-- **small balls from a countable list** -/
lemma Beta.ball {g : Pt Y.X → K} (hg : Int g) {c : ℕ → K} (hc : Qu Y.mX g c) {x : Pt Y.X} (h : Y.Beta g x) (h0 : Y.mX Set.univ ≠ 0) {e : ℝ} (e0 : 0 < e) :
    ∃ l j, g x ∈ Bal (c l) (c j - c l) ∧ Y.mX.real (g ⁻¹' Bal (c l) (c j - c l)) ≤ e := by
  obtain ⟨D, h1, h2⟩ := h.half hg h0 e0
  have p : 0 < Y.mX.real {x' | D < s (g x' - g x)} := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  obtain ⟨D2, h3, h4⟩ := h.half hg h0 (half_pos p)
  have D2t : D2 ≠ ⊤ := fun h => h3 (by rw [h]; simp)
  have h5 : Y.mX {x' | D < s (g x' - g x) ∧ s (g x' - g x) ≤ D2} ≠ 0 := fun hz => by
    have : Y.mX.real {x' | D < s (g x' - g x)} ≤ Y.mX.real {x' | D < s (g x' - g x) ∧ s (g x' - g x) ≤ D2} + Y.mX.real {x' | D2 < s (g x' - g x)} := by
      refine (measureReal_mono fun a ha => ?_).trans (measureReal_union_le _ _)
      by_cases h6 : D2 < s (g a - g x)
      · exact Or.inr h6
      · exact Or.inl ⟨ha, not_lt.mp h6⟩
    rw [Measure.real, Measure.real, hz, ENNReal.toReal_zero, zero_add] at this
    change _ ≤ Y.mX.real _ at this
    change Y.mX.real _ ≤ _ at this
    linarith
  obtain ⟨j, j1, j2⟩ := hc.ring (g x) D2t h5
  obtain ⟨l, hl⟩ := hc.ball (g x) D2 h3
  have e1 : s (c j - c l) = s (c j - g x) := by
    have : s (c j - g x) < s (c l - g x) := j2.trans_lt hl
    have e2 : c j - c l = (c j - g x) - (c l - g x) := by ring
    refine le_antisymm ?_ (by rw [e2]; exact s_sub le_rfl this.le)
    by_contra hc
    have : s (c j - g x) < s ((c j - c l) + (c l - g x)) := s_add' (not_le.mp hc) this
    rw [sub_add_sub_cancel] at this; exact lt_irrefl _ this
  refine ⟨l, j, ?_, le_trans (measureReal_mono fun a ha => ?_) h2⟩
  · show s (c j - c l) < s (g x - c l)
    rw [e1, s_swap (g x)]; exact j2.trans_lt hl
  · have ha : s (c j - c l) < s (g a - c l) := ha
    rw [e1] at ha
    show D < s (g a - g x)
    rw [show g a - g x = (g a - c l) + (c l - g x) by ring]
    exact s_add' (j1.trans ha) (j1.trans_le (j2.trans hl.le))

lemma vX_ratio (u w : Fin 4 → K) (c : K) (x) (h : Y.vX w x ≠ 0) : Y.vX (u - c • w) x / Y.vX w x = Y.rt u w x - c := by
  rw [vX_sub, sub_div, mul_div_assoc, div_self h, mul_one]; rfl

/-- **step 1**, case of a function of `a` -/
theorem beta_size_a {u w : Fin 4 → K} {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h0 : Y.mM E ≠ 0) (nzw : ∀ m ∈ E, Y.vX w (Y.pX m) ≠ 0) (hβ : ∀ m ∈ E, Y.Beta (Y.rt u w) (Y.pX m))
    {W : Pt Y.A → K} (hW : Int W) (hs : ∀ m ∈ E, s (Y.vS w m) = s (W (Y.pA m))) : ∃ ω : K, Y.mM {m | m ∈ E ∧ s (Y.vS w m) = s ω} ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have iρ : Int (Y.rt u w) := Y.irt u w
  obtain ⟨c, hc⟩ := Y.quX iρ
  obtain ⟨σ, hσ⟩ := Y.quA hW
  have uX : Y.mX Set.univ ≠ 0 := fun h => h0 (measure_mono_null (fun m _ => Set.mem_univ (Y.pX m)) (Y.pull_x0 h))
  have n1 : ∀ᵐ m ∂Y.mM, ∀ i, ¬ (m ∈ E ∧ s (Y.vS w m) = s (σ i)) := ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (hcon (σ i))
  have n2 : ∀ᵐ m ∂Y.mM, ∀ l j, Y.vX w (Y.pX m) ≠ 0 → Y.vS w m ≠ 0 ∧ Near (Y.vS (u - c l • w) m / Y.vS w m) (Y.vX (u - c l • w) (Y.pX m) / Y.vX w (Y.pX m)) (c j - c l) :=
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun j => Y.near (u - c l • w) w (τ := fun _ => c j - c l) (Int.const _)
  obtain ⟨E1, E1E, mE1, E10, hE1⟩ := trim (P := fun m => Y.mA {a | s (W a) = s (W (Y.pA m))} = 0 ∧ Y.vS w m ≠ 0 ∧ ∀ l j, Near (Y.vS (u - c l • w) m / Y.vS w m) (Y.rt u w (Y.pX m) - c l) (c j - c l)) hE h0 (by
    filter_upwards [n1, n2] with m h1 h2 hm
    have w0 := (h2 0 0 (nzw m hm)).1
    refine ⟨?_, w0, fun l j => by have := (h2 l j (nzw m hm)).2; rwa [vX_ratio _ _ _ _ (nzw m hm)] at this⟩
    by_contra hne
    obtain ⟨i, hi⟩ := hσ.shell 0 (t := s (W (Y.pA m))) (by rw [← hs m hm]; exact fun e => w0 (s_top.mp e)) (by simp only [sub_zero]; exact hne)
    rw [sub_zero] at hi
    exact h1 i ⟨hm, (hs m hm).trans hi.symm⟩)
  have fp : ∀ᵐ m ∂Y.mM, m ∈ E1 → Y.ka (Y.pA m) E1 ≠ 0 := fib_pos Y.Z Y.cA Y.cB Y.ab Y.cM mE1
  let S0 := Y.used E1
  have S00 : Y.mA S0 ≠ 0 := fun hz => E10 (((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).null mE1).mpr ((measure_eq_zero_iff_ae_notMem.mp hz).mono fun a ha => not_not.mp ha))
  let T : ℕ × ℕ → Set (Pt Y.M) := fun p => Y.pX ⁻¹' (Y.rt u w ⁻¹' Bal (c p.1) (c p.2 - c p.1))
  have mT0 : ∀ p : ℕ × ℕ, MeasurableSet (Y.rt u w ⁻¹' Bal (c p.1) (c p.2 - c p.1)) := fun p => meas_slt (Int.const _) (iρ.sub (Int.const _))
  have mT : ∀ p, MeasurableSet (T p) := fun p => Y.mpX (mT0 p)
  have kT : ∀ a p, Y.ka a (T p) ≤ Y.mX (Y.rt u w ⁻¹' Bal (c p.1) (c p.2 - c p.1)) := fun a p => fib_le Y.Z (π := Y.a) (ψ := Y.x) Y.cA Y.cX Y.ax Y.cM a _
  haveI fka : ∀ a, IsFiniteMeasure (Y.ka a) := fun a => by unfold ka; infer_instance
  obtain ⟨p, hp⟩ : ∃ p, Y.mA (S0 ∩ {a | Y.ka a (E1 ∩ T p) ≠ 0 ∧ Y.ka a (E1 \ T p) ≠ 0}) ≠ 0 := by
    refine exists_nonnull S00 _ fun a ha => ?_
    have ka0 : 0 < (Y.ka a).real E1 := ENNReal.toReal_pos ha (measure_ne_top _ _)
    obtain ⟨⟨q, hq⟩, h2⟩ := exists_nonnull (ι := {q : ℕ × ℕ // Y.mX.real (Y.rt u w ⁻¹' Bal (c q.1) (c q.2 - c q.1)) ≤ (Y.ka a).real E1 / 2}) (μ := Y.ka a) (E := E1) ha (fun q => T q.1) fun m hm => by
      obtain ⟨l, j, h1, h2⟩ := (hβ m (E1E hm)).ball iρ hc uX (half_pos ka0)
      exact Set.mem_iUnion.mpr ⟨⟨(l, j), h2⟩, h1⟩
    refine Set.mem_iUnion.mpr ⟨q, h2, fun hz => ?_⟩
    have h3 : (Y.ka a).real E1 ≤ (Y.ka a).real (T q) + (Y.ka a).real (E1 \ T q) := (measureReal_mono fun m hm => by
      by_cases h : m ∈ T q
      · exact Or.inl h
      · exact Or.inr ⟨hm, h⟩).trans (measureReal_union_le _ _)
    have h4 : (Y.ka a).real (E1 \ T q) = 0 := by rw [Measure.real, hz]; rfl
    have h5 : (Y.ka a).real (T q) ≤ Y.mX.real (Y.rt u w ⁻¹' Bal (c q.1) (c q.2 - c q.1)) := ENNReal.toReal_mono (measure_ne_top _ _) (kT a q)
    linarith
  obtain ⟨l, j⟩ := p
  set S := S0 ∩ {a | Y.ka a (E1 ∩ T (l, j)) ≠ 0 ∧ Y.ka a (E1 \ T (l, j)) ≠ 0} with hSdef
  have mS : MeasurableSet S := (Y.mused mE1).inter ((Y.mused (mE1.inter (mT _))).inter (Y.mused (mE1.diff (mT _))))
  have c1 := pos_slice Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (mE1.inter (mT (l, j))) mS hp fun a ha => ha.2.1
  obtain ⟨m0, hm0, S1, S1S, mS1, S10, h1⟩ := cherry Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (mE1.inter (mT (l, j))) mS c1
  have c2 := pos_slice Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (mE1.diff (mT (l, j))) mS1 S10 fun a ha => (S1S ha).2.2
  obtain ⟨m0', hm0', S2, S2S, mS2, S20, h2⟩ := cherry Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (mE1.diff (mT (l, j))) mS1 c2
  let q := u - c l • w
  let Δ := Y.vB q (Y.pB m0') - Y.vB q (Y.pB m0)
  obtain ⟨j', hj'⟩ := exists_nonnull S20 (fun j' => {a | s (W a) = s (Δ / (c j' - c l))}) fun a ha => by
    obtain ⟨m, hm, am, bm⟩ := h1 a (S2S ha)
    obtain ⟨m', hm', am', bm'⟩ := h2 a ha
    have eW : W (Y.pA m) = W a := eqv.ev am hW
    have eW' : W (Y.pA m') = W a := eqv.ev am' hW
    have x1 : s (c j - c l) < s (Y.rt u w (Y.pX m) - c l) := hm.2
    have x2 : s (Y.rt u w (Y.pX m') - c l) ≤ s (c j - c l) := not_lt.mp hm'.2
    have κ0 : c j - c l ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at x1; exact not_top_lt x1
    have VX : Y.mX (Y.rt u w ⁻¹' Bal (c l) (c j - c l)) ≠ 0 := fun hz => (S1S (S2S ha)).2.1 (measure_mono_null Set.inter_subset_right (nonpos_iff_eq_zero.mp ((kT a (l, j)).trans_eq hz)))
    obtain ⟨j', hj'⟩ : ∃ j', s (c j' - c l) = s (Y.rt u w (Y.pX m') - c l) := by
      set D' := s (Y.rt u w (Y.pX m') - c l) with hD'
      have D't : D' ≠ ⊤ := fun e => by rw [e, top_le_iff, s_top] at x2; exact κ0 x2
      refine hc.shell (c l) D't fun hz => ?_
      have b1 := hβ m' (E1E hm'.1) D' fun hz => VX (measure_mono_null (fun x hx => ?_) hz)
      · refine b1 (measure_mono_null (fun x hx => ?_) hz)
        have hx : D' < s (Y.rt u w x - Y.rt u w (Y.pX m')) := hx
        show s (Y.rt u w x - c l) = D'
        have e : Y.rt u w x - c l = (Y.rt u w x - Y.rt u w (Y.pX m')) + (Y.rt u w (Y.pX m') - c l) := by ring
        refine le_antisymm ?_ (by rw [e]; exact s_add hx.le hD'.le)
        by_contra hcc
        have := s_sub' (not_le.mp hcc) hx
        rw [show Y.rt u w x - c l - (Y.rt u w x - Y.rt u w (Y.pX m')) = Y.rt u w (Y.pX m') - c l by ring] at this
        exact lt_irrefl _ this
      · have hx : s (c j - c l) < s (Y.rt u w x - c l) := hx
        show D' ≤ s (Y.rt u w x - Y.rt u w (Y.pX m'))
        rw [show Y.rt u w x - Y.rt u w (Y.pX m') = (Y.rt u w x - c l) - (Y.rt u w (Y.pX m') - c l) by ring]
        exact s_sub (x2.trans hx.le) hD'.le
    have κ1 : c j' - c l ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at hj'; rw [← hj', top_le_iff, s_top] at x2; exact κ0 x2
    have y1 := ((((hE1 m hm.1).2.2 l j).sizes κ0).1).mp x1
    have y2 := (((hE1 m' hm'.1).2.2 l j').sizes κ1).2 hj'.symm
    have w1 := (hE1 m hm.1).2.1; have w2 := (hE1 m' hm'.1).2.1
    have z2 : s (Y.vS q m') = s ((c j' - c l) * W a) := by
      have : s (Y.vS q m' / Y.vS w m' * Y.vS w m') = s ((c j' - c l) * Y.vS w m') := (s_mul_eq w2).mpr y2
      rw [div_mul_cancel₀ _ w2] at this
      rw [this, s_mul, s_mul, hs m' (E1E hm'.1), eW']
    have z1 : s ((c j' - c l) * W a) < s (Y.vS q m) := by
      have : s ((c j - c l) * Y.vS w m) < s (Y.vS q m / Y.vS w m * Y.vS w m) := (s_mul_lt w1).mpr y1
      rw [div_mul_cancel₀ _ w1] at this
      refine lt_of_le_of_lt ?_ this
      have Wa : W a ≠ 0 := fun e => w1 (s_top.mp (by rw [hs m (E1E hm.1), eW, e]; exact s_top.mpr rfl))
      rw [s_mul (c j - c l), hs m (E1E hm.1), eW, ← s_mul]
      exact (s_mul_le Wa).mpr (hj'.trans_le x2)
    refine Set.mem_iUnion.mpr ⟨j', ?_⟩
    have eΔ : Δ = Y.vS q m' - Y.vS q m := by
      simp only [Δ, vS]
      have e1 : Y.vA q (Y.pA m) = Y.vA q (Y.pA m') := (eqv.ev am (Y.iA q)).trans (eqv.ev am' (Y.iA q)).symm
      have e2 : Y.vB q (Y.pB m) = Y.vB q (Y.pB m0) := eqv.ev bm (Y.iB q)
      have e3 : Y.vB q (Y.pB m') = Y.vB q (Y.pB m0') := eqv.ev bm' (Y.iB q)
      rw [e1, e2, e3]; ring
    have sΔ : s Δ = s ((c j' - c l) * W a) := by
      rw [← z2, eΔ]; rw [← z2] at z1
      refine le_antisymm ?_ (s_sub le_rfl z1.le)
      by_contra hcc
      have := s_add' (not_le.mp hcc) z1
      rw [sub_add_cancel] at this; exact lt_irrefl _ this
    show s (W a) = s (Δ / (c j' - c l))
    have := (s_mul_eq (x := W a * (c j' - c l)) (y := Δ) (inv_ne_zero κ1)).mpr (by rw [sΔ, mul_comm])
    rwa [mul_inv_cancel_right₀ κ1, ← div_eq_mul_inv] at this
  obtain ⟨a, ha, ha'⟩ : (S2 ∩ {a | s (W a) = s (Δ / (c j' - c l))}).Nonempty := nonempty_of_measure_ne_zero hj'
  obtain ⟨m, hm, am, -⟩ := h1 a (S2S ha)
  have eW : W (Y.pA m) = W a := eqv.ev am hW
  refine hj' (measure_mono_null (fun a' h => ?_) (hE1 m hm.1).1)
  show s (W a') = s (W (Y.pA m))
  rw [eW, h.2]; exact ha'.symm

/-- **step 1**: on a non-null part the values `w(s)` have one size -/
theorem beta_size {u w : Fin 4 → K} {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h0 : Y.mM E ≠ 0) (nzw : ∀ m ∈ E, Y.vX w (Y.pX m) ≠ 0) (hβ : ∀ m ∈ E, Y.Beta (Y.rt u w) (Y.pX m)) :
    ∃ ω : K, Y.mM {m | m ∈ E ∧ s (Y.vS w m) = s ω} ≠ 0 := by
  obtain ⟨f, g, k, h⟩ := Y.lemC w
  have w0 : ∀ᵐ m ∂Y.mM, m ∈ E → Y.vS w m ≠ 0 := by
    filter_upwards [Y.near u w (τ := fun _ => 0) (Int.const _)] with m hm h1 using (hm (nzw m h1)).1
  let Q : (ℕ ⊕ ℕ) ⊕ ℕ → Set (Pt Y.M) := fun i => i.elim (fun i => i.elim (fun l => {m | s (Y.vS w m) = s (Y.vA w (Y.pA m) + f l)}) fun l => {m | s (Y.vS w m) = s (Y.vB w (Y.pB m) + g l)}) fun l => {m | s (Y.vS w m) = s (k l)}
  obtain ⟨E1, E1E, mE1, E10, hE1⟩ := trim (P := fun m => m ∈ ⋃ i, Q i) hE h0 (by
    filter_upwards [h, w0] with m h1 h2 hm
    rcases h1 (h2 hm) with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inl (Sum.inl l), hl.size⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inl (Sum.inr l), hl.size⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr l, hl⟩)
  obtain ⟨i, hi⟩ := exists_nonnull E10 Q hE1
  rcases i with (l | l) | l
  · obtain ⟨ω, hω⟩ := beta_size_a (u := u) (w := w) (W := fun a => Y.vA w a + f l) (mE1.inter (meas_seq (Y.iS w) (((Y.iA w).comp Y.a).add (Int.const _)))) hi (fun m hm => nzw m (E1E hm.1)) (fun m hm => hβ m (E1E hm.1))
      ((Y.iA w).add (Int.const _)) fun m hm => hm.2
    exact ⟨ω, fun hz => hω (measure_mono_null (t := {m | m ∈ E ∧ s (Y.vS w m) = s ω}) (fun m hm => ⟨E1E hm.1.1, hm.2⟩) hz)⟩
  · obtain ⟨ω, hω⟩ := beta_size_a (Y := Y.swap) (u := u) (w := w) (W := fun a => Y.vB w a + g l) (mE1.inter (meas_seq (Y.iS w) (((Y.iB w).comp Y.b).add (Int.const _)))) hi (fun m hm => nzw m (E1E hm.1)) (fun m hm => hβ m (E1E hm.1))
      ((Y.iB w).add (Int.const _)) fun m hm => by rw [swap_vS]; exact hm.2
    exact ⟨ω, fun hz => hω (measure_mono_null (t := {m | m ∈ E ∧ s (Y.vS w m) = s ω}) (fun m hm => ⟨E1E hm.1.1, by have := hm.2; rwa [swap_vS] at this⟩) hz)⟩
  · exact ⟨k l, fun hz => hi (measure_mono_null (t := {m | m ∈ E ∧ s (Y.vS w m) = s (k l)}) (fun m hm => ⟨E1E hm.1, hm.2⟩) hz)⟩
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.beta_size
