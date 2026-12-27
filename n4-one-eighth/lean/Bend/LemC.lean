import Bend.Sys

/-!
# P1080, Lemma C (sizes of the values at the crossing points), with quantiles in place of random points
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

section quant
variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]

/-- `c` meets every interval of positive measure for the values of `g` -/
def Qu (μ : Measure (Pt A)) (g : Pt A → K) (c : ℕ → K) : Prop := ∀ J : Set K, J.OrdConnected → μ (g ⁻¹' J) ≠ 0 → ∃ l, c l ∈ J

variable {μ : Measure (Pt A)} {g : Pt A → K} {c : ℕ → K}

lemma s_le_of_abs {x y : K} (h : |x| ≤ |y|) : s y ≤ s x := ArchimedeanClass.mk_le_mk_of_abs h

lemma s_between {x y z p : K} (h1 : x ≤ z) (h2 : z ≤ y) : min (s (x - p)) (s (y - p)) ≤ s (z - p) := by
  rcases le_total 0 (z - p) with h | h
  · refine (min_le_right _ _).trans (s_le_of_abs ?_)
    rw [abs_of_nonneg h]; exact (by linarith : z - p ≤ y - p).trans (le_abs_self _)
  · refine (min_le_left _ _).trans (s_le_of_abs ?_)
    rw [abs_of_nonpos h]; exact (by linarith : -(z - p) ≤ -(x - p)).trans (neg_le_abs _)

/-- a quantile in a ball -/
lemma Qu.ball (h : Qu μ g c) (p : K) (t : ArchimedeanClass K) (h0 : μ {a | t < s (g a - p)} ≠ 0) : ∃ l, t < s (c l - p) :=
  h {z | t < s (z - p)} ⟨fun _ hx _ hy _ hz => (lt_min hx hy).trans_le (s_between hz.1 hz.2)⟩ h0

lemma Qu.cball (h : Qu μ g c) (p : K) (t : ArchimedeanClass K) (h0 : μ {a | t ≤ s (g a - p)} ≠ 0) : ∃ l, t ≤ s (c l - p) :=
  h {z | t ≤ s (z - p)} ⟨fun _ hx _ hy _ hz => (le_min hx hy).trans (s_between hz.1 hz.2)⟩ h0

/-- a quantile in a shell -/
lemma Qu.shell (h : Qu μ g c) (p : K) {t : ArchimedeanClass K} (ht : t ≠ ⊤) (h0 : μ {a | s (g a - p) = t} ≠ 0) : ∃ l, s (c l - p) = t := by
  have cov : {a | s (g a - p) = t} ⊆ g ⁻¹' {z | p < z ∧ s (z - p) = t} ∪ g ⁻¹' {z | z < p ∧ s (z - p) = t} := fun a ha => by
    rcases lt_trichotomy (g a) p with h1 | h1 | h1
    · exact Or.inr ⟨h1, ha⟩
    · refine absurd ?_ ht
      rw [← (ha : s (g a - p) = t), h1, sub_self]; exact s_top.mpr rfl
    · exact Or.inl ⟨h1, ha⟩
  have : μ (g ⁻¹' {z | p < z ∧ s (z - p) = t}) ≠ 0 ∨ μ (g ⁻¹' {z | z < p ∧ s (z - p) = t}) ≠ 0 := by
    by_contra hc; push Not at hc
    exact h0 (measure_mono_null cov (measure_union_null hc.1 hc.2))
  rcases this with h1 | h1
  · obtain ⟨l, hl⟩ := h _ ⟨fun x hx y hy z hz => by
      have hz1 : p < z := hx.1.trans_le hz.1
      refine ⟨hz1, le_antisymm ?_ ?_⟩
      · rw [← hx.2]; refine s_le_of_abs ?_
        rw [abs_of_pos (sub_pos.mpr hx.1), abs_of_pos (sub_pos.mpr hz1)]; linarith [hz.1]
      · rw [← hy.2]; refine s_le_of_abs ?_
        rw [abs_of_pos (sub_pos.mpr hy.1), abs_of_pos (sub_pos.mpr hz1)]; linarith [hz.2]⟩ h1
    exact ⟨l, hl.2⟩
  · obtain ⟨l, hl⟩ := h _ ⟨fun x hx y hy z hz => by
      have hz1 : z < p := lt_of_le_of_lt hz.2 hy.1
      refine ⟨hz1, le_antisymm ?_ ?_⟩
      · rw [← hy.2]; refine s_le_of_abs ?_
        rw [abs_of_neg (sub_neg.mpr hy.1), abs_of_neg (sub_neg.mpr hz1)]; linarith [hz.2]
      · rw [← hx.2]; refine s_le_of_abs ?_
        rw [abs_of_neg (sub_neg.mpr hx.1), abs_of_neg (sub_neg.mpr hz1)]; linarith [hz.1]⟩ h1
    exact ⟨l, hl.2⟩
end quant

/-- same point up to `U` -/
def eqv {A : ℕ → Type} (a a' : Pt A) : Prop := ∀ᶠ n in (U : Filter ℕ), a n = a' n
lemma eqv.ev {A : ℕ → Type} {a a' : Pt A} (h : eqv a a') {g : Pt A → K} (hg : Int g) : g a = g a' := by
  obtain ⟨f, hf⟩ := hg
  rw [hf, hf]; exact ev_eq'.mpr (h.mono fun n hn => by rw [hn])
where ev_eq' {A : ℕ → Type} {f : ∀ n, A n → ℝ} {a a' : Pt A} : Shapes.Loeb.ev f a = Shapes.Loeb.ev f a' ↔ ∀ᶠ n in (U : Filter ℕ), f n (a n) = f n (a' n) := Germ.coe_eq

namespace Sys
variable (Y : Sys)

lemma quA {g : Pt Y.A → K} (h : Int g) : ∃ c, Qu Y.mA g c := quant _ h
lemma quB {g : Pt Y.B → K} (h : Int g) : ∃ c, Qu Y.mB g c := quant _ h
lemma quX {g : Pt Y.X → K} (h : Int g) : ∃ c, Qu Y.mX g c := quant _ h

/-- slices of the members over `a`, `b`, `x` -/
noncomputable def ka (a : Pt Y.A) : Measure (Pt Y.M) := loeb ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).at a)
noncomputable def kb (b : Pt Y.B) : Measure (Pt Y.M) := loeb ((fib Y.Z Y.b Y.a Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM).at b)
noncomputable def kx (x : Pt Y.X) : Measure (Pt Y.M) := loeb ((fib Y.Z Y.x Y.a Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM).at x)

lemma cls_ax {E : Set (Pt Y.M)} (hE : MeasurableSet E) (T : Pt Y.A → Set (Pt Y.X)) (hT : ∀ m ∈ E, ∀ a, eqv (Y.pA m) a → Y.pX m ∈ T a) :
    ∀ᵐ m ∂Y.mM, m ∈ E → Y.mX (T (Y.pA m)) ≠ 0 := cls Y.Z Y.cA Y.cX Y.ax Y.cM hE T hT
lemma cls_bx {E : Set (Pt Y.M)} (hE : MeasurableSet E) (T : Pt Y.B → Set (Pt Y.X)) (hT : ∀ m ∈ E, ∀ a, eqv (Y.pB m) a → Y.pX m ∈ T a) :
    ∀ᵐ m ∂Y.mM, m ∈ E → Y.mX (T (Y.pB m)) ≠ 0 := cls Y.Z Y.cB Y.cX Y.bx Y.cM hE T hT
lemma cls_ba {E : Set (Pt Y.M)} (hE : MeasurableSet E) (T : Pt Y.B → Set (Pt Y.A)) (hT : ∀ m ∈ E, ∀ a, eqv (Y.pB m) a → Y.pA m ∈ T a) :
    ∀ᵐ m ∂Y.mM, m ∈ E → Y.mA (T (Y.pB m)) ≠ 0 := cls Y.Z Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM hE T hT
lemma cls_ab {E : Set (Pt Y.M)} (hE : MeasurableSet E) (T : Pt Y.A → Set (Pt Y.B)) (hT : ∀ m ∈ E, ∀ a, eqv (Y.pA m) a → Y.pB m ∈ T a) :
    ∀ᵐ m ∂Y.mM, m ∈ E → Y.mB (T (Y.pA m)) ≠ 0 := cls Y.Z Y.cA Y.cB Y.ab Y.cM hE T hT

/-- **Lemma C** -/
theorem lemC (v : Fin 4 → K) : ∃ c d k : ℕ → K, ∀ᵐ m ∂Y.mM, Y.vS v m ≠ 0 →
    (∃ l, ap (Y.vS v m) (Y.vA v (Y.pA m) + c l)) ∨ (∃ l, ap (Y.vS v m) (Y.vB v (Y.pB m) + d l)) ∨ ∃ l, s (Y.vS v m) = s (k l) := by
  obtain ⟨p, hp⟩ := Y.quA (Y.iA v)
  refine ⟨fun l => - p l, p, fun l => p (Nat.unpair l).1 - p (Nat.unpair l).2, ?_⟩
  -- some quantile is at least as near to `-v(b)` as `v(a)` is
  have h1 : ∀ᵐ m ∂Y.mM, ∃ l, |p l + Y.vB v (Y.pB m)| ≤ |Y.vS v m| := by
    have mE : MeasurableSet {m : Pt Y.M | ∃ l, |p l + Y.vB v (Y.pB m)| ≤ |Y.vS v m|} := by
      simp only [Set.setOf_exists]
      exact MeasurableSet.iUnion fun l => meas_le (((Int.const _).add ((Y.iB v).comp Y.b)).abs) (Y.iS v).abs
    have := ((fib Y.Z Y.b Y.a Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM).null mE.compl).mpr (ae_of_all _ fun b => by
      have hg : Int fun a => |Y.vA v a + Y.vB v b| := ((Y.iA v).add (Int.const _)).abs
      have l0 := low (uni Y.Z Y.cA) hg
      have l1 := fib_le Y.Z Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM b _ |>.trans_eq l0
      refine measure_mono_null (fun m hm => ?_) (measure_union_null (nonpos_iff_eq_zero.mp l1) (fib_supp Y.Z Y.cB Y.cA (fun n m m' h h' => Y.ab n m m' h' h) Y.cM b))
      by_cases h2 : ∀ᶠ n in (U : Filter ℕ), Y.b n (m n) = b n
      · left
        have e : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev h2 (Y.iB v)
        show loeb (uni Y.Z Y.cA) {a' | |Y.vA v a' + Y.vB v b| ≤ |Y.vA v (Y.pA m) + Y.vB v b|} = 0
        by_contra hne
        obtain ⟨l, hl⟩ := hp {z | |z + Y.vB v b| ≤ |Y.vA v (Y.pA m) + Y.vB v b|} ⟨fun x hx y hy z hz => by
          obtain ⟨x1, x2⟩ := abs_le.mp (show |x + Y.vB v b| ≤ |Y.vA v (Y.pA m) + Y.vB v b| from hx)
          obtain ⟨y1, y2⟩ := abs_le.mp (show |y + Y.vB v b| ≤ |Y.vA v (Y.pA m) + Y.vB v b| from hy)
          exact abs_le.mpr ⟨x1.trans (by gcongr; exact hz.1), le_trans (by gcongr; exact hz.2) y2⟩⟩ hne
        refine hm ⟨l, ?_⟩
        unfold vS; rw [e]; exact hl
      · exact Or.inr h2)
    exact this
  -- the class of `a` seen from `b` and a quantile
  have h2 : ∀ l, ∀ᵐ m ∂Y.mM, s (Y.vA v (Y.pA m) - p l) = s (p l + Y.vB v (Y.pB m)) → Y.mA {a | s (Y.vA v a - p l) = s (p l + Y.vB v (Y.pB m))} ≠ 0 := fun l =>
    Y.cls_ba (E := {m | s (Y.vA v (Y.pA m) - p l) = s (p l + Y.vB v (Y.pB m))})
      (meas_seq (((Y.iA v).comp Y.a).sub (Int.const _)) ((Int.const _).add ((Y.iB v).comp Y.b)))
      (fun b => {a | s (Y.vA v a - p l) = s (p l + Y.vB v b)}) fun m hm b hb => by
        have e : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev hb (Y.iB v)
        show s _ = s _
        rw [← e]; exact hm
  filter_upwards [h1, ae_all_iff.mpr h2] with m ⟨l, hl⟩ h3 h0
  have e1 : s (Y.vS v m) ≤ s (p l + Y.vB v (Y.pB m)) := s_le_of_abs hl
  rcases e1.lt_or_eq with e1 | e1
  · left; refine ⟨l, ?_⟩
    have : Y.vA v (Y.pA m) + -p l = Y.vS v m + -(p l + Y.vB v (Y.pB m)) := by unfold vS; ring
    rw [this]; exact (ap_of_lt (by rw [s_neg]; exact e1)).symm
  have e2 : Y.vA v (Y.pA m) - p l = Y.vS v m - (p l + Y.vB v (Y.pB m)) := by unfold vS; ring
  have e3 : s (Y.vS v m) ≤ s (Y.vA v (Y.pA m) - p l) := by rw [e2]; exact s_sub le_rfl e1.le
  rcases e3.lt_or_eq with e3 | e3
  · right; left; refine ⟨l, ?_⟩
    have : Y.vB v (Y.pB m) + p l = Y.vS v m + -(Y.vA v (Y.pA m) - p l) := by unfold vS; ring
    rw [this]; exact (ap_of_lt (by rw [s_neg]; exact e3)).symm
  right; right
  have h4 := h3 l (e3.symm.trans e1)
  obtain ⟨l', hl'⟩ := hp.shell (p l) (by rw [← e1]; exact fun h => h0 (s_top.mp h)) h4
  refine ⟨Nat.pair l' l, ?_⟩
  rw [Nat.unpair_pair]; exact e1.trans hl'.symm
end Sys

/-! ### products -/
section prod
variable {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

/-- pairs of points -/
def pr (a : Pt A) (b : Pt B) : Pt fun n => A n × B n := fun n => (a n, b n)

noncomputable def prW (w : Wt A) (w' : Wt B) : Wt fun n => A n × B n := ⟨fun n p => w.v n p.1 * w'.v n p.2, fun n p => mul_nonneg (w.nn n _) (w'.nn n _), fun n => by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  exact (sum_le_sum fun a _ => mul_le_of_le_one_right (w.nn n a) (w'.le n)).trans (w.le n)⟩

open Classical in
noncomputable def sl1 (w : Wt A) (w' : Wt B) : Slices (prW w w') w where
  s n a p := if p.1 = a then w'.v n p.2 else 0
  nn n a p := by split_ifs; exacts [w'.nn n _, le_rfl]
  le n a := by rw [Fintype.sum_prod_type]; simpa using w'.le n
  eq n p := by simp [prW]

open Classical in
noncomputable def sl2 (w : Wt A) (w' : Wt B) : Slices (prW w w') w' where
  s n b p := if p.2 = b then w.v n p.1 else 0
  nn n a p := by split_ifs; exacts [w.nn n _, le_rfl]
  le n a := by rw [Fintype.sum_prod_type]; simpa using w.le n
  eq n p := by simp [prW, mul_comm]

lemma meas_pr1 (a : Pt A) : Measurable (pr (B := B) a) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨S, rfl⟩
  exact meas_int fun n => {b | (a n, b) ∈ S n}
lemma meas_pr2 (b : Pt B) : Measurable (fun a : Pt A => pr a b) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨S, rfl⟩
  exact meas_int fun n => {a | (a, b n) ∈ S n}

lemma sl1_at (w : Wt A) (w' : Wt B) (a : Pt A) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : loeb ((sl1 w w').at a) E = loeb w' (pr a ⁻¹' E) := by
  classical
  rw [← Measure.map_apply (meas_pr1 a) hE]
  congr 1
  refine Measure.ext_of_generateFrom_of_iUnion (ints _) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · rintro _ ⟨S, rfl⟩
    rw [Measure.map_apply (meas_pr1 a) (meas_int S)]
    have : pr a ⁻¹' int S = int fun n => {b | (a n, b) ∈ S n} := rfl
    rw [this, loeb_int, loeb_int]; congr 2; funext n
    simp only [cnt, sl1, Slices.at, Set.mem_setOf_eq]
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem (a n) (mem_univ _) fun a' _ h => sum_eq_zero fun b _ => by simp [h]]
    simp
lemma sl2_at (w : Wt A) (w' : Wt B) (b : Pt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : loeb ((sl2 w w').at b) E = loeb w ((fun a => pr a b) ⁻¹' E) := by
  classical
  rw [← Measure.map_apply (meas_pr2 b) hE]
  congr 1
  refine Measure.ext_of_generateFrom_of_iUnion (ints _) (fun _ => Set.univ) rfl ?_ (Set.iUnion_const _) (fun _ => ⟨_, int_univ.symm⟩) (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _; exact ⟨_, int_inter S T⟩
  · rintro _ ⟨S, rfl⟩
    rw [Measure.map_apply (meas_pr2 b) (meas_int S)]
    have : (fun a => pr a b) ⁻¹' int S = int fun n => {a | (a, b n) ∈ S n} := rfl
    rw [this, loeb_int, loeb_int]; congr 2; funext n
    simp only [cnt, sl2, Slices.at, Set.mem_setOf_eq]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single_of_mem (b n) (mem_univ _) fun b' _ h => by simp [h]]
    simp

/-- measure of a section, as a function of the first point -/
lemma meas_sec (w' : Wt B) (w : Wt A) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : Measurable fun a => loeb w' (pr a ⁻¹' E) := by
  have := ((sl1 w w').fub hE).1
  simpa only [sl1_at w w' _ hE] using this

/-- **exchange of "almost all"** -/
lemma ae_swap (w : Wt A) (w' : Wt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) (h : ∀ᵐ a ∂(loeb w), ∀ᵐ b ∂(loeb w'), pr a b ∈ E) :
    ∀ᵐ b ∂(loeb w'), ∀ᵐ a ∂(loeb w), pr a b ∈ E := by
  have h1 : loeb (prW w w') Eᶜ = 0 := ((sl1 w w').null hE.compl).mpr (h.mono fun a ha => by rw [sl1_at w w' a hE.compl]; exact ha)
  exact (((sl2 w w').null hE.compl).mp h1).mono fun b hb => by rw [sl2_at w w' b hE.compl] at hb; exact hb
end prod
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.lemC
#print axioms Shapes.Loeb.ae_swap
