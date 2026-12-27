import Bend.Loeb

/-!
# Infinitely large and small numbers (field `K`), internal functions, sizes; quantiles
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- the field of sequences of real numbers modulo `U` -/
abbrev K := Germ (hyperfilter ℕ : Filter ℕ) ℝ

/-- size of a number: `s x < s y` means `y` is infinitely smaller than `x`; `s x = s y`: same size -/
noncomputable abbrev s (x : K) : ArchimedeanClass K := ArchimedeanClass.mk x

variable {A B M : ℕ → Type}

/-- value of an internal function -/
noncomputable def ev (f : ∀ n, A n → ℝ) (a : Pt A) : K := ((fun n => f n (a n) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)

/-- internal functions with values in `K` -/
def Int (g : Pt A → K) : Prop := ∃ f : ∀ n, A n → ℝ, ∀ a, g a = ev f a

lemma ev_lt {f g : ∀ n, A n → ℝ} {a : Pt A} : ev f a < ev g a ↔ ∀ᶠ n in (U : Filter ℕ), f n (a n) < g n (a n) := Germ.coe_lt
lemma ev_eq {f g : ∀ n, A n → ℝ} {a : Pt A} : ev f a = ev g a ↔ ∀ᶠ n in (U : Filter ℕ), f n (a n) = g n (a n) := Germ.coe_eq
lemma ev_le {f g : ∀ n, A n → ℝ} {a : Pt A} : ev f a ≤ ev g a ↔ ∀ᶠ n in (U : Filter ℕ), f n (a n) ≤ g n (a n) := Germ.coe_le

lemma Int.const (c : K) : Int fun _ : Pt A => c := by
  induction c using Germ.inductionOn with
  | _ f => exact ⟨fun n _ => f n, fun _ => rfl⟩
lemma Int.add {g h : Pt A → K} : Int g → Int h → Int fun a => g a + h a := by
  rintro ⟨f, hf⟩ ⟨f', hf'⟩; exact ⟨fun n a => f n a + f' n a, fun a => by beta_reduce; rw [hf, hf']; rfl⟩
lemma Int.sub {g h : Pt A → K} : Int g → Int h → Int fun a => g a - h a := by
  rintro ⟨f, hf⟩ ⟨f', hf'⟩; exact ⟨fun n a => f n a - f' n a, fun a => by beta_reduce; rw [hf, hf']; rfl⟩
lemma Int.mul {g h : Pt A → K} : Int g → Int h → Int fun a => g a * h a := by
  rintro ⟨f, hf⟩ ⟨f', hf'⟩; exact ⟨fun n a => f n a * f' n a, fun a => by beta_reduce; rw [hf, hf']; rfl⟩
lemma Int.div {g h : Pt A → K} : Int g → Int h → Int fun a => g a / h a := by
  rintro ⟨f, hf⟩ ⟨f', hf'⟩; exact ⟨fun n a => f n a / f' n a, fun a => by beta_reduce; rw [hf, hf']; rfl⟩
lemma Int.neg {g : Pt A → K} : Int g → Int fun a => - g a := by
  rintro ⟨f, hf⟩; exact ⟨fun n a => - f n a, fun a => by beta_reduce; rw [hf]; rfl⟩
lemma Int.abs {g : Pt A → K} : Int g → Int fun a => |g a| := by
  rintro ⟨f, hf⟩; exact ⟨fun n a => |f n a|, fun a => by beta_reduce; rw [hf]; exact Germ.abs_def _⟩
lemma Int.sum {ι : Type} (t : Finset ι) {g : ι → Pt A → K} (h : ∀ i ∈ t, Int (g i)) : Int fun a => ∑ i ∈ t, g i a := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Int.const (A := A) 0
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- image of a point under maps `φ n` -/
def mp (φ : ∀ n, M n → A n) (m : Pt M) : Pt A := fun n => φ n (m n)
lemma Int.comp {g : Pt A → K} (h : Int g) (φ : ∀ n, M n → A n) : Int fun m : Pt M => g (mp φ m) := by
  obtain ⟨f, hf⟩ := h; exact ⟨fun n m => f n (φ n m), fun m => by beta_reduce; rw [hf]; rfl⟩
lemma meas_mp (φ : ∀ n, M n → A n) : Measurable (mp φ) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨S, rfl⟩
  exact meas_int fun n => φ n ⁻¹' S n

section
variable {g h : Pt A → K}
lemma lt_int (hg : Int g) (hh : Int h) : ∃ S, {a | g a < h a} = int S := by
  obtain ⟨f, hf⟩ := hg; obtain ⟨f', hf'⟩ := hh
  exact ⟨fun n => {a | f n a < f' n a}, by ext a; rw [Set.mem_setOf_eq, hf, hf']; exact ev_lt⟩
lemma meas_lt (hg : Int g) (hh : Int h) : MeasurableSet {a | g a < h a} := by
  obtain ⟨S, hS⟩ := lt_int hg hh; rw [hS]; exact meas_int S
lemma meas_le (hg : Int g) (hh : Int h) : MeasurableSet {a | g a ≤ h a} := by
  have := (meas_lt hh hg).compl
  have e : {a | h a < g a}ᶜ = {a | g a ≤ h a} := by ext a; simp
  rwa [e] at this
lemma meas_eq (hg : Int g) (hh : Int h) : MeasurableSet {a | g a = h a} := by
  have := (meas_le hg hh).inter (meas_le hh hg)
  have e : {a | g a ≤ h a} ∩ {a | h a ≤ g a} = {a | g a = h a} := by ext a; simp [le_antisymm_iff]
  rwa [e] at this
lemma meas_slt (hg : Int g) (hh : Int h) : MeasurableSet {a | s (g a) < s (h a)} := by
  have e : {a | s (g a) < s (h a)} = ⋂ k : ℕ, {a | (k : K) * |h a| < |g a|} := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_iInter, ArchimedeanClass.mk_lt_mk, nsmul_eq_mul]
  rw [e]
  exact MeasurableSet.iInter fun k => meas_lt ((Int.const _).mul hh.abs) hg.abs
lemma meas_sle (hg : Int g) (hh : Int h) : MeasurableSet {a | s (g a) ≤ s (h a)} := by
  have := (meas_slt hh hg).compl
  have e : {a | s (h a) < s (g a)}ᶜ = {a | s (g a) ≤ s (h a)} := by ext a; simp
  rwa [e] at this
lemma meas_seq (hg : Int g) (hh : Int h) : MeasurableSet {a | s (g a) = s (h a)} := by
  have := (meas_sle hg hh).inter (meas_sle hh hg)
  have e : {a | s (g a) ≤ s (h a)} ∩ {a | s (h a) ≤ s (g a)} = {a | s (g a) = s (h a)} := by ext a; simp [le_antisymm_iff]
  rwa [e] at this
end

/-! ### sizes -/
/-- `x ≈ y`: the ratio is infinitely near `1` -/
def ap (x y : K) : Prop := s y < s (x - y)

lemma s_lt {x y : K} : s x < s y ↔ ∀ k : ℕ, (k : K) * |y| < |x| := by simp only [ArchimedeanClass.mk_lt_mk, nsmul_eq_mul]
lemma s_top {x : K} : s x = ⊤ ↔ x = 0 := ArchimedeanClass.mk_eq_top_iff
lemma s_add {x y : K} {t} (h1 : t ≤ s x) (h2 : t ≤ s y) : t ≤ s (x + y) := (le_min h1 h2).trans (ArchimedeanClass.min_le_mk_add x y)
lemma s_sub {x y : K} {t} (h1 : t ≤ s x) (h2 : t ≤ s y) : t ≤ s (x - y) := (le_min h1 h2).trans (ArchimedeanClass.min_le_mk_sub x y)
lemma s_add' {x y : K} {t} (h1 : t < s x) (h2 : t < s y) : t < s (x + y) := (lt_min h1 h2).trans_le (ArchimedeanClass.min_le_mk_add x y)
lemma s_sub' {x y : K} {t} (h1 : t < s x) (h2 : t < s y) : t < s (x - y) := (lt_min h1 h2).trans_le (ArchimedeanClass.min_le_mk_sub x y)
lemma s_mul (x y : K) : s (x * y) = s x + s y := ArchimedeanClass.mk_mul x y
lemma s_div (x y : K) : s (x / y) = s x - s y := ArchimedeanClass.mk_div x y
lemma s_neg (x : K) : s (-x) = s x := ArchimedeanClass.mk_neg x
lemma s_swap (x y : K) : s (x - y) = s (y - x) := ArchimedeanClass.mk_sub_comm x y
lemma s_mul_lt {x y z : K} (hz : z ≠ 0) : s (x * z) < s (y * z) ↔ s x < s y := by
  rw [s_lt, s_lt]
  have : 0 < |z| := abs_pos.mpr hz
  refine forall_congr' fun k => ?_
  rw [abs_mul, abs_mul, ← mul_assoc, mul_lt_mul_iff_left₀ this]
lemma s_mul_le {x y z : K} (hz : z ≠ 0) : s (x * z) ≤ s (y * z) ↔ s x ≤ s y := by rw [← not_lt, ← not_lt, s_mul_lt hz]
lemma s_mul_eq {x y z : K} (hz : z ≠ 0) : s (x * z) = s (y * z) ↔ s x = s y := by rw [le_antisymm_iff, le_antisymm_iff, s_mul_le hz, s_mul_le hz]

lemma ap.ne {x y : K} (h : ap x y) : y ≠ 0 := fun e => by unfold ap at h; rw [e, s_top.mpr rfl] at h; exact not_top_lt h
lemma ap.size {x y : K} (h : ap x y) : s x = s y := by
  have := ArchimedeanClass.mk_add_eq_mk_left (a := y) (b := x - y) h
  rwa [add_sub_cancel] at this
lemma ap.symm {x y : K} (h : ap x y) : ap y x := by unfold ap; rw [h.size, s_swap]; exact h
lemma ap.trans {x y z : K} (h : ap x y) (h' : ap y z) : ap x z := by
  unfold ap at *
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact s_add' (by rw [← ap.size (x := y) (y := z) h']; exact h) h'
lemma ap.ne' {x y : K} (h : ap x y) : x ≠ 0 := h.symm.ne
lemma ap.rfl' {x : K} (h : x ≠ 0) : ap x x := by
  unfold ap; rw [sub_self, s_top.mpr rfl]; exact lt_top_iff_ne_top.mpr fun e => h (s_top.mp e)
lemma ap.mulr {x y z : K} (h : ap x y) (hz : z ≠ 0) : ap (x * z) (y * z) := by
  unfold ap; rw [← sub_mul]; exact (s_mul_lt hz).mpr h
lemma ap.mul {x y z w : K} (h : ap x y) (h' : ap z w) : ap (x * z) (y * w) := by
  refine (h.mulr h'.ne').trans ?_
  rw [mul_comm y z, mul_comm y w]; exact h'.mulr h.ne
lemma ap.inv {x y : K} (h : ap x y) : ap x⁻¹ y⁻¹ := by
  have := h.symm.mulr (z := x⁻¹ * y⁻¹) (mul_ne_zero (inv_ne_zero h.ne') (inv_ne_zero h.ne))
  rwa [show y * (x⁻¹ * y⁻¹) = x⁻¹ by field_simp [h.ne, h.ne'], show x * (x⁻¹ * y⁻¹) = y⁻¹ by field_simp [h.ne, h.ne']] at this
lemma ap.div {x y z w : K} (h : ap x y) (h' : ap z w) : ap (x / z) (y / w) := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.inv
lemma ap.neg {x y : K} (h : ap x y) : ap (-x) (-y) := by unfold ap; rw [s_neg, show -x - -y = -(x - y) by ring, s_neg]; exact h
/-- adding something infinitely smaller -/
lemma ap.addr {x y z : K} (h : ap x y) (hz : s y < s z) : ap (x + z) y := by unfold ap; rw [show x + z - y = (x - y) + z by ring]; exact s_add' h hz
lemma ap_of_lt {y z : K} (hz : s y < s z) : ap (y + z) y := by unfold ap; rwa [add_sub_cancel_left]
lemma ap.pos {x y : K} (h : ap x y) (hy : 0 < y) : 0 < x := by
  have h1 := s_lt.mp h 1
  rw [Nat.cast_one, one_mul, abs_of_pos hy] at h1
  have := (abs_lt.mp h1).1; linarith
/-- `x ≈ y` through factors `1 ± 1/k` -/
lemma ap_iff {x y : K} : ap x y ↔ ∀ k : ℕ, (k : K) * |x - y| < |y| := s_lt

lemma meas_ap {g h : Pt A → K} (hg : Int g) (hh : Int h) : MeasurableSet {a | ap (g a) (h a)} := meas_slt hh (hg.sub hh)

/-! ### quantiles -/
variable [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]

/-- **quantiles**: countably many numbers that meet every interval of positive measure -/
theorem quant (w : Wt A) {g : Pt A → K} (hg : Int g) : ∃ c : ℕ → K, ∀ J : Set K, J.OrdConnected → loeb w (g ⁻¹' J) ≠ 0 → ∃ l, c l ∈ J := by
  classical
  obtain ⟨f, hf⟩ := hg
  let R : ∀ n, A n → ℝ := fun n a => ∑ a', if f n a' < f n a then w.v n a' else 0
  let S : ℕ → ℕ → ∀ n, Set (A n) := fun k j n => {a | ⌊k * R n a⌋₊ = j}
  let F : ℕ → ℕ → ∀ n, Finset (A n) := fun k j n => univ.filter fun a => a ∈ S k j n
  let M : ℕ → ℕ → ℕ → ℝ := fun k j n => if h : (F k j n).Nonempty then (F k j n).sup' h (f n) else 0
  have R1 : ∀ n a, R n a ≤ 1 := fun n a => (sum_le_sum fun a' _ => by split_ifs; exacts [le_rfl, w.nn n a']).trans (w.le n)
  have Rm : ∀ n a a', f n a ≤ f n a' → R n a ≤ R n a' := fun n a a' h => sum_le_sum fun b _ => by
    by_cases h1 : f n b < f n a
    · rw [if_pos h1, if_pos (h1.trans_le h)]
    · rw [if_neg h1]; split_ifs; exacts [w.nn n b, le_rfl]
  have Mle : ∀ k j n a, a ∈ S k j n → f n a ≤ M k j n := fun k j n a ha => by
    have h : a ∈ F k j n := mem_filter.mpr ⟨mem_univ _, ha⟩
    simp only [M]; rw [dif_pos ⟨a, h⟩]; exact le_sup' (f n) h
  have Mat : ∀ k j n, (S k j n).Nonempty → ∃ a ∈ S k j n, f n a = M k j n := fun k j n ⟨a0, h0⟩ => by
    have h : (F k j n).Nonempty := ⟨a0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    obtain ⟨a, h1, h2⟩ := exists_mem_eq_sup' h (f n)
    refine ⟨a, (mem_filter.mp h1).2, ?_⟩
    simp only [M]; rw [dif_pos h, h2]
  let c : ℕ × ℕ → K := fun p => ((fun n => M p.1 p.2 n : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  refine ⟨fun l => c (Nat.unpair l), fun J hJ hne => ?_⟩
  by_contra hc
  push Not at hc
  have hc : ∀ k j, c (k, j) ∉ J := fun k j => by have := hc (Nat.pair k j); rwa [Nat.unpair_pair] at this
  refine hne ?_
  have bound : ∀ k : ℕ, 0 < k → loeb w (g ⁻¹' J) ≤ ENNReal.ofReal (1 / k) := fun k hk => by
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    rcases (g ⁻¹' J).eq_empty_or_nonempty with e | ⟨a0, h0⟩
    · rw [e]; simp
    have cl : ∀ a : Pt A, ∃ j, a ∈ int (S k j) := fun a => by
      by_contra hh
      push Not at hh
      have : ∀ j ∈ range (k + 1), ∀ᶠ n in (U : Filter ℕ), a n ∉ S k j n := fun j _ => Ultrafilter.eventually_not.mpr (hh j)
      obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).mpr this).exists
      exact hn ⌊k * R n (a n)⌋₊ (mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_right k0.le (R1 _ _))))) rfl
    -- two different groups are separated by a quantile
    have sep : ∀ a ∈ g ⁻¹' J, ∀ a' ∈ g ⁻¹' J, ∀ j j', a ∈ int (S k j) → a' ∈ int (S k j') → ¬ j < j' := fun a ha a' ha' j j' hj hj' lt => by
      refine hc k j (hJ.out ha ha' ⟨?_, ?_⟩)
      · have h : ev f a ≤ ev (fun (n : ℕ) (_ : A n) => M k j n) a := ev_le.mpr (hj.mono fun n hn => Mle k j n _ hn)
        rw [hf]; exact h
      · rw [hf]
        refine le_of_lt (ev_lt (f := fun (n : ℕ) (_ : A n) => M k j n) (a := a') |>.mpr ?_)
        filter_upwards [hj, hj'] with n h1 h2
        obtain ⟨b, hb, hb'⟩ := Mat k j n ⟨_, h1⟩
        by_contra hle
        rw [← hb'] at hle
        have h3 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Rm n _ _ (not_lt.mp hle)) k0.le)
        have h4 : ⌊k * R n b⌋₊ = j := hb
        have h5 : ⌊k * R n (a' n)⌋₊ = j' := h2
        omega
    obtain ⟨j, hj⟩ := cl a0
    have sub : g ⁻¹' J ⊆ int fun n => {a | a ∈ S k j n ∧ f n a < M k j n} := fun a ha => by
      obtain ⟨j', hj'⟩ := cl a
      have e : j' = j := le_antisymm (not_lt.mp (sep a0 h0 a ha j j' hj hj')) (not_lt.mp (sep a ha a0 h0 j' j hj' hj))
      rw [e] at hj'
      have h1 : ¬ ev f a = ev (fun (n : ℕ) (_ : A n) => M k j n) a := fun h => hc k j (by rw [show c (k, j) = ev (fun (n : ℕ) (_ : A n) => M k j n) a from rfl, ← h, ← hf]; exact ha)
      rw [ev_eq, ← Ultrafilter.eventually_not] at h1
      filter_upwards [hj', h1] with n h2 h3
      exact ⟨h2, lt_of_le_of_ne (Mle k j n _ h2) h3⟩
    refine (measure_mono sub).trans ?_
    rw [loeb_int]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto' (cnt_tendsto w _) fun n => ?_)
    -- weight of one group without its largest value
    rcases Set.eq_empty_or_nonempty {a | a ∈ S k j n ∧ f n a < M k j n} with e | hne
    · have z : cnt w (fun n => {a | a ∈ S k j n ∧ f n a < M k j n}) n = 0 := sum_eq_zero fun a _ => if_neg fun h => by
        have h' : a ∈ ({a | a ∈ S k j n ∧ f n a < M k j n} : Set (A n)) := h
        rw [e] at h'; exact h'
      rw [z]; exact (one_div_pos.mpr k0).le
    obtain ⟨b, hb, hb'⟩ := Mat k j n ⟨hne.choose, hne.choose_spec.1⟩
    obtain ⟨a1, h1, h2⟩ := exists_min_image (F k j n) (f n) ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
    have h1' : ⌊k * R n a1⌋₊ = j := (mem_filter.mp h1).2
    have hbf : ⌊k * R n b⌋₊ = j := hb
    have e1 : cnt w (fun n => {a | a ∈ S k j n ∧ f n a < M k j n}) n + R n a1 ≤ R n b := by
      simp only [cnt, R]
      rw [← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      by_cases h3 : a ∈ {a | a ∈ S k j n ∧ f n a < M k j n}
      · have h4 : ¬ f n a < f n a1 := not_lt.mpr (h2 a (mem_filter.mpr ⟨mem_univ _, h3.1⟩))
        have h5 : f n a < f n b := by rw [hb']; exact h3.2
        rw [if_pos h3, if_neg h4, if_pos h5, add_zero]
      · rw [if_neg h3, zero_add]
        by_cases h4 : f n a < f n a1
        · have h5 : f n a < f n b := h4.trans_le (h2 b (mem_filter.mpr ⟨mem_univ _, hb⟩))
          rw [if_pos h4, if_pos h5]
        · rw [if_neg h4]; split_ifs; exacts [w.nn n a, le_rfl]
    have r0 : 0 ≤ k * R n a1 := mul_nonneg k0.le (sum_nonneg fun a _ => by split_ifs; exacts [w.nn n a, le_rfl])
    have h6 := Nat.floor_le r0
    have h7 := Nat.lt_floor_add_one (k * R n b)
    rw [h1'] at h6; rw [hbf] at h7
    rw [le_div_iff₀ k0]
    nlinarith
  refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun k : ℕ => ENNReal.ofReal (1 / k)) ?_ ?_) (by simp)
  · have := ENNReal.tendsto_ofReal (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  · filter_upwards [eventually_gt_atTop 0] with k hk using bound k hk

/-- almost no point has only a null set at or below it -/
lemma low (w : Wt A) {g : Pt A → K} (hg : Int g) : loeb w {a | loeb w {a' | g a' ≤ g a} = 0} = 0 := by
  obtain ⟨c, hc⟩ := quant w hg
  set Z := {a | loeb w {a' | g a' ≤ g a} = 0} with hZ
  by_contra hne
  have cov : Z ⊆ ⋃ l ∈ {l | loeb w {a' | g a' ≤ c l} = 0}, {a' | g a' ≤ c l} := fun a ha => by
    let J : Set K := {t | g a < t ∧ ∃ b ∈ Z, t ≤ g b}
    have oc : J.OrdConnected := ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, hy.2.imp fun b hb => ⟨hb.1, hz.2.trans hb.2⟩⟩⟩
    have pos : loeb w (g ⁻¹' J) ≠ 0 := fun h0 => hne (measure_mono_null (t := {a' | g a' ≤ g a} ∪ g ⁻¹' J) (fun b hb => by
      rcases le_or_gt (g b) (g a) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, b, hb, le_rfl⟩) (measure_union_null ha h0))
    obtain ⟨l, h1, b, hb, h2⟩ := hc J oc pos
    exact Set.mem_biUnion (show l ∈ {l | loeb w {a' | g a' ≤ c l} = 0} from measure_mono_null (fun a' h => le_trans (α := K) h h2) hb) h1.le
  exact hne (measure_mono_null cov ((measure_biUnion_null_iff (Set.to_countable _)).mpr fun l hl => hl))
end Shapes.Loeb
#print axioms Shapes.Loeb.low
