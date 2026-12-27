import Bend.Ctx21
import Bend.Approx

/-!
# P1082, sections 2 and 3: real pictures; the base with the largest dimension
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-! ### five real numbers -/
lemma dot_comm (v w : Fin 5 → ℝ) : dot v w = dot w v := sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_add (c c' v : Fin 5 → ℝ) : dot (c + c') v = dot c v + dot c' v := by simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
lemma dot_smul (t : ℝ) (c v : Fin 5 → ℝ) : dot (t • c) v = t * dot c v := by simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma dot_neg (c v : Fin 5 → ℝ) : dot (-c) v = - dot c v := by simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
lemma dot_neg' (c v : Fin 5 → ℝ) : dot c (-v) = - dot c v := by simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]
lemma dot_nn (v : Fin 5 → ℝ) : 0 ≤ dot v v := sum_nonneg fun _ _ => mul_self_nonneg _
lemma dot_cont (v : Fin 5 → ℝ) : Continuous fun c : Fin 5 → ℝ => dot c v := by unfold dot; fun_prop
lemma gram_comm (v w : Fin 5 → ℝ) : gram v w = gram w v := by unfold gram; rw [dot_comm v w]; ring
lemma gram_neg (v w : Fin 5 → ℝ) : gram v (-w) = gram v w := by unfold gram; rw [dot_neg', dot_neg, dot_neg']; ring

/-- a form with given values at two vectors that are not parallel -/
lemma solve {a b : Fin 5 → ℝ} (h : 0 < gram a b) (p q : ℝ) : ∃ e, dot e a = p ∧ dot e b = q := by
  refine ⟨((p * dot b b - q * dot a b) / gram a b) • a + ((q * dot a a - p * dot a b) / gram a b) • b, ?_, ?_⟩ <;>
  · rw [dot_add, dot_smul, dot_smul]
    try rw [dot_comm b a]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h.ne']
    unfold gram; ring

/-- a dependence keeps the area zero -/
lemma gram_of {v w v' w' : Fin 5 → ℝ} (h : 0 < gram v w) (H : ∀ α β : ℝ, (∀ k, α * v' k + β * w' k = 0) → ∀ k, α * v k + β * w k = 0) : 0 < gram v' w' := by
  by_contra hc; push Not at hc
  -- a dependence of `v'`, `w'`
  obtain ⟨α, β, ne, dep⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ k, α * v' k + β * w' k = 0 := by
    by_cases z : dot v' v' = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, fun k => ?_⟩
      have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v' i)).mp z k (mem_univ _)
      rw [mul_self_eq_zero.mp this]; ring
    · refine ⟨-dot v' w', dot v' v', Or.inr z, ?_⟩
      have e : ∑ k, (-dot v' w' * v' k + dot v' v' * w' k) * (-dot v' w' * v' k + dot v' v' * w' k) = dot v' v' * gram v' w' := by
        have : ∀ k, (-dot v' w' * v' k + dot v' v' * w' k) * (-dot v' w' * v' k + dot v' v' * w' k) =
            dot v' w' ^ 2 * (v' k * v' k) - 2 * dot v' w' * dot v' v' * (v' k * w' k) + dot v' v' ^ 2 * (w' k * w' k) := fun k => by ring
        rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
        show dot v' w' ^ 2 * dot v' v' - 2 * dot v' w' * dot v' v' * dot v' w' + dot v' v' ^ 2 * dot w' w' = _
        unfold gram; ring
      have : ∑ k, (-dot v' w' * v' k + dot v' v' * w' k) * (-dot v' w' * v' k + dot v' v' * w' k) = 0 :=
        le_antisymm (by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (dot_nn _) hc) (sum_nonneg fun _ _ => mul_self_nonneg _)
      exact fun k => mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp this k (mem_univ _))
  have d := H α β dep
  have d1 : α * dot v v + β * dot v w = 0 := by
    unfold dot; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_eq_zero fun k _ => by linear_combination v k * d k
  have d2 : α * dot v w + β * dot w w = 0 := by
    unfold dot; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_eq_zero fun k _ => by linear_combination w k * d k
  have g1 : α * gram v w = 0 := by unfold gram; linear_combination dot w w * d1 - dot v w * d2
  have g2 : β * gram v w = 0 := by unfold gram; linear_combination dot v v * d2 - dot v w * d1
  rcases ne with h' | h'
  · exact h.ne' ((mul_eq_zero.mp g1).resolve_left h')
  · exact h.ne' ((mul_eq_zero.mp g2).resolve_left h')

/-- no real form is positive at `a`, `b` and negative at `x` -/
def NoCut (a b x : Fin 5 → ℝ) : Prop := ∀ c, ¬ (0 < dot c a ∧ 0 < dot c b ∧ dot c x < 0)

/-- a small change -/
lemma small_ch {p q : ℝ} (hp : 0 < p) : ∃ ε > 0, 0 < p + ε * q := ⟨p / (2 * (|q| + 1)), by positivity, by
  have h1 : p / (2 * (|q| + 1)) * |q| ≤ p / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg q]
  have h2 : -(p / (2 * (|q| + 1)) * |q|) ≤ p / (2 * (|q| + 1)) * q := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le q) (by positivity)
  linarith⟩

lemma NoCut.x {a b x h : Fin 5 → ℝ} (N : NoCut a b x) (g : 0 < gram a b) (ha : dot h a = 0) (hb : dot h b = 0) : dot h x = 0 := by
  have key : ∀ h, dot h a = 0 → dot h b = 0 → ¬ dot h x < 0 := fun h ha hb hx => by
    obtain ⟨e, e1, e2⟩ := solve g 1 1
    obtain ⟨ε, ε0, hε⟩ := small_ch (q := -dot e x) (neg_pos.mpr hx)
    refine N (h + ε • e) ⟨?_, ?_, ?_⟩ <;> rw [dot_add, dot_smul]
    · rw [ha, e1]; linarith
    · rw [hb, e2]; linarith
    · linarith
  refine le_antisymm ?_ (not_lt.mp (key h ha hb))
  have := not_lt.mp (key (-h) (by rw [dot_neg, ha, neg_zero]) (by rw [dot_neg, hb, neg_zero]))
  rw [dot_neg] at this; linarith

lemma NoCut.b {a b x h : Fin 5 → ℝ} (N : NoCut a b x) (g : 0 < gram a x) (ha : dot h a = 0) (hx : dot h x = 0) : dot h b = 0 := by
  have key : ∀ h, dot h a = 0 → dot h x = 0 → ¬ 0 < dot h b := fun h ha hx hb => by
    obtain ⟨e, e1, e2⟩ := solve g 1 (-1)
    obtain ⟨ε, ε0, hε⟩ := small_ch (q := dot e b) hb
    refine N (h + ε • e) ⟨?_, ?_, ?_⟩ <;> rw [dot_add, dot_smul]
    · rw [ha, e1]; linarith
    · exact hε
    · rw [hx, e2]; linarith
  refine le_antisymm (not_lt.mp (key h ha hx)) ?_
  have := not_lt.mp (key (-h) (by rw [dot_neg, ha, neg_zero]) (by rw [dot_neg, hx, neg_zero]))
  rw [dot_neg] at this; linarith

lemma NoCut.swap {a b x : Fin 5 → ℝ} (N : NoCut a b x) : NoCut b a x := fun c h => N c ⟨h.2.1, h.1, h.2.2⟩

/-- **any two in a hyperplane: the third too** -/
lemma NoCut.third {p : Fin 3 → Fin 5 → ℝ} (N : NoCut (p 0) (p 1) (p 2)) (g : ∀ i j, i ≠ j → 0 < gram (p i) (p j)) {h : Fin 5 → ℝ} {i j : Fin 3} (hij : i ≠ j)
    (hi : dot h (p i) = 0) (hj : dot h (p j) = 0) : ∀ k, dot h (p k) = 0 := by
  have g01 := g 0 1 (by decide); have g02 := g 0 2 (by decide); have g12 := g 1 2 (by decide)
  have all : dot h (p 0) = 0 ∧ dot h (p 1) = 0 ∧ dot h (p 2) = 0 := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨hi, hj, N.x g01 hi hj⟩
      | exact ⟨hj, hi, N.x g01 hj hi⟩
      | exact ⟨hi, N.b g02 hi hj, hj⟩
      | exact ⟨hj, N.b g02 hj hi, hi⟩
      | exact ⟨N.swap.b g12 hi hj, hi, hj⟩
      | exact ⟨N.swap.b g12 hj hi, hj, hi⟩
  intro k; fin_cases k; exacts [all.1, all.2.1, all.2.2]

/-- rational forms with given signs -/
lemma rat_open {S : Set (Fin 5 → ℝ)} (hS : IsOpen S) (ne : S.Nonempty) : ∃ c : Fin 5 → ℚ, (fun k => (c k : ℝ)) ∈ S := by
  have d : DenseRange fun c : Fin 5 → ℚ => fun k => (c k : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_, h, c, rfl⟩ := d.inter_open_nonempty S hS ne
  exact ⟨c, h⟩

lemma opos (a : Fin 5 → ℝ) : IsOpen {c : Fin 5 → ℝ | 0 < dot c a} := isOpen_lt continuous_const (dot_cont a)
lemma oneg (a : Fin 5 → ℝ) : IsOpen {c : Fin 5 → ℝ | dot c a < 0} := isOpen_lt (dot_cont a) continuous_const

lemma rat_signs {a b : Fin 5 → ℝ} (h : 0 < gram a b) : ∃ c : Fin 5 → ℚ, 0 < dot (fun k => (c k : ℝ)) a ∧ 0 < dot (fun k => (c k : ℝ)) b := by
  obtain ⟨e, e1, e2⟩ := solve h 1 1
  exact rat_open (S := {c | 0 < dot c a ∧ 0 < dot c b}) ((opos a).inter (opos b)) ⟨e, by rw [e1]; exact one_pos, by rw [e2]; exact one_pos⟩

namespace Ctx
variable (Y : Ctx)

/-- the real vector of a corner in the picture `u` -/
noncomputable def ub (u : Fin 5 → Fin 5 → K) (i : Fin 3) (y : Pt (Y.P i)) : Fin 5 → ℝ := fun k => st (Y.val i (u k) y)

/-- a real combination of the rows -/
noncomputable def cb (c : Fin 5 → ℝ) (u : Fin 5 → Fin 5 → K) : Fin 5 → K := ∑ k, cK (c k) • u k

variable {Y} {u : Fin 5 → Fin 5 → K}

lemma val_cb (c : Fin 5 → ℝ) (i) (y) : Y.val i (cb c u) y = ∑ k, cK (c k) * Y.val i (u k) y := Y.val_sum i _ _ _ y
lemma fi_cb {c : Fin 5 → ℝ} {i} {y} (h : ∀ k, Fi (Y.val i (u k) y)) : Fi (Y.val i (cb c u) y) := by rw [val_cb]; exact Fi.sum fun k _ => (Fi.cK _).mul (h k)
lemma st_cb {c : Fin 5 → ℝ} {i} {y} (h : ∀ k, Fi (Y.val i (u k) y)) : st (Y.val i (cb c u) y) = dot c (Y.ub u i y) := by
  rw [val_cb, st_sum fun k _ => (Fi.cK _).mul (h k)]
  exact sum_congr rfl fun k _ => by rw [st_mul (Fi.cK _) (h k), st_cK]; rfl

variable (Y u) in
/-- **no real cut** -/
theorem noCut : ∀ᵐ m ∂Y.mM, (∀ i k, Fi (Y.val i (u k) (Y.pi i m))) → NoCut (Y.ub u 0 (Y.pi 0 m)) (Y.ub u 1 (Y.pi 1 m)) (Y.ub u 2 (Y.pi 2 m)) := by
  have h : ∀ᵐ m ∂Y.mM, ∀ c : Fin 5 → ℚ, ¬ (0 < Y.val 0 (cb (fun k => (c k : ℝ)) u) (Y.pi 0 m) ∧ 0 < Y.val 1 (cb (fun k => (c k : ℝ)) u) (Y.pi 1 m) ∧ Y.val 2 (cb (fun k => (c k : ℝ)) u) (Y.pi 2 m) < 0) :=
    ae_all_iff.mpr fun c => Y.cut1 _
  filter_upwards [h] with m hm hf c hc
  obtain ⟨c', h1, h2, h3⟩ := rat_open (S := {c | 0 < dot c (Y.ub u 0 (Y.pi 0 m)) ∧ 0 < dot c (Y.ub u 1 (Y.pi 1 m)) ∧ dot c (Y.ub u 2 (Y.pi 2 m)) < 0})
    ((opos _).inter ((opos _).inter (oneg _))) ⟨c, hc⟩
  refine hm c' ⟨pos_of_st (fi_cb (hf 0)) (by rw [st_cb (hf 0)]; exact h1), pos_of_st (fi_cb (hf 1)) (by rw [st_cb (hf 1)]; exact h2), neg_of_st (fi_cb (hf 2)) (by rw [st_cb (hf 2)]; exact h3)⟩

lemma cK_lt {a b : ℝ} (h : a < b) : cK a < cK b := cK.monotone'.strictMono_of_injective cK.toRingHom.injective h

/-- multiples of a number with positive standard part -/
lemma mult {f h : K} (hf : Fi f) (hh : Fi h) (p : 0 < st h) : ∃ k0 : ℕ, ∀ k ≥ k0, |f| < (k : K) * h := by
  obtain ⟨a, ha⟩ := fi_ex hf
  have h1 := lt_of_st (r := st h / 2) hh (by linarith)
  obtain ⟨k0, hk⟩ := exists_nat_gt ((a : ℝ) / (st h / 2))
  refine ⟨k0, fun k hk' => lt_of_le_of_lt ha ?_⟩
  have q : (a : ℝ) < k * (st h / 2) := by
    rw [div_lt_iff₀ (by linarith)] at hk
    refine hk.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (by linarith))
  have q' : (a : K) < k * cK (st h / 2) := by
    have := cK_lt q; rwa [map_mul, map_natCast, map_natCast] at this
  exact q'.trans_le (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _))

lemma mult' {f h : K} (hf : ¬ Fi f) (hh : Fi h) (k : ℕ) : |(k : K) * h| < |f| := by
  obtain ⟨a, ha⟩ := fi_ex hh
  have := not_fi hf (k * a)
  refine lt_of_le_of_lt ?_ this
  rw [abs_mul, Nat.abs_cast]; push_cast
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

variable (Y u) in
/-- **a form that is finite at two corners is finite at the third** -/
theorem fi_third (f : Fin 5 → K) : ∀ᵐ m ∂Y.mM, (∀ i k, Fi (Y.val i (u k) (Y.pi i m))) → (∀ i j, i ≠ j → 0 < gram (Y.ub u i (Y.pi i m)) (Y.ub u j (Y.pi j m))) →
    ∀ i j, i ≠ j → Fi (Y.val i f (Y.pi i m)) → Fi (Y.val j f (Y.pi j m)) → ∀ k, Fi (Y.val k f (Y.pi k m)) := by
  have h : ∀ᵐ m ∂Y.mM, ∀ (c : Fin 5 → ℚ) (k : ℕ),
      (¬ (0 < Y.val 0 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 0 m) ∧ 0 < Y.val 1 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 1 m) ∧ Y.val 2 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 2 m) < 0) ∧
      ¬ (Y.val 0 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 0 m) < 0 ∧ Y.val 1 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 1 m) < 0 ∧ 0 < Y.val 2 (f + (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 2 m))) ∧
      (¬ (0 < Y.val 0 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 0 m) ∧ 0 < Y.val 1 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 1 m) ∧ Y.val 2 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 2 m) < 0) ∧
      ¬ (Y.val 0 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 0 m) < 0 ∧ Y.val 1 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 1 m) < 0 ∧ 0 < Y.val 2 (f - (k : K) • cb (fun k => (c k : ℝ)) u) (Y.pi 2 m))) :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun k => (Y.cut2 _).and (Y.cut2 _)
  filter_upwards [h] with m H hf hg
  simp only [val_add, val_sub, val_smul] at H
  have g01 := hg 0 1 (by decide); have g02 := hg 0 2 (by decide); have g12 := hg 1 2 (by decide)
  set a := Y.val 0 f (Y.pi 0 m); set b := Y.val 1 f (Y.pi 1 m); set x := Y.val 2 f (Y.pi 2 m)
  -- the sign of `f` decides when it is not finite
  have dom : ∀ {f h : K}, ¬ Fi f → Fi h → ∀ k : ℕ, (0 < f → 0 < f + k * h ∧ 0 < f - k * h) ∧ (f < 0 → f + k * h < 0 ∧ f - k * h < 0) := fun {f h} hf hh k => by
    obtain ⟨h1, h2⟩ := abs_lt.mp (mult' hf hh k)
    exact ⟨fun p => by rw [abs_of_pos p] at h1 h2; constructor <;> linarith, fun p => by rw [abs_of_neg p] at h1 h2; constructor <;> linarith⟩
  have ne : ∀ {f : K}, ¬ Fi f → f < 0 ∨ 0 < f := fun h => lt_or_gt_of_ne fun e => h (by rw [e]; exact Fi.zero)
  have X : Fi a → Fi b → Fi x := fun ha hb => by
    by_contra hx
    obtain ⟨c, c1, c2⟩ := rat_signs g01
    rw [← st_cb (hf 0)] at c1; rw [← st_cb (hf 1)] at c2
    obtain ⟨k1, h1⟩ := mult ha (fi_cb (hf 0)) c1
    obtain ⟨k2, h2⟩ := mult hb (fi_cb (hf 1)) c2
    obtain ⟨p1, p2⟩ := abs_lt.mp (h1 (max k1 k2) (le_max_left _ _)); obtain ⟨p3, p4⟩ := abs_lt.mp (h2 (max k1 k2) (le_max_right _ _))
    have d := dom hx (fi_cb (c := fun k => (c k : ℝ)) (hf 2)) (max k1 k2)
    have := H c (max k1 k2)
    rcases ne hx with s | s
    · exact this.1.1 ⟨by linarith, by linarith, (d.2 s).1⟩
    · exact this.2.2 ⟨by linarith, by linarith, (d.1 s).2⟩
  have two : ∀ {a b : Fin 5 → ℝ}, 0 < gram a b → ∃ c : Fin 5 → ℚ, 0 < dot (fun k => (c k : ℝ)) a ∧ dot (fun k => (c k : ℝ)) b < 0 := fun {a b} h => by
    obtain ⟨c, c1, c2⟩ := rat_signs (by rwa [gram_neg] : 0 < gram a (-b)); exact ⟨c, c1, by rw [dot_neg'] at c2; linarith⟩
  have neg_st : ∀ {h : K}, st h < 0 → 0 < st (-h) := fun h => by rw [st_neg]; linarith
  have B : Fi a → Fi x → Fi b := fun ha hx => by
    by_contra hb
    obtain ⟨c, c1, c2⟩ := two g02
    rw [← st_cb (hf 0)] at c1; rw [← st_cb (hf 2)] at c2
    obtain ⟨k1, h1⟩ := mult ha (fi_cb (hf 0)) c1
    obtain ⟨k2, h2⟩ := mult hx (fi_cb (hf 2)).neg (neg_st c2)
    obtain ⟨p1, p2⟩ := abs_lt.mp (h1 (max k1 k2) (le_max_left _ _)); obtain ⟨p3, p4⟩ := abs_lt.mp (h2 (max k1 k2) (le_max_right _ _))
    rw [mul_neg] at p3 p4
    have d := dom hb (fi_cb (c := fun k => (c k : ℝ)) (hf 1)) (max k1 k2)
    have := H c (max k1 k2)
    rcases ne hb with s | s
    · exact this.2.2 ⟨by linarith, (d.2 s).2, by linarith⟩
    · exact this.1.1 ⟨by linarith, (d.1 s).1, by linarith⟩
  have A : Fi b → Fi x → Fi a := fun hb hx => by
    by_contra ha
    obtain ⟨c, c1, c2⟩ := two g12
    rw [← st_cb (hf 1)] at c1; rw [← st_cb (hf 2)] at c2
    obtain ⟨k1, h1⟩ := mult hb (fi_cb (hf 1)) c1
    obtain ⟨k2, h2⟩ := mult hx (fi_cb (hf 2)).neg (neg_st c2)
    obtain ⟨p1, p2⟩ := abs_lt.mp (h1 (max k1 k2) (le_max_left _ _)); obtain ⟨p3, p4⟩ := abs_lt.mp (h2 (max k1 k2) (le_max_right _ _))
    rw [mul_neg] at p3 p4
    have d := dom ha (fi_cb (c := fun k => (c k : ℝ)) (hf 0)) (max k1 k2)
    have := H c (max k1 k2)
    rcases ne ha with s | s
    · exact this.2.2 ⟨(d.2 s).2, by linarith, by linarith⟩
    · exact this.1.1 ⟨(d.1 s).1, by linarith, by linarith⟩
  intro i j hij hi hj
  have all : Fi a ∧ Fi b ∧ Fi x := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨hi, hj, X hi hj⟩
      | exact ⟨hj, hi, X hj hi⟩
      | exact ⟨hi, B hi hj, hj⟩
      | exact ⟨hj, B hj hi, hi⟩
      | exact ⟨A hi hj, hi, hj⟩
      | exact ⟨A hj hi, hj, hi⟩
  intro k; fin_cases k; exacts [all.1, all.2.1, all.2.2]

/-! ### bases -/
variable (Y) in
/-- a picture whose rows from number `d` on are infinitely small -/
structure Pre (d : ℕ) (u : Fin 5 → Fin 5 → K) (G : Set (Pt Y.M)) : Prop where
  det : Matrix.det (u : Matrix (Fin 5) (Fin 5) K) ≠ 0
  mG : MeasurableSet G
  G0 : Y.mM G ≠ 0
  fin : ∀ m ∈ G, ∀ i k, Fi (Y.val i (u k) (Y.pi i m))
  inf : ∀ m ∈ G, ∀ i, ∀ k : Fin 5, d ≤ k → Sm (Y.val i (u k) (Y.pi i m))
  par : ∀ m ∈ G, ∀ i j, i ≠ j → 0 < gram (Y.ub u i (Y.pi i m)) (Y.ub u j (Y.pi j m))

variable (Y) in
/-- **base** of dimension `d`: in addition no hyperplane of the first `d` coordinates holds a positive share -/
structure Base (d : ℕ) (u : Fin 5 → Fin 5 → K) (G : Set (Pt Y.M)) : Prop extends Pre Y d u G where
  gen : ∀ c : Fin 5 → ℝ, (∀ k : Fin 5, d ≤ k → c k = 0) → c ≠ 0 → Y.mM (G ∩ {m | ∀ i, dot c (Y.ub u i (Y.pi i m)) = 0}) = 0

lemma mub (u) (i) (k) : Measurable fun m => Y.ub u i (Y.pi i m) k := meas_st (Y.ivm i (u k))
lemma mdot (u) (i) (c : Fin 5 → ℝ) : Measurable fun m => dot c (Y.ub u i (Y.pi i m)) := Finset.measurable_sum _ fun k _ => (mub u i k).const_mul _
lemma mhyp (u) (c : Fin 5 → ℝ) : MeasurableSet {m | ∀ i, dot c (Y.ub u i (Y.pi i m)) = 0} := by
  simp only [Set.setOf_forall]; exact MeasurableSet.iInter fun i => (mdot u i c) (measurableSet_singleton 0)

/-- one row is replaced by a combination and put on place `t` -/
noncomputable def rw' (u : Fin 5 → Fin 5 → K) (j t : Fin 5) (f : Fin 5 → K) : Fin 5 → Fin 5 → K := fun k => if Equiv.swap t j k = j then f else u (Equiv.swap t j k)

lemma rw_det {j t : Fin 5} {c : Fin 5 → K} (hu : Matrix.det (u : Matrix (Fin 5) (Fin 5) K) ≠ 0) (hc : c j ≠ 0) :
    Matrix.det (rw' u j t (∑ k, c k • u k) : Matrix (Fin 5) (Fin 5) K) ≠ 0 := by
  have e : (rw' u j t (∑ k, c k • u k) : Matrix (Fin 5) (Fin 5) K) = ((Matrix.of u).updateRow j (∑ k, c k • (Matrix.of u) k)).submatrix (Equiv.swap t j) id := by
    ext k l; rw [Matrix.submatrix_apply, Matrix.updateRow_apply]; simp only [rw', id]; split_ifs <;> rfl
  rw [e, Matrix.det_permute, Matrix.det_updateRow_sum]
  refine mul_ne_zero ?_ (mul_ne_zero hc hu)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap t j)) with h | h <;> rw [h] <;> simp

/-- **a base exists** -/
theorem exists_base {G : Set (Pt Y.M)} {d : ℕ} (H : Y.Pre d u G) : ∃ d u G, Y.Base d u G := by
  classical
  have ex : ∃ d, ∃ u G, Y.Pre d u G := ⟨d, u, G, H⟩
  obtain ⟨u, G, h⟩ := Nat.find_spec ex
  set d := Nat.find ex with hd
  refine ⟨d, u, G, h, fun c hc c0 => ?_⟩
  by_contra ne
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by by_contra hh; push Not at hh; exact c0 (funext hh)
  have jd : (j : ℕ) < d := by by_contra hh; exact hj (hc j (not_lt.mp hh))
  have j5 := j.2
  have d5 : d ≤ 5 := Nat.find_min' ex ⟨u, G, h.det, h.mG, h.G0, h.fin, fun m hm i k hk => absurd k.2 (not_lt.mpr hk), h.par⟩
  let t : Fin 5 := ⟨d - 1, by omega⟩
  refine Nat.find_min ex (show d - 1 < d by omega) ⟨rw' u j t (cb c u), _, rw_det h.det (c := fun k => cK (c k)) (by simpa using hj), h.mG.inter (mhyp u c), ne, ?_, ?_, ?_⟩
  · rintro m ⟨hm, _⟩ i k; unfold rw'; split_ifs
    · exact fi_cb (h.fin m hm i)
    · exact h.fin m hm i _
  · rintro m ⟨hm, hz⟩ i k hk; unfold rw'; split_ifs with e
    · exact (sm_iff (fi_cb (h.fin m hm i))).mpr (by rw [st_cb (h.fin m hm i)]; exact hz i)
    · refine h.inf m hm i _ ?_
      have k1 : k ≠ t := fun e' => e (by rw [e', Equiv.swap_apply_left])
      by_cases k2 : k = j
      · rw [k2] at hk ⊢; rw [Equiv.swap_apply_right]
        have : j = t := Fin.ext (show (j : ℕ) = d - 1 by omega)
        exact absurd (k2.trans this) k1
      · rw [Equiv.swap_apply_of_ne_of_ne k1 k2]
        have : (k : ℕ) ≠ d - 1 := fun e' => k1 (Fin.ext e')
        omega
  · rintro m ⟨hm, hz⟩ i i' hii
    refine gram_of (h.par m hm i i' hii) fun α β dep => ?_
    -- the coordinates other than `j`
    have oth : ∀ k, k ≠ j → α * Y.ub u i (Y.pi i m) k + β * Y.ub u i' (Y.pi i' m) k = 0 := fun k hk => by
      have := dep (Equiv.swap t j k)
      simp only [ub, rw', Equiv.swap_apply_self, if_neg hk] at this; exact this
    have z : c j * (α * Y.ub u i (Y.pi i m) j + β * Y.ub u i' (Y.pi i' m) j) = 0 := by
      have z1 : ∑ k, c k * (α * Y.ub u i (Y.pi i m) k + β * Y.ub u i' (Y.pi i' m) k) = α * dot c (Y.ub u i (Y.pi i m)) + β * dot c (Y.ub u i' (Y.pi i' m)) := by
        unfold dot; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [hz i, hz i', mul_zero, mul_zero, add_zero] at z1
      rw [← z1, sum_eq_single_of_mem j (mem_univ _) fun k _ hk => by rw [oth k hk, mul_zero]]
    intro k
    by_cases hk : k = j
    · rw [hk]; exact (mul_eq_zero.mp z).resolve_left hj
    · exact oth k hk

/-- **(B3)**: for a base of largest dimension a new form is on a positive share a real combination of the first `d` rows -/
theorem Base.ext {d : ℕ} {G : Set (Pt Y.M)} (h : Y.Base d u G) (mx : ∀ u' G', ¬ Y.Base (d + 1) u' G') {j : Fin 5} (hj : d ≤ j) {c : Fin 5 → K} (cj : c j ≠ 0) {G' : Set (Pt Y.M)} (sG : G' ⊆ G)
    (mG' : MeasurableSet G') (G0 : Y.mM G' ≠ 0) (hf : ∀ m ∈ G', ∀ i, Fi (Y.val i (∑ k, c k • u k) (Y.pi i m))) :
    ∃ r : Fin 5 → ℝ, (∀ k : Fin 5, d ≤ k → r k = 0) ∧ Y.mM (G' ∩ {m | ∀ i, st (Y.val i (∑ k, c k • u k) (Y.pi i m)) = dot r (Y.ub u i (Y.pi i m))}) ≠ 0 := by
  classical
  by_contra hc; push Not at hc
  set f := ∑ k, c k • u k with hfd
  let t : Fin 5 := ⟨d, lt_of_le_of_lt hj j.2⟩
  -- the rows of the new picture
  have r1 : rw' u j t f t = f := by simp [rw']
  have r2 : ∀ k : Fin 5, k < t → rw' u j t f k = u k := fun k hk => by
    have k1 : k ≠ t := hk.ne
    have k2 : k ≠ j := fun e => by rw [e] at hk; exact absurd (show (j : ℕ) < d from hk) (not_lt.mpr hj)
    simp only [rw', Equiv.swap_apply_of_ne_of_ne k1 k2, if_neg k2]
  have r3 : ∀ k : Fin 5, t < k → ∃ k' : Fin 5, d ≤ k' ∧ rw' u j t f k = u k' := fun k hk => by
    have k1 : k ≠ t := hk.ne'
    by_cases k2 : k = j
    · have : t ≠ j := fun e => k1 (k2.trans e.symm)
      exact ⟨t, le_rfl, by simp only [rw', k2, Equiv.swap_apply_right, if_neg this]⟩
    · exact ⟨k, le_of_lt hk, by simp only [rw', Equiv.swap_apply_of_ne_of_ne k1 k2, if_neg k2]⟩
  have tri : ∀ k : Fin 5, k < t ∨ k = t ∨ t < k := fun k => lt_trichotomy k t
  refine mx (rw' u j t f) G' ⟨⟨rw_det h.det cj, mG', G0, fun m hm i k => ?_, fun m hm i k hk => ?_, fun m hm i i' hii => ?_⟩, fun e he e0 => ?_⟩
  · unfold rw'; split_ifs
    · exact hf m hm i
    · exact h.fin m (sG hm) i _
  · obtain ⟨k', h1, h2⟩ := r3 k (show d < (k : ℕ) from hk)
    rw [h2]; exact h.inf m (sG hm) i k' h1
  · refine gram_of (h.par m (sG hm) i i' hii) fun α β dep k => ?_
    by_cases hk : k < t
    · have := dep k; simp only [ub, r2 k hk] at this; exact this
    · have hk : d ≤ (k : ℕ) := not_lt.mp hk
      simp only [ub, (h.inf m (sG hm) i k hk).st, (h.inf m (sG hm) i' k hk).st]; ring
  · -- the new hyperplane
    have val : ∀ m ∈ G', ∀ i, dot e (Y.ub (rw' u j t f) i (Y.pi i m)) = dot (fun k => if k < t then e k else 0) (Y.ub u i (Y.pi i m)) + e t * st (Y.val i f (Y.pi i m)) := fun m hm i => by
      have e1 : dot e (Y.ub (rw' u j t f) i (Y.pi i m)) = ∑ k ∈ univ.erase t, e k * Y.ub (rw' u j t f) i (Y.pi i m) k + e t * Y.ub (rw' u j t f) i (Y.pi i m) t := (sum_erase_add _ _ (mem_univ t)).symm
      have e2 : dot (fun k => if k < t then e k else 0) (Y.ub u i (Y.pi i m)) = ∑ k ∈ univ.erase t, (if k < t then e k else 0) * Y.ub u i (Y.pi i m) k := by
        unfold dot; rw [← sum_erase_add _ _ (mem_univ t)]; simp only [lt_irrefl, if_false, zero_mul, add_zero]
      rw [e1, e2]
      refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) (by simp only [ub, r1])
      rcases tri k with h1 | h1 | h1
      · rw [if_pos h1]; simp only [ub, r2 k h1]
      · exact absurd h1 (mem_erase.mp hk).1
      · rw [if_neg (not_lt.mpr h1.le), he k (show d + 1 ≤ (k : ℕ) from h1), zero_mul, zero_mul]
    have supp : ∀ k : Fin 5, d ≤ k → (fun k => if k < t then e k else 0) k = 0 := fun k hk => if_neg (not_lt.mpr (show t ≤ k from hk))
    by_cases et : e t = 0
    · refine measure_mono_null ?_ (h.gen (fun k => if k < t then e k else 0) supp fun e' => e0 (funext fun k => ?_))
      · rintro m ⟨hm, hz⟩; refine ⟨sG hm, fun i => ?_⟩
        have := hz i; rw [val m hm i, et, zero_mul, add_zero] at this; exact this
      · rcases tri k with h1 | h1 | h1
        · have := congrFun e' k; simpa [h1] using this
        · rw [h1]; exact et
        · exact he k (show d + 1 ≤ (k : ℕ) from h1)
    · refine measure_mono_null ?_ (hc ((-(e t)⁻¹) • fun k => if k < t then e k else 0) fun k hk => (congrArg (fun z => (-(e t)⁻¹) • z) (supp k hk)).trans (smul_zero _))
      rintro m ⟨hm, hz⟩; refine ⟨hm, fun i => ?_⟩
      have := hz i; rw [val m hm i] at this
      rw [dot_smul]; field_simp; linarith

lemma Pre.mono {d : ℕ} {G G' : Set (Pt Y.M)} (h : Y.Pre d u G) (s : G' ⊆ G) (m : MeasurableSet G') (h0 : Y.mM G' ≠ 0) : Y.Pre d u G' :=
  ⟨h.det, m, h0, fun m hm => h.fin m (s hm), fun m hm => h.inf m (s hm), fun m hm => h.par m (s hm)⟩
lemma Base.mono {d : ℕ} {G G' : Set (Pt Y.M)} (h : Y.Base d u G) (s : G' ⊆ G) (m : MeasurableSet G') (h0 : Y.mM G' ≠ 0) : Y.Base d u G' :=
  ⟨h.toPre.mono s m h0, fun c h1 h2 => measure_mono_null (Set.inter_subset_inter_left _ s) (h.gen c h1 h2)⟩
end Ctx
end Shapes.Loeb
