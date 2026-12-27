import Bend.Cut2

/-!
# P1088, P1099: the members at one hub (Lemmas 3, 4 of P1099 in terms of the value at the hub)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Two
variable (Y : Two)

/-- member that obeys (Cut) at all points of `Λ`, at the hub `x` -/
def R (v : Fin 5 → K) (Λ : Subfield K) (x : Pt Y.X) : Set (Pt Y.M) := {m | m ∈ Y.G ∧ eqv (Y.pX m) x ∧ ∀ k ∈ Λ, ∀ l ∈ Λ, ∀ k' ∈ Λ, ∀ l' ∈ Λ,
  CutAt (Y.eA v k l (Y.pA m)) (Y.eB v k l (Y.pB m)) (Y.eX v k l x) (Y.t x) (Y.a2 (Y.pA m)) (Y.b1 (Y.pB m)) k' l'}

/-- **generic hub** for the form `v` -/
structure At (v : Fin 5 → K) (Λ : Subfield K) (x : Pt Y.X) : Prop where
  ae : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → m ∈ Y.R v Λ x
  gen : Y.kx x Y.G ≠ 0 → ∀ c ∈ Λ, s (Y.t x) ≠ s c

variable {Y} {v : Fin 5 → K} {Λ : Subfield K} {x : Pt Y.X}

lemma R.sw {m : Pt Y.M} (h : m ∈ Y.R v Λ x) : m ∈ Y.swap.R v Λ x := by
  refine ⟨h.1, h.2.1, fun k hk l hl k' hk' l' hl' σ hσ h1 h2 => ?_⟩
  have t0 := Y.tp x
  have p := h.2.2 l hl k hk l' hl' k' hk' σ hσ (by
    have e : σ * (Y.eA v l k (Y.pA m) - k' - l' * Y.a2 (Y.pA m)) = σ * (Y.swap.eB v k l (Y.swap.pB m) - k' - l' * Y.swap.b1 (Y.swap.pB m)) := rfl
    rw [e]; exact h2) (by
    have e : σ * (Y.eB v l k (Y.pB m) - l' - k' * Y.b1 (Y.pB m)) = σ * (Y.swap.eA v k l (Y.swap.pA m) - l' - k' * Y.swap.a2 (Y.swap.pA m)) := rfl
    rw [e]; exact h1)
  have e : Y.swap.eX v k l x = Y.eX v l k x / Y.t x := Y.swX v l k x
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  rw [e, e']
  have : σ * (Y.eX v l k x / Y.t x - l' - k' * (1 / Y.t x)) = σ * (Y.eX v l k x - k' - l' * Y.t x) / Y.t x := by
    have : Y.t x ≠ 0 := t0.ne'
    field_simp; ring
  rw [this]; exact div_nonneg p t0.le
lemma R.sw' {m : Pt Y.M} (h : m ∈ Y.swap.R v Λ x) : m ∈ Y.R v Λ x := by
  refine ⟨h.1, h.2.1, fun k hk l hl k' hk' l' hl' σ hσ h1 h2 => ?_⟩
  have t0 := Y.tp x
  have p := h.2.2 l hl k hk l' hl' k' hk' σ hσ h2 h1
  have e : Y.swap.eX v l k x = Y.eX v k l x / Y.t x := Y.swX v k l x
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  rw [e, e'] at p
  have : σ * (Y.eX v k l x / Y.t x - k' - l' * (1 / Y.t x)) = σ * (Y.eX v k l x - l' - k' * Y.t x) / Y.t x := by
    have : Y.t x ≠ 0 := t0.ne'
    field_simp; ring
  rw [this] at p
  have := mul_nonneg p (show (0 : K) ≤ Y.t x from t0.le)
  rwa [div_mul_cancel₀ _ (show Y.t x ≠ 0 from t0.ne')] at this

lemma At.swap (h : Y.At v Λ x) : Y.swap.At v Λ x where
  ae := h.ae.mono fun m hm hG => R.sw (hm hG)
  gen := fun hG c hc e => h.gen hG c⁻¹ (inv_mem hc) (by
    have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
    have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
    rw [e'] at e
    have c0 : c ≠ 0 := fun h0 => by rw [h0, s_top.mpr rfl, s_top] at e; exact one_div_ne_zero t0 e
    rw [← s_mul_eq c0, inv_mul_cancel₀ c0, mul_comm, ← s_mul_eq (one_div_ne_zero t0), one_mul, mul_assoc, mul_one_div_cancel t0, mul_one]
    exact e.symm)

/-- almost all hubs are generic -/
theorem at_ae (hΛ : Y.Nums v Λ) : ∀ᵐ x ∂Y.mX, Y.At v Λ x := by
  haveI := hΛ.ct.to_subtype
  have h1 : ∀ᵐ m ∂Y.mM, ∀ (k l k' l' : Λ), m ∈ Y.G → (0 < Y.eA v (k + k') (l + l') (Y.pA m) → 0 < Y.eB v (k + k') (l + l') (Y.pB m) → 0 ≤ Y.eX v (k + k') (l + l') (Y.pX m)) ∧
      (Y.eA v (k + k') (l + l') (Y.pA m) < 0 → Y.eB v (k + k') (l + l') (Y.pB m) < 0 → Y.eX v (k + k') (l + l') (Y.pX m) ≤ 0) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ae_all_iff.mpr fun k' => ae_all_iff.mpr fun l' => by
      filter_upwards [Y.cut (Y.sh v (k + k') (l + l'))] with m hm
      rw [Y.fa_sh, Y.fb_sh, Y.fx_sh] at hm; exact hm
  have h2 : ∀ᵐ m ∂Y.mM, ∀ c : Λ, ¬ (m ∈ Y.G ∧ s (Y.t (Y.pX m)) = s (c : K)) := ae_all_iff.mpr fun c => measure_eq_zero_iff_ae_notMem.mp (Y.nt (s (c : K)))
  filter_upwards [Y.ae_kx h1, Y.ae_kx h2] with x h1 h2
  have ae : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → m ∈ Y.R v Λ x := by
    filter_upwards [h1, Y.kx_at x] with m h3 h4 hG
    refine ⟨hG, h4, fun k hk l hl k' hk' l' hl' σ hσ p1 p2 => ?_⟩
    have h5 := h3 ⟨k, hk⟩ ⟨l, hl⟩ ⟨k', hk'⟩ ⟨l', hl'⟩ hG
    simp only at h5
    have ea : Y.eA v (k + k') (l + l') (Y.pA m) = Y.eA v k l (Y.pA m) - l' - k' * Y.a2 (Y.pA m) := by unfold eA; ring
    have eb : Y.eB v (k + k') (l + l') (Y.pB m) = Y.eB v k l (Y.pB m) - k' - l' * Y.b1 (Y.pB m) := by unfold eB; ring
    have ex : Y.eX v (k + k') (l + l') (Y.pX m) = Y.eX v k l x - l' - k' * Y.t x := by rw [h4.ev (Y.iX v _ _)]; unfold eX; ring
    rw [ea, eb, ex] at h5
    rcases hσ with rfl | rfl
    · simp only [one_mul] at *; exact h5.1 p1 p2
    · simp only [neg_mul, one_mul, neg_pos, neg_nonneg] at *; exact h5.2 p1 p2
  refine ⟨ae, fun hz c hc e => ?_⟩
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, m ∈ Y.G ∧ (∀ c : Λ, ¬ (m ∈ Y.G ∧ s (Y.t (Y.pX m)) = s (c : K))) ∧ eqv (Y.pX m) x := by
    by_contra hc
    exact hz (null_ae (h2.and (Y.kx_at x)) fun m hm h => hc ⟨m, hm, h.1, h.2⟩)
  refine hm2 ⟨c, hc⟩ ⟨hm1, ?_⟩
  have : Y.t (Y.pX m) = Y.t x := hm3.ev (Y.ix _)
  rw [this]; exact e

/-! ### facts at a generic hub -/
lemma s_lt1 {x y : K} (h : s x < s y) (n : ℕ) : (n : K) * |y| < |x| := s_lt.mp h n

lemma R.bd {m : Pt Y.M} (h : m ∈ Y.R v Λ x) : 0 < Y.t x ∧ 1000 * Y.τ ≤ Y.t x ∧ 1000 * (Y.ε * Y.t x) ≤ 1 ∧ |Y.a2 (Y.pA m)| ≤ Y.τ ∧ |Y.b1 (Y.pB m)| ≤ Y.ε := by
  have t0 : 0 < Y.t x := Y.tp x
  have e : Y.t (Y.pX m) = Y.t x := h.2.1.ev (Y.ix _)
  have h1 := s_lt1 (Y.tτ m h.1) 1000
  have h2 := s_lt1 (Y.tε m h.1) 1000
  change _ * |Y.τ| < |Y.t (Y.pX m)| at h1
  change _ * |Y.ε * Y.t (Y.pX m)| < |1| at h2
  rw [e, abs_of_pos Y.τ0, abs_of_pos t0] at h1
  rw [e, abs_one, abs_of_pos (mul_pos Y.ε0 t0)] at h2
  exact ⟨t0, by exact_mod_cast h1.le, by exact_mod_cast h2.le, Y.aτ m h.1, Y.bε m h.1⟩

lemma quA (hΛ : Y.Nums v Λ) {k l : K} (hk : k ∈ Λ) (hl : l ∈ Λ) (x : Pt Y.X) : ∃ c : ℕ → K, (∀ i, c i ∈ Λ) ∧ Qu (Y.kx x) (fun m => |Y.eA v k l (Y.pA m)|) c := by
  obtain ⟨c, h1, h2⟩ := hΛ.qA k hk l hl
  exact ⟨c, h1, fun J hJ h0 => h2 J hJ fun hz => h0 (nonpos_iff_eq_zero.mp ((Y.kx_a x ((fun y => |Y.eA v k l y|) ⁻¹' J)).trans hz.le))⟩
lemma quB (hΛ : Y.Nums v Λ) {k l : K} (hk : k ∈ Λ) (hl : l ∈ Λ) (x : Pt Y.X) : ∃ c : ℕ → K, (∀ i, c i ∈ Λ) ∧ Qu (Y.kx x) (fun m => |Y.eB v k l (Y.pB m)|) c := by
  obtain ⟨c, h1, h2⟩ := hΛ.qB k hk l hl
  exact ⟨c, h1, fun J hJ h0 => h2 J hJ fun hz => h0 (nonpos_iff_eq_zero.mp ((Y.kx_b x ((fun y => |Y.eB v k l y|) ⁻¹' J)).trans hz.le))⟩

/-- a property that fails only on a null part of the regular members holds almost always -/
lemma At.by (h : Y.At v Λ x) {P : Pt Y.M → Prop} (H : Y.kx x {m | m ∈ Y.R v Λ x ∧ ¬ P m} = 0) : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → P m := by
  filter_upwards [h.ae, measure_eq_zero_iff_ae_notMem.mp H] with m h1 h2 hG
  by_contra hc; exact h2 ⟨h1 hG, hc⟩
lemma ex_of {S : Set (Pt Y.M)} (h : Y.kx x S ≠ 0) : ∃ m, m ∈ S := by
  by_contra hc; push Not at hc
  exact h (by rw [Set.eq_empty_iff_forall_notMem.mpr hc]; exact measure_empty)
lemma ntop {x y : K} (h : s x < s y) : x ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at h; exact not_top_lt h

variable {k l : K}

lemma R.z1 {m : Pt Y.M} (h : m ∈ Y.R v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) {σ c d : K} (hσ : σ = 1 ∨ σ = -1) (hc : c ∈ Λ) (hd : d ∈ Λ) (c0 : 0 < c) (d0 : 0 ≤ d)
    (hA : 2 * c ≤ σ * Y.eA v k l (Y.pA m)) (hB : -d ≤ σ * Y.eB v k l (Y.pB m)) (h1 : 8 * (d * Y.t x) ≤ c) (h2 : 4 * |Y.eX v k l x| < c) : False := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := R.bd h
  have hσ' : σ ∈ Λ := by rcases hσ with rfl | rfl; exacts [one_mem _, neg_mem (one_mem _)]
  have two : (2 : K) ∈ Λ := by exact_mod_cast natCast_mem Λ 2
  exact Shapes.Loeb.z1 p1 p2 p3 Y.τ0 Y.ε0 p4 p5 hσ c0 d0 hA hB h1 h2 (h.2.2 k hk l hl _ (neg_mem (mul_mem hσ' (add_mem (mul_mem two hd) (mul_mem two (mul_mem hΛ.ε hc))))) _ (mul_mem hσ' hc))

lemma sgn_ex (z : K) : ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ σ * z = |z| := by
  rcases le_total 0 z with h | h
  · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
lemma sgn_ge {σ : K} (hσ : σ = 1 ∨ σ = -1) (z : K) : -|z| ≤ σ * z := by
  rcases hσ with rfl | rfl
  · rw [one_mul]; exact neg_abs_le z
  · rw [neg_one_mul]; exact neg_le_neg (le_abs_self z)
lemma half_mem {c : K} (hc : c ∈ Λ) : c / 2 ∈ Λ := div_mem hc (by exact_mod_cast natCast_mem Λ 2)

/-- **opposite signs** of a member that is far compared with the hub -/
lemma At.opp (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → Y.eA v k l (Y.pA m) * Y.eB v k l (Y.pB m) < 0 := by
  refine h.by ?_
  by_contra h0
  obtain ⟨c, hc, q⟩ := quA hΛ hk hl x
  obtain ⟨i, h1, m1, hm1, h2⟩ := q.hi h0
  obtain ⟨m, hm, h3⟩ := ex_of h1
  have hm2 := hm.2; have hm12 := hm1.2; push Not at hm2 hm12
  have h3 : c i ≤ |Y.eA v k l (Y.pA m)| := h3
  have c0 : 0 < c i := (abs_pos.mpr (ntop hm12.1)).trans_le h2
  have h4 : s (c i) < s (Y.eX v k l x) := (s_le_of_abs (by rw [abs_of_pos c0]; exact h2)).trans_lt hm12.1
  have h5 := s_lt1 h4 8
  rw [abs_of_pos c0] at h5; push_cast at h5
  obtain ⟨σ, hσ, e⟩ := sgn_ex (Y.eA v k l (Y.pA m))
  refine R.z1 hm.1 hΛ hk hl hσ (half_mem (hc i)) (zero_mem Λ) (half_pos c0) le_rfl (by rw [e]; linarith) ?_ (by rw [zero_mul, mul_zero]; linarith) (by linarith)
  have a0 : 0 < |Y.eA v k l (Y.pA m)| := c0.trans_le h3
  rw [neg_zero]
  have : 0 ≤ (σ * Y.eA v k l (Y.pA m)) * (σ * Y.eB v k l (Y.pB m)) := by
    have : (σ * Y.eA v k l (Y.pA m)) * (σ * Y.eB v k l (Y.pB m)) = (σ * σ) * (Y.eA v k l (Y.pA m) * Y.eB v k l (Y.pB m)) := by ring
    rw [this, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]; exact hm2.2
  rw [e] at this
  exact (mul_nonneg_iff_of_pos_left a0).mp this

/-- far for `a` implies far for `b` -/
lemma At.out_b (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.t x * Y.eB v k l (Y.pB m)) < s (Y.eX v k l x) := by
  refine h.by ?_
  by_contra h0
  obtain ⟨c, hc, q⟩ := quA hΛ hk hl x
  obtain ⟨d, hd, r⟩ := quB hΛ hk hl x
  obtain ⟨j, g1, m2, hm2, g2⟩ := r.lo h0
  obtain ⟨i, h1, m1, hm1, h2⟩ := q.hi g1
  obtain ⟨m, hm, h3⟩ := ex_of h1
  have hm22 := hm2.2; have hm12 := hm1.1.2; push Not at hm22 hm12
  have h3 : c i ≤ |Y.eA v k l (Y.pA m)| := h3
  have g3 : |Y.eB v k l (Y.pB m)| ≤ d j := hm.2
  have d0 : 0 ≤ d j := (abs_nonneg _).trans g3
  have t0 : 0 < Y.t x := Y.tp x
  have c0 : 0 < c i := (abs_pos.mpr (ntop hm12.1)).trans_le h2
  have h4 : s (c i) < s (Y.eX v k l x) := (s_le_of_abs (by rw [abs_of_pos c0]; exact h2)).trans_lt hm12.1
  have g4 : s (c i) < s (Y.t x * d j) := h4.trans_le (hm22.2.trans (s_le_of_abs (by
    rw [abs_mul, abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _))))
  have h5 := s_lt1 h4 8
  have g5 := s_lt1 g4 16
  rw [abs_of_pos c0] at h5 g5; rw [abs_of_nonneg (mul_nonneg t0.le d0)] at g5; push_cast at h5 g5
  obtain ⟨σ, hσ, e⟩ := sgn_ex (Y.eA v k l (Y.pA m))
  exact R.z1 hm.1.1 hΛ hk hl hσ (half_mem (hc i)) (hd j) (half_pos c0) d0 (by rw [e]; linarith) ((neg_le_neg g3).trans (sgn_ge hσ _)) (by linarith) (by linarith)

/-- far for `b` implies far for `a` -/
lemma At.out_a (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.t x * Y.eB v k l (Y.pB m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) := by
  have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
  filter_upwards [h.swap.out_b hΛ.swap hl hk] with m hm hG h1
  have e : Y.swap.eX v l k x = Y.eX v k l x / Y.t x := Y.swX v k l x
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  have := hm hG (by
    rw [e, ← s_mul_lt t0, div_mul_cancel₀ _ t0, mul_comm]; exact h1)
  rw [e, e', ← s_mul_lt t0, div_mul_cancel₀ _ t0, mul_comm (1 / Y.t x), mul_assoc, one_div_mul_cancel t0, mul_one] at this
  exact this

/-- **(F1)**: the value at the hub is not larger than the values at the member -/
lemma At.f1 (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → min (s (Y.eA v k l (Y.pA m))) (s (Y.t x * Y.eB v k l (Y.pB m))) ≤ s (Y.eX v k l x) := by
  refine h.by ?_
  by_contra h0
  obtain ⟨c, hc, q⟩ := quA hΛ hk hl x
  obtain ⟨d, hd, r⟩ := quB hΛ hk hl x
  obtain ⟨j, g1, m2, hm2, g2⟩ := r.lo h0
  obtain ⟨i, h1, m1, hm1, h2⟩ := q.lo g1
  obtain ⟨m, hm, h3⟩ := ex_of h1
  have hm22 := hm2.2; have hm12 := hm1.1.2
  rw [not_le, lt_min_iff] at hm22 hm12
  have h3 : |Y.eA v k l (Y.pA m)| ≤ c i := h3
  have g3 : |Y.eB v k l (Y.pB m)| ≤ d j := hm.2
  have c0 : 0 ≤ c i := (abs_nonneg _).trans h3
  have d0 : 0 ≤ d j := (abs_nonneg _).trans g3
  have x0 := ntop hm12.1
  obtain ⟨η, hη, η0, h6⟩ := hΛ.ti k hk l hl
  obtain ⟨p1, p2, p3, p4, p5⟩ := R.bd hm.1.1
  have two : (2 : K) ∈ Λ := by exact_mod_cast natCast_mem Λ 2
  have key := Shapes.Loeb.f1 p1 p2 p3 Y.τ0 Y.ε0 p4 p5 h3 g3 η0 fun ρ hρ => by
    have hρ' : ρ ∈ Λ := by rcases hρ with rfl | rfl; exacts [one_mem _, neg_mem (one_mem _)]
    exact hm.1.1.2.2 k hk l hl _ (mul_mem hρ' (add_mem (add_mem (mul_mem two (hd j)) (mul_mem two (mul_mem hΛ.ε (hc i)))) (mul_mem two (mul_mem hΛ.ε hη)))) _
      (mul_mem hρ' (add_mem (add_mem (mul_mem two (hc i)) (mul_mem two (mul_mem hΛ.τ (hd j)))) hη))
  have e1 := s_lt1 (hm12.1.trans_le (s_le_of_abs (x := c i) (by rw [abs_of_nonneg c0]; exact h2))) 12
  have e2 := s_lt1 (hm22.2.trans_le (s_le_of_abs (x := Y.t x * d j) (by rw [abs_mul, abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)))) 12
  have e3 := s_lt1 (h6 x x0) 12
  rw [abs_of_nonneg c0] at e1; rw [abs_of_nonneg (mul_nonneg p1.le d0)] at e2; rw [abs_of_pos η0] at e3; push_cast at e1 e2 e3
  have := abs_pos.mpr x0
  linarith [mul_comm (Y.t x) (d j)]
end Two
end Shapes.Loeb
