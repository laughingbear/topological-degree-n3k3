import Bend.Cls2
import Bend.Ten

/-!
# P1099, section 7: from members to pairs of corners; triangles; one constant ratio seen from a triangle (Lemma 8)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

lemma small_null {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : Set α} (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → μ T ≤ δ) : μ T = 0 := by
  by_contra h0
  have h1 : μ T / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨h0, by simp⟩
  exact absurd (h _ h1) (not_le.mpr (ENNReal.half_lt_self h0 (measure_ne_top _ _)))

open Classical in
/-- a partial map that does not collect weight carries null sets back -/
lemma lift {C M : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] (w : Wt C) (E : ∀ n, Set (C n)) (σ : ∀ n, C n → M n) (w' : Wt M)
    (h : ∀ n m, (∑ c, if c ∈ E n ∧ σ n c = m then w.v n c else 0) ≤ w'.v n m) (N : Set (Pt M)) : loeb w (int E ∩ mp σ ⁻¹' N) ≤ loeb w' N := by
  let w1 : Wt C := ⟨fun n c => if c ∈ E n then w.v n c else 0, fun n c => by split_ifs; exacts [w.nn n c, le_rfl], fun n => (sum_le_sum fun c _ => by split_ifs; exacts [le_rfl, w.nn n c]).trans (w.le n)⟩
  let w2 : Wt C := ⟨fun n c => if c ∈ E n then 0 else w.v n c, fun n c => by split_ifs; exacts [le_rfl, w.nn n c], fun n => (sum_le_sum fun c _ => by split_ifs; exacts [w.nn n c, le_rfl]).trans (w.le n)⟩
  rw [loeb_ext (w := w) (w1 := w1) (w2 := w2) fun n c => by simp only [w1, w2]; split_ifs <;> simp, Measure.add_apply]
  have z : loeb w2 (int E) = 0 := by
    rw [loeb_int, ENNReal.ofReal_eq_zero]
    refine (ulim_eq (x := 0) (tendsto_const_nhds.congr fun n => ?_)).le
    refine (sum_eq_zero fun c _ => ?_).symm
    by_cases hc : c ∈ E n
    · rw [if_pos hc]; simp only [w2, if_pos hc]
    · rw [if_neg hc]
  rw [measure_mono_null Set.inter_subset_left z, add_zero]
  refine (measure_mono Set.inter_subset_right).trans (loeb_push_le σ (fun n m => ?_) N)
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (h n m)
  simp only [w1]; by_cases h1 : c ∈ E n <;> by_cases h2 : σ n c = m <;> simp [h1, h2]

namespace Two
variable (Y : Two)

/-- the pairs of corners of the members in `S` -/
def Exa (S : ∀ n, Set (Y.M n)) (n : ℕ) : Set (Y.X n × Y.A n) := {q | ∃ m ∈ S n, Y.x n m = q.1 ∧ Y.a n m = q.2}
def Exb (S : ∀ n, Set (Y.M n)) (n : ℕ) : Set (Y.X n × Y.B n) := {q | ∃ m ∈ S n, Y.x n m = q.1 ∧ Y.b n m = q.2}
def Eab (S : ∀ n, Set (Y.M n)) (n : ℕ) : Set (Y.A n × Y.B n) := {q | ∃ m ∈ S n, Y.a n m = q.1 ∧ Y.b n m = q.2}
variable {Y} {S : ∀ n, Set (Y.M n)}

/-- the `a` at a hub, counted by members -/
lemma xa_le (x : Pt Y.X) {T : Set (Pt Y.A)} (mT : MeasurableSet T) : Y.mA ({y | pr x y ∈ int (Y.Exa S)} ∩ T) ≤ Y.kx x (int S ∩ Y.pA ⁻¹' T) := by
  classical
  let σ : ∀ n, Y.A n → Y.M n := fun n y => if h : ∃ m ∈ S n, Y.x n m = x n ∧ Y.a n m = y then h.choose else Classical.arbitrary _
  have hσ : ∀ n y, (x n, y) ∈ Y.Exa S n → σ n y ∈ S n ∧ Y.x n (σ n y) = x n ∧ Y.a n (σ n y) = y := fun n y h => by
    simp only [σ]; rw [dif_pos (show ∃ m ∈ S n, Y.x n m = x n ∧ Y.a n m = y from h)]; exact h.choose_spec
  have key := lift (uni Y.Z Y.cA) (fun n => {y | (x n, y) ∈ Y.Exa S n}) σ (Y.H.at x) (fun n m => by
    by_cases h : ∃ y, (x n, y) ∈ Y.Exa S n ∧ σ n y = m
    · obtain ⟨y0, h1, h2⟩ := h
      rw [sum_eq_single_of_mem y0 (mem_univ _) fun y _ hy => if_neg fun h3 => hy (by rw [← (hσ n y h3.1).2.2, ← (hσ n y0 h1).2.2, h3.2, h2]), if_pos ⟨h1, h2⟩]
      have : Y.x n m = x n := by rw [← h2]; exact (hσ n y0 h1).2.1
      show (1 : ℝ) / Y.Z.N n ≤ (if Y.x n m = x n then 1 / (Y.Z.N n : ℝ) else 0)
      rw [if_pos this]
    · exact le_of_eq_of_le (sum_eq_zero fun y _ => if_neg fun h3 => h ⟨y, h3⟩) ((Y.H.at x).nn n m)) (int S ∩ Y.pA ⁻¹' T)
  refine le_trans (measure_mono fun y hy => ?_) key
  have h1 : ∀ᶠ n in (U : Filter ℕ), (x n, y n) ∈ Y.Exa S n := hy.1
  refine ⟨h1, h1.mono fun n hn => (hσ n (y n) hn).1, ?_⟩
  exact (meas_inv mT (a := Y.pA (mp σ y)) (a' := y) (h1.mono fun n hn => (hσ n (y n) hn).2.2)).mpr hy.2

lemma xb_le (x : Pt Y.X) {T : Set (Pt Y.B)} (mT : MeasurableSet T) : Y.mB ({y | pr x y ∈ int (Y.Exb S)} ∩ T) ≤ Y.kx x (int S ∩ Y.pB ⁻¹' T) := xa_le (Y := Y.swap) x mT

/-- almost all members: almost all pairs `(a, b)` of members -/
lemma ab_ae {Q : Pt Y.M → Prop} (h : ∀ᵐ m ∂Y.mM, Q m) : ∃ N : Set (Pt fun n => Y.A n × Y.B n), MeasurableSet N ∧ loeb (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB)) N = 0 ∧
    ∀ y z, pr y z ∈ int (Y.Eab S) → pr y z ∉ N → ∃ m ∈ int S, eqv (Y.pA m) y ∧ eqv (Y.pB m) z ∧ Q m := by
  classical
  let σ : ∀ n, Y.A n × Y.B n → Y.M n := fun n q => if h : ∃ m ∈ S n, Y.a n m = q.1 ∧ Y.b n m = q.2 then h.choose else Classical.arbitrary _
  have hσ : ∀ n q, q ∈ Y.Eab S n → σ n q ∈ S n ∧ Y.a n (σ n q) = q.1 ∧ Y.b n (σ n q) = q.2 := fun n q h => by
    simp only [σ]; rw [dif_pos (show ∃ m ∈ S n, Y.a n m = q.1 ∧ Y.b n m = q.2 from h)]; exact h.choose_spec
  have key := lift (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB)) (Y.Eab S) σ (uniM Y.Z Y.cM) (fun n m => by
    by_cases h : ∃ q, q ∈ Y.Eab S n ∧ σ n q = m
    · obtain ⟨q0, h1, h2⟩ := h
      rw [sum_eq_single_of_mem q0 (mem_univ _) fun q _ hq => if_neg fun h3 => hq (Prod.ext (by rw [← (hσ n q h3.1).2.1, ← (hσ n q0 h1).2.1, h3.2, h2]) (by rw [← (hσ n q h3.1).2.2, ← (hσ n q0 h1).2.2, h3.2, h2])), if_pos ⟨h1, h2⟩]
      show (1 : ℝ) / Y.Z.N n * (1 / Y.Z.N n) ≤ 1 / (Y.Z.N n * Y.Z.N n)
      rw [div_mul_div_comm, one_mul]
    · exact le_of_eq_of_le (sum_eq_zero fun y _ => if_neg fun h3 => h ⟨y, h3⟩) ((uniM Y.Z Y.cM).nn n m)) {m | ¬ Q m}
  have key := nonpos_iff_eq_zero.mp (key.trans (le_of_eq h))
  refine ⟨toMeasurable _ (int (Y.Eab S) ∩ mp σ ⁻¹' {m | ¬ Q m}), measurableSet_toMeasurable _ _, by rw [measure_toMeasurable]; exact key, fun y z h1 h2 => ⟨mp σ (pr y z), ?_, ?_, ?_, ?_⟩⟩
  · exact (h1 : ∀ᶠ n in (U : Filter ℕ), (y n, z n) ∈ Y.Eab S n).mono fun n hn => (hσ n _ hn).1
  · exact (h1 : ∀ᶠ n in (U : Filter ℕ), (y n, z n) ∈ Y.Eab S n).mono fun n hn => (hσ n _ hn).2.1
  · exact (h1 : ∀ᶠ n in (U : Filter ℕ), (y n, z n) ∈ Y.Eab S n).mono fun n hn => (hσ n _ hn).2.2
  · by_contra hc; exact h2 (subset_toMeasurable _ _ ⟨h1, hc⟩)

/-- **triangles** whose three pairs belong to members -/
def Tr (S : ∀ n, Set (Y.M n)) (n : ℕ) : Set (Y.X n × (Y.A n × Y.B n)) := {q | (q.1, q.2.1) ∈ Y.Exa S n ∧ (q.1, q.2.2) ∈ Y.Exb S n ∧ (q.2.1, q.2.2) ∈ Y.Eab S n}

/-- **the triangle removal lemma in the limit** -/
theorem tri (h0 : Y.mM (int S) ≠ 0) : loeb (prW (uni Y.Z Y.cX) (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) (int (Y.Tr S)) ≠ 0 := by
  classical
  have h1 : Y.mM (int S) = ENNReal.ofReal (ulim (cnt (uniM Y.Z Y.cM) S)) := loeb_int _ _
  obtain ⟨c, hc⟩ : ∃ c, c = ulim (cnt (uniM Y.Z Y.cM) S) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    by_contra h2; rw [h1, ← hc, ENNReal.ofReal_eq_zero.mpr (not_lt.mp h2)] at h0; exact h0 rfl
  have h2 : ∀ᶠ n in (U : Filter ℕ), c / 2 ≤ cnt (uniM Y.Z Y.cM) S n := ((cnt_tendsto (uniM Y.Z Y.cM) S).eventually (lt_mem_nhds (show c / 2 < _ by rw [← hc]; linarith))).mono fun n hn => hn.le
  have d0 : 0 < SimpleGraph.triangleRemovalBound (c / 2 / 9) * (c / 2) ^ 3 := mul_pos (SimpleGraph.triangleRemovalBound_pos (by positivity)) (by positivity)
  set δ := SimpleGraph.triangleRemovalBound (c / 2 / 9) * (c / 2) ^ 3 with hδ
  rw [loeb_int]
  have key : ∀ᶠ n in (U : Filter ℕ), δ ≤ cnt (prW (uni Y.Z Y.cX) (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) (Y.Tr S) n := h2.mono fun n hn => by
    have Np : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
    let F : Finset (Y.A n × Y.B n × Y.X n) := (univ.filter fun m => m ∈ S n).image fun m => (Y.a n m, Y.b n m, Y.x n m)
    have inj : Function.Injective fun m : Y.M n => (Y.a n m, Y.b n m, Y.x n m) := fun m m' h => Y.ab n m m' (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    have fam : Shapes.Bend.NoShare F := by
      intro m hm m' hm' ne
      obtain ⟨p, -, rfl⟩ := mem_image.mp hm
      obtain ⟨p', -, rfl⟩ := mem_image.mp hm'
      have ne' : p ≠ p' := fun e => ne (by rw [e])
      exact ⟨fun h => ne' (Y.ab n _ _ h.1 h.2), fun h => ne' (Y.xa n _ _ h.2 h.1), fun h => ne' (Y.xb n _ _ h.2 h.1)⟩
    have cF : c / 2 * (Y.Z.N n : ℝ) ^ 2 ≤ F.card := by
      rw [card_image_of_injective _ inj]
      have : cnt (uniM Y.Z Y.cM) S n = (#(univ.filter fun m => m ∈ S n) : ℝ) / (Y.Z.N n * Y.Z.N n) := by
        simp only [cnt, uniM]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      rw [this, le_div_iff₀ (by positivity)] at hn
      rw [sq]; exact hn
    have big := Shapes.Bend.removal fam (Y.cA n) (Y.cB n) (Y.cX n) (half_pos c0) cF
    rw [← hδ] at big
    have e : cnt (prW (uni Y.Z Y.cX) (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) (Y.Tr S) n = (#(univ.filter fun q => q ∈ Y.Tr S n) : ℝ) / (Y.Z.N n : ℝ) ^ 3 := by
      simp only [cnt, prW, uni]; rw [← sum_filter, sum_const, nsmul_eq_mul]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    refine big.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun w => (w.2.2, w.1, w.2.1)) (fun w hw => ?_) fun w _ w' _ h => ?_))
    · obtain ⟨-, ⟨k, h3⟩, ⟨j, h4⟩, ⟨i, h5⟩⟩ := mem_filter.mp (mem_coe.mp hw)
      obtain ⟨m3, h3, e3⟩ := mem_image.mp h3; obtain ⟨m4, h4, e4⟩ := mem_image.mp h4; obtain ⟨m5, h5, e5⟩ := mem_image.mp h5
      simp only [Prod.mk.injEq] at e3 e4 e5
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨m4, (mem_filter.mp h4).2, e4.2.2, e4.1⟩, ⟨m5, (mem_filter.mp h5).2, e5.2.2, e5.2.1⟩, ⟨m3, (mem_filter.mp h3).2, e3.1, e3.2.1⟩⟩)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
  have h3 : δ ≤ ulim (cnt (prW (uni Y.Z Y.cX) (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) (Y.Tr S)) := ge_of_tendsto (cnt_tendsto _ _) key
  exact (ENNReal.ofReal_pos.mpr (d0.trans_le h3)).ne'

/-- far members lie in null classes, for `a` and `b` -/
lemma At.out_N {v : Fin 5 → K} {Λ : Subfield K} {x : Pt Y.X} {k l : K} (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → m ∉ Y.In v x k l → Y.pA m ∈ Y.NA (Y.sh v k l) ∧ Y.pB m ∈ Y.NB (Y.sh v k l) := by
  have half : ∀ {Y : Two} {x : Pt Y.X} {k l : K}, Y.Nums v Λ → k ∈ Λ → l ∈ Λ → ∀ y : Pt Y.A, Y.eA v k l y ≠ 0 → (∀ c ∈ Λ, s (Y.eA v k l y) ≠ s c) → Y.mA {y' | s (Y.eA v k l y') = s (Y.eA v k l y)} = 0 := fun {Y x k l} hΛ hk hl y h0 h1 => by
    by_contra h2
    obtain ⟨c, hc, q⟩ := hΛ.qA k hk l hl
    obtain ⟨i, hi⟩ := q.cl (fun e => h0 (s_top.mp e)) h2
    exact h1 _ (hc i) hi.symm
  have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
  filter_upwards [h.cls hΛ hk hl, h.swap.cls hΛ.swap hl hk, h.out_b hΛ hk hl] with m h1 h2 h3 hG hI
  have o : s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) := lt_of_not_ge fun h4 => hI ⟨hG, h4⟩
  have o' := h3 hG o
  constructor
  · show Y.mA {y' | s (Y.fa (Y.sh v k l) y') = s (Y.fa (Y.sh v k l) (Y.pA m))} = 0
    simp only [Y.fa_sh]; exact half (x := x) hΛ hk hl _ (ntop o) (h1 hG o)
  · show Y.mB {y' | s (Y.fb (Y.sh v k l) y') = s (Y.fb (Y.sh v k l) (Y.pB m))} = 0
    simp only [Y.fb_sh]
    refine half (Y := Y.swap) (x := x) hΛ.swap hl hk _ (fun e => ntop o' (by rw [show Y.eB v k l (Y.pB m) = 0 from e, mul_zero])) (h2 hG ?_)
    have e : Y.swap.eX v l k x = Y.eX v k l x / Y.t x := Y.swX v k l x
    show s (Y.eB v k l (Y.pB m)) < s (Y.swap.eX v l k x)
    rw [e, ← s_mul_lt t0, div_mul_cancel₀ _ t0, mul_comm]; exact o'

/-- everything about one form: the numbers, generic hubs, one centre -/
theorem centres {v : Fin 5 → K} (nd : Y.ND v) : ∃ Λ : Subfield K, (Λ : Set K).Countable ∧ ∀ᵐ x ∂Y.mX, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ k ∈ Λ, ∃ l ∈ Λ,
    Y.kx x (Y.G ∩ {m | ¬ (Y.pA m ∈ Y.NA (Y.sh v k l) ∧ Y.pB m ∈ Y.NB (Y.sh v k l))}) ≤ δ := by
  obtain ⟨C, cC, hC⟩ := Y.near_pts v
  obtain ⟨Λ, hΛ, sub⟩ := Y.nums v C cC
  refine ⟨Λ, hΛ.ct, ?_⟩
  filter_upwards [at_ae hΛ, hC] with x h hN δ δ0
  obtain ⟨k, hk, l, hl, h1⟩ := h.centre hΛ nd (by
    filter_upwards [hN] with m h2; filter_upwards [h2] with m' h3 g g'
    obtain ⟨k, hk, l, hl, h4⟩ := h3 g g'; exact ⟨k, sub hk, l, sub hl, h4⟩) δ0
  refine ⟨k, hk, l, hl, le_trans (measure_mono_ae ?_) h1⟩
  filter_upwards [h.out_N hΛ hk hl] with m h2 h3
  by_contra h4; exact h3.2 (h2 h3.1 h4)

/-- **(5) of P1099**, for a fixed form and almost every triangle: `y` = the comparison form -/
theorem five {v y : Fin 5 → K} (nd : Y.ND v) (hS : ∀ᵐ m ∂Y.mM, m ∈ int S → m ∈ Y.G ∧ Y.pA m ∈ Y.NA y ∧ Y.pB m ∈ Y.NB y) :
    ∀ᵐ x ∂Y.mX, ∀ᵐ a ∂Y.mA, ∀ᵐ b ∂Y.mB, pr x a ∈ int (Y.Exa S) → pr x b ∈ int (Y.Exb S) → pr a b ∈ int (Y.Eab S) → ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ k l c : K, c ≠ 0 ∧
      Y.mB ({b' | pr x b' ∈ int (Y.Exb S) ∧ pr a b' ∈ int (Y.Eab S)} ∩ {b' | ¬ ap (Y.eB v k l b') (c * Y.fb y b')}) ≤ δ ∧
      Y.mA ({a' | pr x a' ∈ int (Y.Exa S) ∧ pr a' b ∈ int (Y.Eab S)} ∩ {a' | ¬ ap (Y.eA v k l a') (c * Y.fa y a')}) ≤ δ := by
  classical
  obtain ⟨Λ, ct, hx⟩ := centres nd
  haveI := ct.to_subtype
  have ed := ae_all_iff.mpr fun k : Λ => ae_all_iff.mpr fun l : Λ => edge (Y := Y) (Y.sh v k l) y
  obtain ⟨N, mN, N0, hN⟩ := ab_ae (S := S) (hS.and ed)
  -- an edge between points of null classes
  have E : ∀ a b, pr a b ∈ int (Y.Eab S) → pr a b ∉ N → ∀ k l : Λ, a ∈ Y.NA (Y.sh v k l) → b ∈ Y.NB (Y.sh v k l) →
      Y.eA v k l a ≠ 0 ∧ Y.fa y a ≠ 0 ∧ Y.eB v k l b ≠ 0 ∧ Y.fb y b ≠ 0 ∧ ap (Y.eA v k l a / Y.fa y a) (Y.eB v k l b / Y.fb y b) := fun a b h1 h2 k l h3 h4 => by
    obtain ⟨m, hm, ea, eb, h5, h6⟩ := hN a b h1 h2
    obtain ⟨g, g1, g2⟩ := h5 hm
    have := h6 k l g ⟨(meas_inv (mNA _) ea).mpr h3, g1⟩ ⟨(meas_inv (mNB _) eb).mpr h4, g2⟩
    rw [ea.ev (Y.ia _), ea.ev (Y.ia y), eb.ev (Y.ib _), eb.ev (Y.ib y), Y.fa_sh, Y.fb_sh] at this; exact this
  have N1 : ∀ᵐ a ∂Y.mA, ∀ᵐ b ∂Y.mB, pr a b ∉ N := (((sl1 _ _).null mN).mp N0).mono fun a h => by rw [sl1_at _ _ a mN] at h; exact measure_eq_zero_iff_ae_notMem.mp h
  have N2 : ∀ᵐ b ∂Y.mB, ∀ᵐ a ∂Y.mA, pr a b ∉ N := (((sl2 _ _).null mN).mp N0).mono fun b h => by rw [sl2_at _ _ b mN] at h; exact measure_eq_zero_iff_ae_notMem.mp h
  filter_upwards [hx, Y.ae_kx hS] with x hx hG
  -- the exceptional share
  let bad : Λ × Λ → ℝ≥0∞ := fun p => Y.kx x (Y.G ∩ {m | ¬ (Y.pA m ∈ Y.NA (Y.sh v p.1 p.2) ∧ Y.pB m ∈ Y.NB (Y.sh v p.1 p.2))})
  have bA : ∀ p, Y.mA ({a | pr x a ∈ int (Y.Exa S)} ∩ (Y.NA (Y.sh v p.1 p.2))ᶜ) ≤ bad p := fun p => (xa_le x (mNA _).compl).trans (measure_mono_ae (by
    filter_upwards [hG] with m h1 h2 using ⟨(h1 h2.1).1, fun h3 => h2.2 h3.1⟩))
  have bB : ∀ p, Y.mB ({a | pr x a ∈ int (Y.Exb S)} ∩ (Y.NB (Y.sh v p.1 p.2))ᶜ) ≤ bad p := fun p => (xb_le x (mNB _).compl).trans (measure_mono_ae (by
    filter_upwards [hG] with m h1 h2 using ⟨(h1 h2.1).1, fun h3 => h2.2 h3.2⟩))
  have rat : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun n => ENNReal.inv_ne_zero.mpr (by finiteness)
  have small : ∀ {δ : ℝ≥0∞}, δ ≠ 0 → ∃ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≤ δ := fun {δ} h => by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    exact ⟨n, (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le⟩
  have A1 : ∀ᵐ a ∂Y.mA, pr x a ∈ int (Y.Exa S) → ∀ n : ℕ, ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2) := by
    have : ∀ n : ℕ, ∀ᵐ a ∂Y.mA, pr x a ∈ int (Y.Exa S) → ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2) := fun n => by
      have z : Y.mA {a | pr x a ∈ int (Y.Exa S) ∧ ¬ ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2)} = 0 := small_null fun δ δ0 => by
        obtain ⟨k, hk, l, hl, h1⟩ := hx (min δ ((n : ℝ≥0∞) + 1)⁻¹) (lt_min (pos_iff_ne_zero.mpr δ0) (pos_iff_ne_zero.mpr (rat n))).ne'
        refine le_trans (measure_mono fun a ha => ?_) ((bA (⟨k, hk⟩, ⟨l, hl⟩)).trans (h1.trans (min_le_left _ _)))
        exact ⟨ha.1, fun h2 => ha.2 ⟨(⟨k, hk⟩, ⟨l, hl⟩), h1.trans (min_le_right _ _), h2⟩⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with a h1 h2
      by_contra h3; exact h1 ⟨h2, h3⟩
    filter_upwards [ae_all_iff.mpr this] with a h1 h2 n using h1 n h2
  filter_upwards [A1, N1] with a A1 Na
  have B1 : pr x a ∈ int (Y.Exa S) → ∀ᵐ b ∂Y.mB, pr x b ∈ int (Y.Exb S) → ∀ n : ℕ, ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2) ∧ b ∈ Y.NB (Y.sh v p.1 p.2) := fun ha => by
    have : ∀ n : ℕ, ∀ᵐ b ∂Y.mB, pr x b ∈ int (Y.Exb S) → ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2) ∧ b ∈ Y.NB (Y.sh v p.1 p.2) := fun n => by
      have z : Y.mB {b | pr x b ∈ int (Y.Exb S) ∧ ¬ ∃ p, bad p ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ a ∈ Y.NA (Y.sh v p.1 p.2) ∧ b ∈ Y.NB (Y.sh v p.1 p.2)} = 0 := small_null fun δ δ0 => by
        obtain ⟨n', hn'⟩ := small δ0
        obtain ⟨p, h1, h2⟩ := A1 ha (max n n')
        have mo : ∀ {i j : ℕ}, i ≤ j → ((j : ℝ≥0∞) + 1)⁻¹ ≤ ((i : ℝ≥0∞) + 1)⁻¹ := fun h => ENNReal.inv_le_inv.mpr (by gcongr)
        refine le_trans (measure_mono fun b hb => ?_) ((bB p).trans (h1.trans ((mo (le_max_right _ _)).trans hn')))
        exact ⟨hb.1, fun h3 => hb.2 ⟨p, h1.trans (mo (le_max_left _ _)), h2, h3⟩⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with a h1 h2
      by_contra h3; exact h1 ⟨h2, h3⟩
    filter_upwards [ae_all_iff.mpr this] with a h1 h2 n using h1 n h2
  by_cases ha : pr x a ∈ int (Y.Exa S)
  swap
  · exact ae_of_all _ fun b h => absurd h ha
  filter_upwards [B1 ha, N2, Na] with b B1 Nb Nab _ hb hab δ δ0
  obtain ⟨n, hn⟩ := small δ0
  obtain ⟨p, h1, h2, h3⟩ := B1 hb n
  obtain ⟨u1, u2, u3, u4, u5⟩ := E a b hab Nab p.1 p.2 h2 h3
  refine ⟨p.1, p.2, Y.eA v p.1 p.2 a / Y.fa y a, div_ne_zero u1 u2, ?_, ?_⟩
  · refine le_trans (measure_mono_ae ?_) ((bB p).trans (h1.trans hn))
    filter_upwards [Na] with b' h4 h5
    refine ⟨h5.1.1, fun h6 => h5.2 ?_⟩
    obtain ⟨w1, w2, w3, w4, w5⟩ := E a b' h5.1.2 h4 p.1 p.2 h2 h6
    have := w5.symm.mulr w4; rwa [div_mul_cancel₀ _ w4] at this
  · refine le_trans (measure_mono_ae ?_) ((bA p).trans (h1.trans hn))
    filter_upwards [Nb] with a' h4 h5
    refine ⟨h5.1.1, fun h6 => h5.2 ?_⟩
    obtain ⟨w1, w2, w3, w4, w5⟩ := E a' b h5.1.2 h4 p.1 p.2 h6 h3
    have := (w5.trans u5.symm).mulr w2; rwa [div_mul_cancel₀ _ w2] at this
end Two
end Shapes.Loeb
