import Bend.Norm15
import Bend.Eleven
import Bend.Sep

/-!
# P1081, (Q2'): the line of positive mass, from Theorem 11 of P1065
-/
open Finset Filter Topology MeasureTheory
open scoped ENNReal
namespace Shapes.Bend

/-- the picture `(u, w, p, 0)` -/
noncomputable def picu (u w p : E4 →ₗ[ℝ] ℝ) : E4 →ₗ[ℝ] E4 where
  toFun x := !₂[u x, w x, p x, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- a normal vector of the plane with last coordinate `0` -/
lemma normal {V : Submodule ℝ E4} (hV : IsPlane0 V) : ∃ ν : E4, ‖ν‖ = 1 ∧ ν 3 = 0 ∧ ∀ v ∈ V, inner ℝ ν v = 0 := by
  have h1 : Module.finrank ℝ Vᗮ = 2 := by
    have := V.finrank_add_finrank_orthogonal
    rw [(hV : Module.finrank ℝ V = 2)] at this
    have e : Module.finrank ℝ E4 = 4 := by simp
    omega
  let f : Vᗮ →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap ∘ₗ Vᗮ.subtype
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have := f.finrank_range_add_finrank_ker
    have h3 : Module.finrank ℝ (LinearMap.range f) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    omega
  haveI := Module.finrank_pos_iff.mp h2
  obtain ⟨⟨⟨x, hx⟩, hf⟩, hne⟩ := exists_ne (0 : LinearMap.ker f)
  have x0 : x ≠ 0 := fun e => hne (by ext1; ext1; exact e)
  have x3 : x 3 = 0 := hf
  refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)], by simp [x3], fun v hv => ?_⟩
  rw [inner_smul_left, Submodule.inner_left_of_mem_orthogonal hv hx, mul_zero]

/-- **one shape**: a linear relation that nearly holds at many hubs -/
lemma line_n {A B X : Type} (S : Shape A B X) (u w p : E4 →ₗ[ℝ] ℝ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {q : ℝ} (F : Finset (A × B × X))
    (H : ∀ g : E4 ≃ₗ[ℝ] E4, ∃ V : Submodule ℝ E4, IsPlane0 V ∧ ∃ G ⊆ F, q ≤ #G ∧ ∀ m ∈ G, ang (g (S.xhat m.2.2)) V ≤ r) :
    ∃ α β γ : ℝ, α ^ 2 + β ^ 2 + γ ^ 2 = 1 ∧ ∃ G ⊆ F, q ≤ #G ∧ ∀ m ∈ G, u (S.xhat m.2.2) ≠ 0 →
      |α * u (S.xhat m.2.2) + β * w (S.xhat m.2.2) + γ * p (S.xhat m.2.2)| ≤ 2 * r * (|u (S.xhat m.2.2)| + |w (S.xhat m.2.2)| + |p (S.xhat m.2.2)|) := by
  classical
  -- how small `t` has to be
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ m ∈ F, u (S.xhat m.2.2) ≠ 0 → 2 * (ε * ‖S.xhat m.2.2‖) ≤ r * |u (S.xhat m.2.2)| := by
    let F' := F.filter fun m => u (S.xhat m.2.2) ≠ 0
    by_cases ne : F'.Nonempty
    · obtain ⟨m0, h1, h2⟩ := F'.exists_min_image (fun m => r * |u (S.xhat m.2.2)| / (2 * (‖S.xhat m.2.2‖ + 1))) ne
      have p0 := abs_pos.mpr (mem_filter.mp h1).2
      refine ⟨_, (by positivity : 0 < r * |u (S.xhat m0.2.2)| / (2 * (‖S.xhat m0.2.2‖ + 1))), fun m hm hu => ?_⟩
      have h3 := h2 m (mem_filter.mpr ⟨hm, hu⟩)
      have h4 : 0 ≤ ‖S.xhat m.2.2‖ := norm_nonneg _
      calc _ ≤ 2 * (r * |u (S.xhat m.2.2)| / (2 * (‖S.xhat m.2.2‖ + 1)) * (‖S.xhat m.2.2‖ + 1)) := by gcongr; linarith
        _ = _ := by field_simp
    · exact ⟨1, one_pos, fun m hm hu => absurd ⟨m, mem_filter.mpr ⟨hm, hu⟩⟩ ne⟩
  -- an invertible picture
  obtain ⟨t, ⟨t0, tε⟩, ht⟩ : ∃ t ∈ Set.Ioo 0 ε, ¬ Module.End.HasEigenvalue (picu u w p) (-t) := by
    have hf : (Neg.neg ⁻¹' {μ : ℝ | Module.End.HasEigenvalue (picu u w p) μ}).Finite := (Module.End.finite_hasEigenvalue (picu u w p)).preimage neg_injective.injOn
    obtain ⟨t, h1, h2⟩ := (Set.Ioo_infinite ε0).exists_notMem_finite hf
    exact ⟨t, h1, h2⟩
  let g0 : E4 →ₗ[ℝ] E4 := picu u w p + t • LinearMap.id
  have inj : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra x0
    refine ht (Module.End.hasEigenvalue_of_hasEigenvector (x := x) (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, x0⟩))
    have : picu u w p x + t • x = 0 := hx
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  obtain ⟨V, hV, G, GF, hG, hG2⟩ := H (LinearEquiv.ofInjectiveEndo g0 inj)
  obtain ⟨ν, n1, n3, hν⟩ := normal hV
  have nn : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ν
    rw [n1, Fin.sum_univ_four, n3] at this; simp only [Real.norm_eq_abs, sq_abs] at this; linarith
  refine ⟨ν 0, ν 1, ν 2, nn, G, GF, hG, fun m hm hu => ?_⟩
  set x := S.xhat m.2.2
  have hx : x ≠ 0 := fun e => hu (by rw [e, map_zero])
  have eg : LinearEquiv.ofInjectiveEndo g0 inj x = picu u w p x + t • x := rfl
  have ha := hG2 m hm
  rw [eg] at ha
  set y := picu u w p x + t • x with hy
  have y0 : 0 < ‖y‖ := norm_pos_iff.mpr fun e => hx (inj (by rw [map_zero]; exact e))
  have hd : Metric.infDist y (V : Set E4) ≤ r * ‖y‖ := by
    rw [← div_le_iff₀ y0]
    by_contra hc
    have hc := not_le.mp hc
    have h1 : Metric.infDist y (V : Set E4) / ‖y‖ ≤ 1 := by
      rw [div_le_one y0]
      have := Metric.infDist_le_dist_of_mem (x := y) (V.zero_mem : (0 : E4) ∈ (V : Set E4)); rwa [dist_zero_right] at this
    have h2 : Real.arcsin r < ang y V := Real.strictMonoOn_arcsin ⟨by linarith, r1.le⟩ ⟨by linarith, h1⟩ hc
    have h3 : r ≤ Real.arcsin r := by
      have := Real.sin_le (Real.arcsin_nonneg.mpr r0.le); rwa [Real.sin_arcsin (by linarith) r1.le] at this
    linarith
  have hi : |inner ℝ ν y| ≤ Metric.infDist y (V : Set E4) := by
    refine (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv => ?_
    have e : inner ℝ ν y = inner ℝ ν (y - v) := by rw [inner_sub_right, hν v hv, sub_zero]
    rw [e, dist_eq_norm]; exact (abs_real_inner_le_norm _ _).trans (by rw [n1, one_mul])
  have ei : inner ℝ ν y = (ν 0 * u x + ν 1 * w x + ν 2 * p x) + t * inner ℝ ν x := by
    rw [hy, inner_add_right, inner_smul_right]; congr 1
    simp [picu, PiLp.inner_apply, Fin.sum_univ_four, mul_comm]
  have ix : |t * inner ℝ ν x| ≤ t * ‖x‖ := by
    rw [abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (by rw [n1, one_mul])) t0.le
  have ny : ‖y‖ ≤ (|u x| + |w x| + |p x|) + t * ‖x‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos t0]))
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [picu, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have a := abs_nonneg (u x); have b := abs_nonneg (w x); have c := abs_nonneg (p x)
    rw [← sq_abs (u x), ← sq_abs (w x), ← sq_abs (p x)]
    nlinarith [mul_nonneg a b, mul_nonneg a c, mul_nonneg b c]
  have ht2 : 2 * (t * ‖x‖) ≤ r * |u x| := le_trans (by gcongr) (hε m (GF hm) hu)
  have h1 : |ν 0 * u x + ν 1 * w x + ν 2 * p x| ≤ r * ‖y‖ + t * ‖x‖ := by
    rw [show ν 0 * u x + ν 1 * w x + ν 2 * p x = inner ℝ ν y - t * inner ℝ ν x by rw [ei]; ring]
    exact (abs_sub _ _).trans (add_le_add (hi.trans hd) ix)
  have tx : 0 ≤ t * ‖x‖ := by positivity
  have h2 : r * ‖y‖ ≤ r * (|u x| + |w x| + |p x|) + t * ‖x‖ := by
    refine (mul_le_mul_of_nonneg_left ny r0.le).trans ?_
    rw [mul_add]; have := mul_le_mul_of_nonneg_right r1.le tx; linarith
  have h3 : r * |u x| ≤ r * (|u x| + |w x| + |p x|) := mul_le_mul_of_nonneg_left (by have := abs_nonneg (w x); have := abs_nonneg (p x); linarith) r0.le
  linarith
end Shapes.Bend

namespace Shapes.Loeb
open Shapes.Bend

open Classical in
lemma cnt_uniM {Y : Sys} (S : ∀ n, Finset (Y.M n)) (n : ℕ) : cnt (uniM Y.Z Y.cM) (fun n => (S n : Set (Y.M n))) n = (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) := by
  simp only [cnt, uniM, mem_coe]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_mem_eq_inter, univ_inter]

lemma sub_card {α : Type} {F : Finset α} (S : Finset {m // m ∈ F}) : (#S : ℝ) = #(S.map (Function.Embedding.subtype _)) := by rw [card_map]
open Classical in
lemma sub_filter {α : Type} {F : Finset α} (S : Finset {m // m ∈ F}) {G : Finset α} (h : G ⊆ S.map (Function.Embedding.subtype _)) : (#G : ℝ) = #(S.filter fun m => m.1 ∈ G) := by
  have e : (S.filter fun m => m.1 ∈ G).map (Function.Embedding.subtype _) = G := by
    ext m; simp only [Finset.mem_map, mem_filter]
    constructor
    · rintro ⟨m', ⟨-, h⟩, rfl⟩; exact h
    · intro h'; obtain ⟨m', h6, rfl⟩ := Finset.mem_map.mp (h h'); exact ⟨m', ⟨h6, h'⟩, rfl⟩
  rw [sub_card, e]

lemma sub_ex {α : Type} {F : Finset α} (S : Finset {m // m ∈ F}) {G : Finset α} (h : G ⊆ S.map (Function.Embedding.subtype _)) : ∃ G' ⊆ S, (#G : ℝ) = #G' ∧ ∀ m ∈ G', m.1 ∈ G := by
  classical
  exact ⟨S.filter fun m => m.1 ∈ G, filter_subset _ _, by rw [sub_filter S h], fun m hm => (mem_filter.mp hm).2⟩

lemma lt1 (k : ℕ) : 1 / ((k : ℝ) + 2) < 1 := by
  have : (0 : ℝ) ≤ k := by positivity
  rw [div_lt_one (by positivity)]; linarith

namespace Dat
variable (Q : Dat)

/-- **(Q2')** -/
theorem lp : Q.sys.LP := by
  classical
  intro u w p E mE E0 hE
  obtain ⟨u, rfl⟩ := co_surj u; obtain ⟨w, rfl⟩ := co_surj w; obtain ⟨p, rfl⟩ := co_surj p
  -- an internal set of members
  obtain ⟨S0, hS0⟩ := approx (uniM Q.sys.Z Q.sys.cM) mE
  let S : ∀ n, Finset (Q.sys.M n) := fun n => univ.filter fun m => m ∈ S0 n
  have eS : int (fun n => (S n : Set (Q.sys.M n))) = int S0 := by congr 1; funext n; ext m; simp [S]
  have hS : Q.sys.mM (symmDiff E (int fun n => (S n : Set (Q.sys.M n)))) = 0 := by rw [eS]; exact hS0
  have mass : Q.sys.mM (int fun n => (S n : Set (Q.sys.M n))) ≠ 0 := by rw [← measure_congr (measure_symmDiff_eq_zero_iff.mp hS)]; exact E0
  have pos : 0 < ulim (cnt (uniM Q.sys.Z Q.sys.cM) fun n => (S n : Set (Q.sys.M n))) := by
    have : Q.sys.mM (int fun n => (S n : Set (Q.sys.M n))) = ENNReal.ofReal (ulim (cnt (uniM Q.sys.Z Q.sys.cM) fun n => (S n : Set (Q.sys.M n)))) := loeb_int _ _
    rw [this] at mass; by_contra hc; exact mass (ENNReal.ofReal_eq_zero.mpr (not_lt.mp hc))
  set c2 := ulim (cnt (uniM Q.sys.Z Q.sys.cM) fun n => (S n : Set (Q.sys.M n)))
  set c1 := min (c2 / 2) (1 / 2)
  have c10 : 0 < c1 := lt_min (by linarith) (by norm_num)
  obtain ⟨δ, δ0, H⟩ := theorem11 c1 c10 ((min_le_right _ _).trans_lt (by norm_num))
  have big : ∀ᶠ n in (U : Filter ℕ), c1 * (Q.Z.N n : ℝ) ^ 2 ≤ #(S n) := by
    have := (cnt_tendsto (uniM Q.sys.Z Q.sys.cM) fun n => (S n : Set (Q.sys.M n))).eventually (lt_mem_nhds (show c1 < c2 from (min_le_left _ _).trans_lt (by linarith)))
    filter_upwards [this] with n hn
    rw [cnt_uniM] at hn
    have p : (0 : ℝ) < Q.Z.N n := by exact_mod_cast Q.Z.pos n
    have hn : c1 < (#(S n) : ℝ) / ((Q.Z.N n : ℝ) * Q.Z.N n) := hn
    rw [lt_div_iff₀ (by positivity)] at hn; rw [sq]; exact hn.le
  -- the relation, by saturation
  let P : ℕ → Type := fun n => (ℝ × ℝ × ℝ) × Finset (Q.sys.M n)
  let xh : ∀ n, Q.sys.M n → E4 := fun n m => (Q.S n).xhat m.1.2.2
  let C : ℕ → ∀ n, Set (P n) := fun k n => {a | a.1.1 ^ 2 + a.1.2.1 ^ 2 + a.1.2.2 ^ 2 = 1 ∧ a.2 ⊆ S n ∧ δ * (Q.Z.N n : ℝ) ^ 2 ≤ #a.2 ∧ ∀ m ∈ a.2, u n (xh n m) ≠ 0 →
    |a.1.1 * u n (xh n m) + a.1.2.1 * w n (xh n m) + a.1.2.2 * p n (xh n m)| ≤ 2 * (1 / ((k : ℝ) + 2)) * (|u n (xh n m)| + |w n (xh n m)| + |p n (xh n m)|)}
  obtain ⟨a, ha⟩ := sat (A := P) C fun k => by
    obtain ⟨n0, hn0⟩ := H (1 / ((k : ℝ) + 2)) (by positivity) (lt1 k)
    filter_upwards [big, U_le (Q.Z.lim.eventually_ge_atTop n0)] with n h1 h2
    obtain ⟨α, β, γ, h3, G, GF, h4, h5⟩ := line_n (Q.S n) (u n) (w n) (p n) (r := 1 / ((k : ℝ) + 2)) (by positivity) (lt1 k) (q := δ * (Q.Z.N n : ℝ) ^ 2)
      ((S n).map (Function.Embedding.subtype _)) fun g => by
        obtain ⟨V, hV, G, GF, h3, h4, -⟩ := hn0 (Q.Z.N n) h2 (Q.A n) (Q.B n) (Q.X n) (Q.S n) g ((S n).map (Function.Embedding.subtype _)) (Q.cA n) (Q.cB n) (Q.cX n)
          (fun m hm => by obtain ⟨m', _, rfl⟩ := Finset.mem_map.mp hm; exact Q.mem n _ m'.2)
          (fun m hm m' hm' ne => by obtain ⟨m1, _, rfl⟩ := Finset.mem_map.mp hm; obtain ⟨m2, _, rfl⟩ := Finset.mem_map.mp hm'; exact Q.fam n _ m1.2 _ m2.2 ne) (h1.trans_eq (sub_card _))
        exact ⟨V, hV, G, GF, h3, h4⟩
    obtain ⟨G', g1, g2, g3⟩ := sub_ex (S n) GF
    refine ⟨((α, β, γ), G'), fun j hj => ⟨h3, g1, ?_, fun m hm hu => ?_⟩⟩
    · exact h4.trans_eq g2
    · refine (h5 m.1 (g3 m hm) hu).trans ?_
      have : (j : ℝ) ≤ k := by exact_mod_cast hj
      gcongr
  let α : K := ((fun n => (a n).1.1 : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  let β : K := ((fun n => (a n).1.2.1 : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  let γ : K := ((fun n => (a n).1.2.2 : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  have a0 : ∀ᶠ n in (U : Filter ℕ), a n ∈ C 0 n := ha 0
  have one : α ^ 2 + β ^ 2 + γ ^ 2 = 1 := Germ.coe_eq.mpr (a0.mono fun n hn => hn.1)
  have fin : ∀ x : K, x ^ 2 ≤ 1 → s (1 : K) ≤ s x := fun x hx => Sys.fin_iff.mpr ⟨1, by rw [Nat.cast_one]; exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])⟩
  have fα := fin α (by nlinarith [sq_nonneg β, sq_nonneg γ])
  have fβ := fin β (by nlinarith [sq_nonneg α, sq_nonneg γ])
  have fγ := fin γ (by nlinarith [sq_nonneg β, sq_nonneg α])
  refine ⟨α, β, γ, fα, fβ, fγ, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have q : ∀ x : K, s (1 : K) ≤ s x → s x ≠ s (1 : K) → s (1 : K) < s (x ^ 2) := fun x h h' => by
      rw [sq]; exact (lt_of_le_of_ne h (Ne.symm h')).trans_le (s_mul_fin h)
    have := s_add' (s_add' (q α fα hc.1) (q β fβ hc.2.1)) (q γ fγ hc.2.2)
    rw [one] at this; exact lt_irrefl _ this
  · intro hz
    have h1 : Q.sys.mM (int fun n => ((a n).2 : Set (Q.sys.M n))) = 0 := by
      refine nulls (measure_union_null hz hS) fun m hm => ?_
      have hmS : m ∈ int fun n => (S n : Set (Q.sys.M n)) := by
        filter_upwards [hm, a0] with n h1 h2 using h2.2.1 h1
      by_cases hmE : m ∈ E
      swap
      · exact Or.inr (Or.inr ⟨hmS, hmE⟩)
      refine Or.inl ⟨hmE, ?_⟩
      obtain ⟨u0, fw, fp⟩ := hE m hmE
      have e1 : ∀ v : ℕ → E4 →ₗ[ℝ] ℝ, Q.sys.vX (co v) (Q.sys.pX m) = ((fun n => v n (xh n (m n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun v => Q.vX_co v _
      set U0 := Q.sys.vX (co u) (Q.sys.pX m) with hU0
      set W0 := Q.sys.vX (co w) (Q.sys.pX m) with hW0
      set P0 := Q.sys.vX (co p) (Q.sys.pX m) with hP0
      have nz : ∀ᶠ n in (U : Filter ℕ), u n (xh n (m n)) ≠ 0 := by
        rw [hU0, e1] at u0; exact Ultrafilter.eventually_not.mpr fun h => u0 (Germ.coe_eq.mpr h)
      have rel : ∀ k : ℕ, |α * U0 + β * W0 + γ * P0| ≤ 2 * (1 / ((k : K) + 2)) * (|U0| + |W0| + |P0|) := fun k => by
        rw [hU0, hW0, hP0, e1, e1, e1]
        refine Germ.coe_le.mpr ?_
        have hk : ∀ᶠ n in (U : Filter ℕ), a n ∈ C k n := ha k
        filter_upwards [hk, nz, hm] with n h1 h2 h3 using h1.2.2.2 (m n) h3 h2
      obtain ⟨c1, hc1⟩ := Sys.fin_iff.mp fw; obtain ⟨c2, hc2⟩ := Sys.fin_iff.mp fp
      set y := Q.sys.rt (co w) (co u) (Q.sys.pX m) with hy
      set z := Q.sys.rt (co p) (co u) (Q.sys.pX m) with hz'
      have eW : W0 = y * U0 := by rw [hy]; unfold Sys.rt; rw [div_mul_cancel₀ _ u0]
      have eP : P0 = z * U0 := by rw [hz']; unfold Sys.rt; rw [div_mul_cancel₀ _ u0]
      have U1 : 0 < |U0| := abs_pos.mpr u0
      have rel2 : ∀ k : ℕ, |α + β * y + γ * z| ≤ 2 * (1 / ((k : K) + 2)) * (1 + c1 + c2) := fun k => by
        have h := rel k
        rw [eW, eP, show α * U0 + β * (y * U0) + γ * (z * U0) = (α + β * y + γ * z) * U0 by ring, abs_mul, abs_mul, abs_mul,
          show 2 * (1 / ((k : K) + 2)) * (|U0| + |y| * |U0| + |z| * |U0|) = 2 * (1 / ((k : K) + 2)) * (1 + |y| + |z|) * |U0| by ring] at h
        refine (le_of_mul_le_mul_right h U1).trans ?_
        gcongr
      show s (1 : K) < s (α + β * y + γ * z)
      rw [s_lt]
      intro k
      rw [abs_one]
      have h := rel2 (2 * k * (1 + c1 + c2))
      push_cast at h
      have k0 : (0 : K) ≤ k := by positivity
      have c0 : (0 : K) < 1 + c1 + c2 := by positivity
      calc (k : K) * |α + β * y + γ * z| ≤ k * (2 * (1 / (2 * (k : K) * (1 + c1 + c2) + 2)) * (1 + c1 + c2)) := mul_le_mul_of_nonneg_left h k0
        _ = (2 * k * (1 + c1 + c2)) / (2 * (k : K) * (1 + c1 + c2) + 2) := by ring
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 : Q.sys.mM (int fun n => ((a n).2 : Set (Q.sys.M n))) = ENNReal.ofReal (ulim (cnt (uniM Q.sys.Z Q.sys.cM) fun n => ((a n).2 : Set (Q.sys.M n)))) := loeb_int _ _
    rw [h2, ENNReal.ofReal_eq_zero] at h1
    have h3 : δ ≤ ulim (cnt (uniM Q.sys.Z Q.sys.cM) fun n => ((a n).2 : Set (Q.sys.M n))) := by
      refine ge_of_tendsto (cnt_tendsto _ _) (a0.mono fun n hn => ?_)
      rw [cnt_uniM]
      have p : (0 : ℝ) < Q.Z.N n := by exact_mod_cast Q.Z.pos n
      have hq := hn.2.2.1
      show δ ≤ _ / ((Q.Z.N n : ℝ) * Q.Z.N n)
      rw [le_div_iff₀ (by positivity), ← sq]; exact hq
    linarith
end Dat
end Shapes.Loeb
#print axioms Shapes.Loeb.Dat.lp
