import Bend.Thm21
import Bend.Line15

/-!
# P1082: Theorem 21 and its corollaries, last part
-/
open Filter Topology MeasureTheory Finset
namespace Shapes.Bend
open Shapes.Loeb

namespace Cex
variable {f : ℕ → ℝ} {c s0 : ℝ}

lemma unit_mat (e : Cex f c s0) (c0 : 0 < c) (T : E5 →ₗ[ℝ] E5) (i y) : unit (T (e.vec0 i y)) = unit (T (e.vec i y)) := by
  rw [vec_unit]; unfold unit; rw [map_smul]
  exact (unit_smul (inv_pos.mpr (norm_pos_iff.mpr (e.nz0 c0 i y))) _).symm

set_option maxHeartbeats 1000000 in
/-- **the limit configuration** -/
noncomputable def ctx (E : ℕ → Cex f c s0) (hk : ∀ k, k ≤ (E k).n) (c0 : 0 < c) (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) : Ctx where
  Z := ⟨fun k => (E k).n, fun k => (E k).npos c0, tendsto_atTop_mono hk tendsto_id⟩
  P := fun i k => (E k).P i
  M := fun k => (E k).M
  fP := fun i k => inferInstance
  fM := fun k => inferInstance
  nM := fun k => (E k).Mne c0
  nP := fun i k => ((E k).Mne c0).map ((E k).φ i)
  cP := fun i k => match i with | 0 => (E k).hn.1 | 1 => (E k).hn.2.1 | 2 => (E k).hn.2.2
  φ := fun i k => (E k).φ i
  inj := fun i j hij k m m' h h' => (E k).inj i j hij m m' h h'
  pt := fun i k y => (E k).vec i y
  bd := fun i k y l => (PiLp.norm_apply_le ((E k).vec i y) l).trans ((E k).norm1 c0 i y).le
  cut := fun v S hS => by
    classical
    have le : ∀ k, (#(S k) : ℝ) ≤ f (E k).n := fun k => by
      refine le_trans ?_ (one_cut (E k).cl (E k).up (E k).hQ (E k).hn (E k).hF (frm (v k) ∘ₗ (E k).g.toLinearMap))
      refine (le_of_eq (sub_card (F := (E k).F) (S k))).trans (Nat.cast_le.mpr (card_le_card fun m hm => ?_))
      obtain ⟨m', h1, rfl⟩ := mem_map.mp hm
      obtain ⟨h2, h3, h4⟩ := hS k m' h1
      exact mem_filter.mpr ⟨m'.2, (unit_pos (E := frm (v k))).1 h2, (unit_pos (E := frm (v k))).1 h3, (unit_pos (E := frm (v k))).2 h4⟩
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n0, h0⟩ := hf (ε / 2) (half_pos hε)
    filter_upwards [U_le (eventually_ge_atTop n0)] with k hk'
    have np : (0 : ℝ) < (E k).n := by exact_mod_cast (E k).npos c0
    have h1 := (le k).trans (h0 _ (hk'.trans (hk k)))
    have h2 : (#(S k) : ℝ) / ((E k).n * (E k).n) ≤ ε / 2 := by rw [div_le_iff₀ (by positivity), ← sq]; exact h1
    have h3 : (0 : ℝ) ≤ (#(S k) : ℝ) / ((E k).n * (E k).n) := by positivity
    show dist ((#(S k) : ℝ) / ((E k).n * (E k).n)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]; linarith
  qq := fun c' hc' => ⟨dl c', dl_pos hc', fun s r0 hs hr0 => by
    classical
    obtain ⟨t, t0, t1, ht⟩ := gram_apart hs
    obtain ⟨n0, h0⟩ := twenty hc' f hf t (min (1 / 2) (r0 * s / 3)) t0 t1 (by positivity) ((min_le_left _ _).trans_lt (by norm_num))
    filter_upwards [U_le (eventually_ge_atTop n0)] with k hk' g hg S big hS
    let T : E5 ≃ₗ[ℝ] E5 := LinearEquiv.ofInjectiveEndo (matE g) (matE_inj hg)
    let F' : Finset ((E k).A × (E k).B × (E k).X) := S.map (Function.Embedding.subtype (· ∈ (E k).F))
    have sF : F' ⊆ (E k).F := fun m hm => by obtain ⟨m', _, rfl⟩ := mem_map.mp hm; exact m'.2
    have nT : ∀ i y, matE g ((E k).vec i y) ≠ 0 := fun i y h => (E k).nz c0 i y (matE_inj hg (h.trans (map_zero _).symm))
    have wide : Wide ((E k).C.pic ((E k).g.trans T)) F' t := fun m hm => by
      obtain ⟨m', h1, rfl⟩ := mem_map.mp hm
      obtain ⟨h2, h3⟩ := hS m' h1
      have ap : ∀ i j, i ≠ j → Apart t (unit (matE g ((E k).vec0 i ((E k).φ i m')))) (unit (matE g ((E k).vec0 j ((E k).φ j m')))) := fun i j hij => by
        rw [(E k).unit_mat c0, (E k).unit_mat c0]
        exact apart_unit (nT _ _) (nT _ _) (ht _ _ (h2 i) (h2 j) (h3 i j hij))
      exact ⟨ap 0 1 (by decide), ap 0 2 (by decide), ap 1 2 (by decide)⟩
    obtain ⟨P, dP, G, sG, hG, near⟩ := h0 (E k).Q (E k).cl (E k).up (E k).n (hk'.trans (hk k)) (E k).A (E k).B (E k).X (E k).C ((E k).g.trans T) F' (E k).hn (E k).hQ ((E k).hF.mono sF)
      (by rw [sq]; exact big.trans (le_of_eq (sub_card (F := (E k).F) S))) wide
    obtain ⟨w, w1, w4, hw⟩ := normal3 dP
    obtain ⟨G', sG', cG, hG'⟩ := sub_ex S sG
    refine ⟨w, w4, by rw [dot_self, w1]; norm_num, G', sG', by rw [← sq]; exact hG.trans (le_of_eq cG), fun m hm i => ?_⟩
    have n1 : far (unit (matE g ((E k).vec0 i ((E k).φ i m)))) P ≤ min (1 / 2) (r0 * s / 3) := by
      obtain ⟨h1, h2, h3⟩ := near m.1 (hG' m hm)
      exact match i with | 0 => h1 | 1 => h2 | 2 => h3
    rw [(E k).unit_mat c0] at n1
    set z := matE g ((E k).vec i ((E k).φ i m)) with hz
    have zn : ‖z‖ ≤ 3 / s := by
      refine (norm_box ((hS m (sG' hm)).1 i)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      rw [div_pow, div_pow, one_pow]; have : 0 < s ^ 2 := by positivity
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) this.le
    have e1 : dot w z = ‖z‖ * inner ℝ w (unit z) := by
      rw [dot_inner, unit, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nT _ _)), one_mul]
    show |dot w z| ≤ r0
    rw [e1, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc _ ≤ 3 / s * (r0 * s / 3) := mul_le_mul zn ((hw _).trans (n1.trans (min_le_right _ _))) (abs_nonneg _) (by positivity)
      _ = r0 := by field_simp⟩
  pl := fun k v1 v2 li S h => (E k).pl c0 li S h
end Cex

set_option maxHeartbeats 1000000 in
/-- **THEOREM 21 of P1082** -/
theorem theorem21 : Theorem21 := by
  classical
  intro f hf c s0 c0 c1 hs s1
  by_contra hc; push Not at hc
  have ex : ∀ k : ℕ, ∃ e : Cex f c s0, k ≤ e.n := fun k => by
    obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / c)
    obtain ⟨Q, cl, up, n, hn, A, B, X, iA, iB, iX, C, g, F, h1, h2, h3, h4, h5⟩ := hc (k + K0)
    refine ⟨⟨n, Q, cl, up, A, B, X, C, g, F, h1, h2, h3, h4, h5, hK0.trans_le ?_⟩, (Nat.le_add_right _ _).trans hn⟩
    exact_mod_cast (Nat.le_add_left _ _).trans hn
  choose E hk using ex
  let Y := Cex.ctx E hk c0 hf
  let u : Fin 5 → Fin 5 → K := fun k l => if k = l then 1 else 0
  have vu : ∀ i k y, Y.val i (u k) y = ev (fun n y => Y.pt i n y k) y := fun i k y => by
    simp only [Ctx.val, u, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have fin : ∀ i k y, Fi (Y.val i (u k) y) := fun i k y => fi_of_le (k := 1) (by
    rw [vu]; exact Germ.coe_le.mpr (Eventually.of_forall fun n => (Y.bd i n _ _).trans (le_of_eq Nat.cast_one.symm)))
  have s2 : 0 < Real.sin s0 := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  refine Ctx.no_ctx (Y := Y) (d0 := 5) (u0 := u) (G0 := Set.univ) ⟨?_, MeasurableSet.univ, ?_, fun m _ i k => fin i k _, fun m _ i k hk' => absurd k.2 (not_lt.mpr hk'), fun m _ i j hij => ?_⟩
  · have : (u : Matrix (Fin 5) (Fin 5) K) = (1 : Matrix (Fin 5) (Fin 5) K) := by
      ext k l; show (if k = l then (1 : K) else 0) = _; rw [Matrix.one_apply]
    exact fun h => one_ne_zero (((congrArg Matrix.det this).trans Matrix.det_one).symm.trans h)
  · have h1 := Ctx.mass_ge (Y := Y) (fun n => univ) (c := c) (Eventually.of_forall fun k => by
      have h2 := (E k).big
      have h3 : (#(univ : Finset (Y.M k)) : ℝ) = #(E k).F := by exact_mod_cast (card_univ (α := {m // m ∈ (E k).F})).trans (Fintype.card_coe _)
      rw [h3, ← sq]; exact h2)
    have e : (int fun n => ((univ : Finset (Y.M n)) : Set (Y.M n))) = Set.univ := by simp only [coe_univ]; exact int_univ
    rw [e] at h1
    intro hz; rw [Measure.real, hz] at h1; exact absurd h1 (not_le.mpr c0)
  · -- the areas
    have e := ev_gram (M := Y.M) (fun k n y => Y.pt i n y k) (fun k n y => Y.pt j n y k) (Y.pi i m) (Y.pi j m)
    simp only [← vu] at e
    have fa := fun k => fin i k (Y.pi i m); have fb := fun k => fin j k (Y.pi j m)
    have q1 := Fi.sum (t := univ) fun k _ => (fa k).mul (fa k)
    have q2 := Fi.sum (t := univ) fun k _ => (fb k).mul (fb k)
    have q3 := Fi.sum (t := univ) fun k _ => (fa k).mul (fb k)
    have F := (q1.mul q2).sub (q3.mul q3)
    have S : st ((∑ k, Y.val i (u k) (Y.pi i m) * Y.val i (u k) (Y.pi i m)) * (∑ k, Y.val j (u k) (Y.pi j m) * Y.val j (u k) (Y.pi j m)) -
        (∑ k, Y.val i (u k) (Y.pi i m) * Y.val j (u k) (Y.pi j m)) * ∑ k, Y.val i (u k) (Y.pi i m) * Y.val j (u k) (Y.pi j m)) = gram (Y.ub u i (Y.pi i m)) (Y.ub u j (Y.pi j m)) := by
      rw [st_sub (q1.mul q2) (q3.mul q3), st_mul q1 q2, st_mul q3 q3, st_sum fun k _ => (fa k).mul (fa k), st_sum fun k _ => (fb k).mul (fb k), st_sum fun k _ => (fa k).mul (fb k)]
      simp only [st_mul (fa _) (fa _), st_mul (fb _) (fb _), st_mul (fa _) (fb _)]; unfold gram dot Ctx.ub; rw [sq]
    refine lt_of_lt_of_le (by positivity : 0 < Real.sin s0 ^ 2) ?_
    rw [← S]
    refine ArchimedeanClass.le_stdPart_of_le cK F ?_
    rw [← sq (∑ k, Y.val i (u k) (Y.pi i m) * Y.val j (u k) (Y.pi j m)), ← e]
    exact Germ.coe_le.mpr (Eventually.of_forall fun k => apart_gram hs ((E k).norm1 c0 _ _) ((E k).norm1 c0 _ _) ((E k).apart (m k) i j hij))

/-- from Theorem 21 to `o(n²)` -/
lemma few_of (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)) (hn : ∀ n, AtMost n (A n) (B n) (X n))
    {f : ℕ → ℝ} (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) {Q : Class} (cl : Q.Closed) (up : Q.UP f) {s0 : ℝ} (hs : 0 < s0) (s1 : s0 < 1)
    (H : ∀ n, ∀ F, (C n).Family F → F.Nonempty → Q n _ _ _ (C n) ∧ Wide ((C n).pic (LinearEquiv.refl ℝ E5)) F s0) : Few A B X C := by
  intro ε hε
  obtain ⟨n0, h⟩ := theorem21 f hf (min ε (1 / 2)) s0 (by positivity) ((min_le_right _ _).trans_lt (by norm_num)) hs s1
  refine ⟨max n0 1, fun n hn' F hF => ?_⟩
  by_contra hc; push Not at hc
  have ne : F.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #F := lt_of_le_of_lt (by positivity) hc
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := H n F hF ne
  exact h Q cl up n ((le_max_left _ _).trans hn') _ _ _ (C n) _ F (hn n) h1 hF ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hc.le) h2

lemma Apart.mono {s t : ℝ} {u v : E5} (h : s ≤ t) (h' : Apart t u v) : Apart s u v := ⟨h.trans h'.1, h'.2.trans (by linarith)⟩

/-- **Corollary 21.1 of P1082** -/
theorem corollary211 : Corollary211 := by
  intro R R0 A B X _ _ _ C hn bd os gap
  have cl : ∀ l, Continuous fun v : E5 => v l := fun l => by fun_prop
  have K := (compact_box R).prod (compact_box R)
  obtain ⟨s1, p1, q1, h1⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 0 = 0 ∧ w.2 1 = 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter (isClosed_eq ((cl 1).comp continuous_snd) continuous_const))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.2 one_ne_zero⟩) (fun w hw k hk e => hk (by
      have := congrArg (fun v : E5 => v 0) e; simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at this; linarith))
  obtain ⟨s2, p2, q2, h2⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 0 = 1 ∧ 1 / R ≤ w.2 1 - w.1 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (((cl 1).comp continuous_snd).sub ((cl 1).comp continuous_fst))))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at e0 e1
      have := hw.2.2.2; have r := one_div_pos.mpr R0
      rw [e1, show k = 1 by linarith] at this; linarith)
  obtain ⟨s3, p3, q3, h3⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.2 0 = 1 ∧ w.1 0 = 0 ∧ w.1 1 = 1})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_snd) continuous_const).inter ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter (isClosed_eq ((cl 1).comp continuous_fst) continuous_const))))
    (fun w hw => ⟨ne_zero_of hw.2.2.2 one_ne_zero, ne_zero_of hw.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have := congrArg (fun v : E5 => v 0) e; simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at this; linarith)
  obtain ⟨K0, hK⟩ := oneSide_up
  refine few_of A B X C hn (pow_small K0) (Q := fun _ _ _ _ C => C.OneSide) (fun _ _ _ _ C hC p q r => ⟨fun i => hC.1 i, fun j => hC.2.1 j, fun k => hC.2.2.1 k, fun i k => hC.2.2.2 i k⟩) hK
    (s0 := min s1 (min s2 s3)) (by positivity) ((min_le_left _ _).trans_lt q1) fun n F _ _ => ⟨os n, fun m _ => ?_⟩
  obtain ⟨o1, o2, o3, o4⟩ := os n
  obtain ⟨b1, b2, b3⟩ := bd n
  have za := ne_zero_of (o1 m.1) one_ne_zero
  have zb := ne_zero_of (o2 m.2.1).2 one_ne_zero
  have zx := ne_zero_of (o3 m.2.2) one_ne_zero
  exact ⟨Apart.mono (min_le_left _ _) (apart_unit za zb (h1 (C n |>.a m.1, C n |>.b m.2.1) ⟨⟨b1 _, b2 _⟩, o1 _, (o2 _).1, (o2 _).2⟩)),
    Apart.mono ((min_le_right _ _).trans (min_le_left _ _)) (apart_unit za zx (h2 (C n |>.a m.1, C n |>.x m.2.2) ⟨⟨b1 _, b3 _⟩, o1 _, o3 _, gap n _ _⟩)),
    Apart.mono ((min_le_right _ _).trans (min_le_right _ _)) (apart_unit zb zx (h3 (C n |>.b m.2.1, C n |>.x m.2.2) ⟨⟨b2 _, b3 _⟩, o3 _, (o2 _).1, (o2 _).2⟩))⟩

/-- hubs in `r n` hyperplanes that separate `A` from `B` -/
def Planes (r : ℕ → ℕ) : Class := fun n A B X C => ∃ T : Fin (r n) → (E5 →ₗ[ℝ] ℝ), (∀ k, ∃ i, T i (C.x k) = 0) ∧ (∀ i j, 0 < T i (C.a j)) ∧ ∀ i j, T i (C.b j) < 0

/-- Theorem 16 as (UP) -/
lemma planes_up {r : ℕ → ℕ} (hr : Small r) : ∃ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) ∧ (Planes r).UP f := by
  obtain ⟨K, hK⟩ := theorem16
  refine ⟨fun n => K * (r n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ), fun ε hε => ?_, fun n A B X _ _ _ C ⟨T, h1, h2, h3⟩ hn ⟨E, e1, e2, e3⟩ F hF => ?_⟩
  · obtain ⟨n0, h0⟩ := hr ((ε / (|K| + 1)) ^ 2) (by positivity)
    refine ⟨n0, fun n hn => ?_⟩
    have n1 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : (r n : ℝ) ^ (1 / 2 : ℝ) ≤ ε / (|K| + 1) * Real.sqrt n := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_sqrt (h0 n hn)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    show K * (r n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ ε * (n : ℝ) ^ 2
    rw [← sqrt_three]
    have h2 : K * (r n : ℝ) ^ (1 / 2 : ℝ) ≤ ε * Real.sqrt n := by
      have p : (0 : ℝ) ≤ (r n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc _ ≤ (|K| + 1) * (r n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) p
        _ ≤ (|K| + 1) * (ε / (|K| + 1) * Real.sqrt n) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by have : |K| + 1 ≠ 0 := by positivity
                    field_simp
    calc _ ≤ ε * Real.sqrt n * (n * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * n * (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [Real.mul_self_sqrt n1]; ring
  · exact hK n (r n) A B X C T hn h1 h2 h3 E F hF fun m _ => Or.inl ⟨e1 _, e2 _, e3 _⟩

lemma frm_nrm (x v : E5) : frm (nrm x) v = x 1 * v 0 - x 0 * v 1 := by
  show dot (nrm x) v = _; rw [dot_inner, inner_nrm]

/-- **Corollary 21.2 of P1082** -/
theorem corollary212 : Corollary212 := by
  classical
  intro R R0 A B X _ _ _ C hn bd ha hb hab hx hxa hxb r ρ hr hρ
  have cl : ∀ l, Continuous fun v : E5 => v l := fun l => by fun_prop
  have K := (compact_box R).prod (compact_box R)
  have Ri := one_div_pos.mpr R0
  have R2 : 0 < 1 / R ^ 2 := by positivity
  have k2 : IsClosed {w : E5 × E5 | w.1 0 = 1 ∧ 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2 ∧ 1 / R ≤ w.2 1 - w.1 1 * w.2 0} := by
    have a1 : IsClosed {w : E5 × E5 | w.1 0 = 1} := isClosed_eq (by fun_prop) (by fun_prop)
    have a2 : IsClosed {w : E5 × E5 | 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have a3 : IsClosed {w : E5 × E5 | 1 / R ≤ w.2 1 - w.1 1 * w.2 0} := isClosed_le (by fun_prop) (by fun_prop)
    exact a1.inter (a2.inter a3)
  have k3 : IsClosed {w : E5 × E5 | w.1 1 = 1 ∧ 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2 ∧ 1 / R ≤ w.2 0 - w.1 0 * w.2 1} := by
    have a1 : IsClosed {w : E5 × E5 | w.1 1 = 1} := isClosed_eq (by fun_prop) (by fun_prop)
    have a2 : IsClosed {w : E5 × E5 | 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have a3 : IsClosed {w : E5 × E5 | 1 / R ≤ w.2 0 - w.1 0 * w.2 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact a1.inter (a2.inter a3)
  obtain ⟨s1, p1, q1, h1⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ w.2 1 = 1 ∧ 1 / R ≤ 1 - w.1 1 * w.2 0})
    (K.inter_right ((isClosed_eq ((cl 0).comp continuous_fst) continuous_const).inter ((isClosed_eq ((cl 1).comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.sub (((cl 1).comp continuous_fst).mul ((cl 0).comp continuous_snd)))))))
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, ne_zero_of hw.2.2.1 one_ne_zero⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1, hw.2.2.1] at e0 e1
      have := hw.2.2.2
      rw [e0, show w.1 1 * (k * 1) = 1 by linarith] at this; linarith)
  have nzx : ∀ v : E5, 1 / R ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 → v ≠ 0 := fun v h e => by rw [e] at h; simp at h; linarith [show 0 < (R ^ 2)⁻¹ by positivity]
  obtain ⟨s2, p2, q2, h2⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 0 = 1 ∧ 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2 ∧ 1 / R ≤ w.2 1 - w.1 1 * w.2 0})
    (K.inter_right k2)
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, nzx _ hw.2.2.1⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1] at e0 e1
      have := hw.2.2.2
      rw [e0, e1] at this; linarith)
  obtain ⟨s3, p3, q3, h3⟩ := compact_apart (S := {w : E5 × E5 | w ∈ {v : E5 | ∀ l, |v l| ≤ R} ×ˢ {v : E5 | ∀ l, |v l| ≤ R} ∧ w.1 1 = 1 ∧ 1 / R ^ 2 ≤ w.2 0 ^ 2 + w.2 1 ^ 2 ∧ 1 / R ≤ w.2 0 - w.1 0 * w.2 1})
    (K.inter_right k3)
    (fun w hw => ⟨ne_zero_of hw.2.1 one_ne_zero, nzx _ hw.2.2.1⟩) (fun w hw k hk e => by
      have e0 := congrArg (fun v : E5 => v 0) e; have e1 := congrArg (fun v : E5 => v 1) e
      simp only [PiLp.smul_apply, smul_eq_mul, hw.2.1] at e0 e1
      have := hw.2.2.2
      rw [e0, e1] at this; linarith)
  obtain ⟨f, hf, up⟩ := planes_up hr
  refine few_of A B X C hn hf (Q := Planes r) (fun n _ _ _ C ⟨T, t1, t2, t3⟩ p q r => ⟨T, fun k => t1 k, fun i j => t2 i j, fun i j => t3 i j⟩) up
    (s0 := min s1 (min s2 s3)) (by positivity) ((min_le_left _ _).trans_lt q1) fun n F _ ⟨m0, _⟩ => ⟨?_, fun m _ => ?_⟩
  · let rep : Fin (r n) → X n := fun i => if h : ∃ k, ρ n k = i then h.choose else m0.2.2
    refine ⟨fun i => frm (nrm ((C n).x (rep i))), fun k => ⟨ρ n k, ?_⟩, fun i j => ?_, fun i j => ?_⟩
    · have h : ∃ k', ρ n k' = ρ n k := ⟨k, rfl⟩
      have h' : ρ n (rep (ρ n k)) = ρ n k := by simp only [rep, dif_pos h]; exact h.choose_spec
      have := hρ n _ _ h'
      rw [frm_nrm]; linarith
    · rw [frm_nrm, ha]; have := hxa n j (rep i); linarith
    · rw [frm_nrm, hb]; have := hxb n j (rep i); linarith
  · obtain ⟨b1, b2, b3⟩ := bd n
    have za := ne_zero_of (ha n m.1) one_ne_zero
    have zb := ne_zero_of (hb n m.2.1) one_ne_zero
    have zx := nzx _ (hx n m.2.2)
    exact ⟨Apart.mono (min_le_left _ _) (apart_unit za zb (h1 (C n |>.a m.1, C n |>.b m.2.1) ⟨⟨b1 _, b2 _⟩, ha n _, hb n _, hab n _ _⟩)),
      Apart.mono ((min_le_right _ _).trans (min_le_left _ _)) (apart_unit za zx (h2 (C n |>.a m.1, C n |>.x m.2.2) ⟨⟨b1 _, b3 _⟩, ha n _, hx n _, hxa n _ _⟩)),
      Apart.mono ((min_le_right _ _).trans (min_le_right _ _)) (apart_unit zb zx (h3 (C n |>.b m.2.1, C n |>.x m.2.2) ⟨⟨b2 _, b3 _⟩, hb n _, hx n _, hxb n _ _⟩))⟩
end Shapes.Bend
#print axioms Shapes.Bend.theorem21
#print axioms Shapes.Bend.corollary211
#print axioms Shapes.Bend.corollary212
