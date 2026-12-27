import Bend.Plane5
import Bend.Ten

/-!
# P1066: Theorem 16, distances to linear subspaces of `ℝ^5`, pictures, the fan at one hub for hubs in hyperplanes (Lemma V in `ℝ^5`)
-/
open Finset
namespace Shapes.Bend

/-! ### distances -/
lemma far_eq (v : E5) (P : Submodule ℝ E5) : far v P = ‖v - P.starProjection v‖ := by
  rw [far, ← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]

lemma far_nonneg (v : E5) (P : Submodule ℝ E5) : 0 ≤ far v P := Metric.infDist_nonneg

lemma far_smul (c : ℝ) (v : E5) (P : Submodule ℝ E5) : far (c • v) P = |c| * far v P := by
  rw [far_eq, far_eq, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

lemma far_add (u v : E5) (P : Submodule ℝ E5) : far (u + v) P ≤ far u P + far v P := by
  rw [far_eq, far_eq, far_eq, map_add]; convert norm_add_le (u - P.starProjection u) (v - P.starProjection v) using 2; abel

lemma far_le {v q : E5} {P : Submodule ℝ E5} (hq : q ∈ P) : far v P ≤ ‖v - q‖ := by
  rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hq

lemma far_le_norm (v : E5) (P : Submodule ℝ E5) : far v P ≤ ‖v‖ := by simpa using far_le (v := v) P.zero_mem

lemma far_mem {v : E5} {P : Submodule ℝ E5} (h : v ∈ P) : far v P = 0 := le_antisymm (by simpa using far_le (v := v) h) (far_nonneg _ _)

lemma far_mono {v : E5} {P Q : Submodule ℝ E5} (h : P ≤ Q) : far v Q ≤ far v P := Metric.infDist_le_infDist_of_subset h ⟨0, P.zero_mem⟩

/-- a subspace of dimension at most 3 lies in one of dimension 3 -/
lemma exists_three (P : Submodule ℝ E5) (h : Module.finrank ℝ P ≤ 3) : ∃ Q : Submodule ℝ E5, P ≤ Q ∧ Module.finrank ℝ Q = 3 := by
  have key : ∀ k : ℕ, ∀ P : Submodule ℝ E5, Module.finrank ℝ P + k = 3 → ∃ Q : Submodule ℝ E5, P ≤ Q ∧ Module.finrank ℝ Q = 3 := by
    intro k
    induction k with
    | zero => exact fun P h => ⟨P, le_rfl, h⟩
    | succ k ih =>
      intro P h
      obtain ⟨v, hv⟩ : ∃ v, v ∉ P := by
        by_contra hc; push Not at hc
        rw [(Submodule.eq_top_iff').mpr hc, finrank_top] at h
        simp at h; omega
      have : Module.finrank ℝ (P ⊔ Submodule.span ℝ {v} : Submodule ℝ E5) = Module.finrank ℝ P + 1 := Submodule.finrank_sup_span_singleton hv
      obtain ⟨Q, h1, h2⟩ := ih (P ⊔ Submodule.span ℝ {v}) (by omega)
      exact ⟨Q, le_sup_left.trans h1, h2⟩
  exact key (3 - Module.finrank ℝ P) P (by omega)

/-! ### pictures -/
lemma unit_le (v : E5) : ‖unit v‖ ≤ 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h]; norm_num
  · rw [inv_mul_cancel₀ h]

lemma unit_norm {v : E5} (h : v ≠ 0) : ‖unit v‖ = 1 := by rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma unit_norm' {v : E5} (h : unit v ≠ 0) : ‖unit v‖ = 1 := unit_norm fun e => h (by rw [e, unit, smul_zero])

variable {A B X : Type}

lemma Vec.Family.pic {C : Vec A B X} {F : Finset (A × B × X)} (h : C.Family F) (g : E5 ≃ₗ[ℝ] E5) : (C.pic g).Family F := by
  refine ⟨fun m hm => ?_, h.2⟩
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h.1 m hm
  have e : ∀ v, (y ∘ₗ g.symm.toLinearMap) (unit (g v)) = ‖g v‖⁻¹ * y v := fun v => by simp [unit]
  have p : ∀ v, 0 < y v → 0 < ‖g v‖⁻¹ * y v := fun v hv => mul_pos (inv_pos.mpr (norm_pos_iff.mpr fun e => by
    rw [g.map_eq_zero_iff.mp e, map_zero] at hv; exact lt_irrefl _ hv)) hv
  refine ⟨y ∘ₗ g.symm.toLinearMap, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (e _).trans (by rw [h1, mul_zero])
  · exact (e _).trans (by rw [h2, mul_zero])
  · exact (e _).trans (by rw [h3, mul_zero])
  · exact lt_of_lt_of_eq (p _ (h4 i hi)) (e _).symm
  · exact lt_of_lt_of_eq (p _ (h5 i hi)) (e _).symm
  · exact lt_of_lt_of_eq (p _ (h6 i hi)) (e _).symm

lemma Vec.Family.mono {C : Vec A B X} {F G : Finset (A × B × X)} (h : C.Family F) (s : G ⊆ F) : C.Family G := ⟨fun m hm => h.1 m (s hm), h.2.mono s⟩

/-! ### the fan -/

/-- **Lemma V in `ℝ^5`**, all hubs in one hyperplane -/
theorem Vec.fan5 [DecidableEq A] (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {l : E5 →ₗ[ℝ] ℝ} (la : ∀ i, 0 < l (C.a i)) (lb : ∀ i, 0 < l (C.b i))
    (lx : ∀ i, 0 < l (C.x i)) {t : E5} (ht : ‖t‖ = 1) (ta : ∀ i, 0 < inner ℝ t (C.a i)) (tb : ∀ i, inner ℝ t (C.b i) < 0) (tx : ∀ i, inner ℝ t (C.x i) = 0)
    {η : ℝ} (hη : 0 < η) (y : X) (hy : ∀ m ∈ F, m.2.2 = y) (H : ∀ m ∈ F, ∃ d : ℝ, 0 ≤ d ∧ ‖ss t (C.a m.1) (C.b m.2.1) - d • C.x m.2.2‖ ≤ η / 20) :
    ∃ P : Submodule ℝ E5, Module.finrank ℝ P = 3 ∧ ∀ m ∈ F, far ((inner ℝ t (C.a m.1))⁻¹ • C.a m.1) P ≤ η ∧ far ((-inner ℝ t (C.b m.2.1))⁻¹ • C.b m.2.1) P ≤ η + η / 20 := by
  obtain ⟨ι, a, b, x, ha, hb, hx, sf⟩ := C.toSF hF la lb lx ht ta tb tx
  obtain ⟨P, h1, h2, h3⟩ := sf.fan' hη y hy fun m hm => by
    obtain ⟨d, d0, hd⟩ := H m hm
    refine ⟨d, d0, ?_⟩
    rw [← ι.norm_map, map_sub, map_smul, sum_eq_ss (ha _) (hb _), hx]; exact hd
  obtain ⟨p, hp⟩ := IsPlane.nonempty h1
  let D : Submodule ℝ E5 := P.direction.map ι.toLinearMap
  have dD : Module.finrank ℝ D ≤ 2 := h1 ▸ Submodule.finrank_map_le _ _
  obtain ⟨Q, hQ, dQ⟩ := exists_three (D ⊔ Submodule.span ℝ {ι p + t}) (by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank D (Submodule.span ℝ {ι p + t})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {ι p + t}) ≤ 1 := (finrank_span_le_card ({ι p + t} : Set E5)).trans (by simp)
    omega)
  have xQ : C.x y ∈ Q := hQ (Submodule.mem_sup_left ⟨x y, h2, hx y⟩)
  have aQ : ∀ m ∈ F, far ((inner ℝ t (C.a m.1))⁻¹ • C.a m.1) Q ≤ η := fun m hm => by
    obtain ⟨q, hq, hd⟩ := (AffineSubspace.closed_of_finiteDimensional P).exists_infDist_eq_dist ⟨p, hp⟩ (a m.1)
    have e : ι q + t = ι (q - p) + (ι p + t) := by rw [map_sub]; abel
    have mq : ι q + t ∈ Q := by
      rw [e]
      exact Q.add_mem (hQ (Submodule.mem_sup_left ⟨q - p, AffineSubspace.vsub_mem_direction hq hp, rfl⟩)) (hQ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    refine (far_le mq).trans ?_
    have e2 : (inner ℝ t (C.a m.1))⁻¹ • C.a m.1 - (ι q + t) = ι (a m.1 - q) := by rw [map_sub, ha]; abel
    rw [e2, ι.norm_map, ← dist_eq_norm, ← hd]; exact h3 m hm
  refine ⟨Q, dQ, fun m hm => ⟨aQ m hm, ?_⟩⟩
  obtain ⟨d, d0, hd⟩ := H m hm
  have e : (-inner ℝ t (C.b m.2.1))⁻¹ • C.b m.2.1 = (-1 : ℝ) • ((inner ℝ t (C.a m.1))⁻¹ • C.a m.1) + ((ss t (C.a m.1) (C.b m.2.1) - d • C.x m.2.2) + d • C.x m.2.2) := by
    rw [ss]; module
  have f1 := far_add ((-1 : ℝ) • ((inner ℝ t (C.a m.1))⁻¹ • C.a m.1)) ((ss t (C.a m.1) (C.b m.2.1) - d • C.x m.2.2) + d • C.x m.2.2) Q
  have f2 := far_add (ss t (C.a m.1) (C.b m.2.1) - d • C.x m.2.2) (d • C.x m.2.2) Q
  have f3 : far (d • C.x m.2.2) Q = 0 := far_mem (Q.smul_mem _ (by rw [hy m hm]; exact xQ))
  have f4 := far_le_norm (ss t (C.a m.1) (C.b m.2.1) - d • C.x m.2.2) Q
  have f5 := aQ m hm
  rw [far_smul] at f1
  rw [show |(-1 : ℝ)| = 1 by norm_num, one_mul] at f1
  rw [e]; linarith

/-- the same for one hub of a configuration with hubs in several hyperplanes -/
theorem Vec.fan5' (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {l : E5 →ₗ[ℝ] ℝ} (la : ∀ i, 0 < l (C.a i)) (lb : ∀ i, 0 < l (C.b i))
    (lx : ∀ i, 0 < l (C.x i)) {r : ℕ} {T : Fin r → E5} {c : X → Fin r} (S : Separating C T c)
    {η : ℝ} (hη : 0 < η) (y : X) (H : ∀ m ∈ F, ∃ d : ℝ, 0 ≤ d ∧ ‖ss (T (c m.2.2)) (C.a m.1) (C.b m.2.1) - d • C.x m.2.2‖ ≤ η / 20) :
    ∃ P : Submodule ℝ E5, Module.finrank ℝ P = 3 ∧ ∀ m ∈ F, m.2.2 = y →
      far ((inner ℝ (T (c y)) (C.a m.1))⁻¹ • C.a m.1) P ≤ η ∧ far ((-inner ℝ (T (c y)) (C.b m.2.1))⁻¹ • C.b m.2.1) P ≤ η + η / 20 := by
  classical
  obtain ⟨S1, S2, S3, S4⟩ := S
  obtain ⟨P, h1, h2⟩ := (C.hub fun k => k = y).fan5 (hF.hub _) la lb (fun k => lx k) (S1 (c y)) (S3 _) (S4 _) (fun k => by
    have := S2 k.1; exact (congrArg (fun j => inner ℝ (T (c j)) (C.x k.1)) k.2).symm.trans this) hη ⟨y, rfl⟩ (fun m _ => Subtype.ext m.2.2.2) fun m hm => by
      obtain ⟨d, d0, hd⟩ := H _ (mem_hubF.mp hm)
      refine ⟨d, d0, ?_⟩
      have e : c m.2.2.1 = c y := congrArg c m.2.2.2
      simp only [e] at hd; exact hd
  refine ⟨P, h1, fun m hm hy => ?_⟩
  exact h2 (m.1, m.2.1, ⟨m.2.2, hy⟩) (mem_hubF.mpr hm)

/-! ### Theorem 16 -/

/-- a linear form that is positive at some vector, as a unit normal -/
lemma normal_of (τ : E5 →ₗ[ℝ] ℝ) {v0 : E5} (h : 0 < τ v0) : ∃ t : E5, ‖t‖ = 1 ∧ ∃ k : ℝ, 0 < k ∧ ∀ v, inner ℝ t v = k * τ v := by
  let w : E5 := (InnerProductSpace.toDual ℝ E5).symm (LinearMap.toContinuousLinearMap τ)
  have hw : ∀ v, inner ℝ w v = τ v := fun v => by simp [w]
  have w0 : w ≠ 0 := fun e => by have := hw v0; rw [e, inner_zero_left] at this; linarith
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w0)], ‖w‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr w0), fun v => ?_⟩
  rw [inner_smul_left, hw]; simp

lemma sqrt_three (n : ℕ) : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ (3 / 2 : ℝ) := by
  have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
  · rw [this, Real.rpow_add (by exact_mod_cast h), Real.rpow_one, Real.sqrt_eq_rpow]

/-- **Theorem 16 of P1066**, constant 4000 -/
theorem theorem16 : Theorem16 := by
  classical
  refine ⟨4000, fun n r A B X _ _ _ C T hn hc ta tb E F hF hE => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp; positivity
  choose c hc using hc
  have tn := fun i => normal_of (T i) (ta i m0.1)
  choose t t1 k k0 tk using tn
  have r1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (c m0.2.2).2)
  have n1 : 1 ≤ n := (Fintype.card_pos_iff.mpr ⟨m0.1⟩).trans_le hn.1
  have goal' : (4000 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = 4000 * n * Real.sqrt (r * n) := by
    rw [← sqrt_three, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  rw [goal']
  rcases C.positive hF hn with h | ⟨l, la, lb, lx⟩
  · refine h.trans ?_
    have : 1 ≤ Real.sqrt (r * n) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_le_mul r1 n1)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [card_classes F c]
  refine (sum_le_sum (g := fun i => 4000 * n * Real.sqrt (Fintype.card {k // c k = i})) fun i _ => ?_).trans ?_
  · obtain ⟨ι, a, b, x, ha, hb, hx, sf⟩ := (C.hub fun k => c k = i).toSF (hF.hub _) la lb (fun k => lx k) (t1 i) (fun j => by rw [tk]; exact mul_pos (k0 i) (ta i j))
      (fun j => by rw [tk]; exact mul_neg_of_pos_of_neg (k0 i) (tb i j)) (fun k => by rw [tk]; exact mul_eq_zero_of_right _ ((congrArg (fun j => T j (C.x k.1)) k.2).symm.trans (hc _)))
    refine (sf.t4 (E ∘ₗ ι.toLinearMap) (fun m hm => ?_) hn.1 hn.2.1 univ fun _ _ => mem_univ _).trans (by rw [card_univ])
    show E (ι (x m.2.2)) * E (ι (a m.1 + b m.2.1)) < 0
    rw [sum_eq_ss (ha _) (hb _), hx, ss, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have p1 : 0 < (inner ℝ (t i) (C.a m.1))⁻¹ := inv_pos.mpr (by rw [tk]; exact mul_pos (k0 i) (ta i _))
    have p2 : 0 < (-inner ℝ (t i) (C.b m.2.1))⁻¹ := inv_pos.mpr (neg_pos.mpr (by rw [tk]; exact mul_neg_of_pos_of_neg (k0 i) (tb i _)))
    rcases hE _ (mem_hubF.mp hm) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact mul_neg_of_neg_of_pos h3 (add_pos (mul_pos p1 h1) (mul_pos p2 h2))
    · exact mul_neg_of_pos_of_neg h3 (add_neg (mul_neg_of_pos_of_neg p1 h1) (mul_neg_of_pos_of_neg p2 h2))
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (classes_sqrt c hn.2.2) (by positivity)
end Shapes.Bend
#print axioms Shapes.Bend.theorem16
#print axioms Shapes.Bend.Vec.fan5'
