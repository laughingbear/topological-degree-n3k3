import Bend.End21
import Bend.Cor181
import Bend.Statement21

/-!
# P1082: Theorem 21 and Corollaries 21.1, 21.2
-/
open Filter Topology MeasureTheory Finset
namespace Shapes.Bend
open Shapes.Loeb

lemma dot_inner (v w : E5) : dot v w = inner ℝ v w := by simp only [dot, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; exact sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_self (v : E5) : dot v v = ‖v‖ ^ 2 := by rw [dot_inner, real_inner_self_eq_norm_sq]

/-- a linear form from five numbers -/
noncomputable def frm (v : Fin 5 → ℝ) : E5 →ₗ[ℝ] ℝ where
  toFun z := dot v z
  map_add' a b := by rw [dot_comm, show (⇑(a + b) : Fin 5 → ℝ) = ⇑a + ⇑b from rfl, dot_add, dot_comm a, dot_comm b]
  map_smul' t a := by rw [dot_comm, show (⇑(t • a) : Fin 5 → ℝ) = t • ⇑a from rfl, dot_smul, dot_comm a]; rfl

lemma gram_apart {s : ℝ} (s0 : 0 < s) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ u v : E5, (∀ l, |u l| ≤ 1 / s) → (∀ l, |v l| ≤ 1 / s) → s ≤ gram u v → Apart t u v := by
  set τ : ℝ := s ^ 5 / 25 with hτ
  have τ0 : 0 < τ := by positivity
  refine ⟨min (Real.sqrt τ) (1 / 2), by have := Real.sqrt_pos.mpr τ0; positivity, (min_le_right _ _).trans_lt (by norm_num), fun u v hu hv hg => ?_⟩
  have nb : ∀ w : E5, (∀ l, |w l| ≤ 1 / s) → ‖w‖ ^ 2 ≤ 5 / s ^ 2 := fun w hw => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_box hw) 2
    rw [Real.sq_sqrt (by positivity)] at this; refine this.trans (le_of_eq ?_); ring
  have nu := nb u hu; have nv := nb v hv
  have g : gram u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v : ℝ) ^ 2 := by unfold gram; rw [dot_self, dot_self, dot_inner]
  rw [g] at hg
  have p : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by have := sq_nonneg (inner ℝ u v : ℝ); linarith
  set θ := InnerProductGeometry.angle u v with hθ
  have s1 := InnerProductGeometry.sin_angle_nonneg u v
  have key : τ ≤ Real.sin θ ^ 2 := by
    have e : (inner ℝ u v : ℝ) = Real.cos θ * (‖u‖ * ‖v‖) := (InnerProductGeometry.cos_angle_mul_norm_mul_norm u v).symm
    have e2 : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v : ℝ) ^ 2 = Real.sin θ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by rw [e, Real.sin_sq]; ring
    rw [e2] at hg
    have b : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ 25 / s ^ 4 := (mul_le_mul nu nv (sq_nonneg _) (by positivity)).trans (le_of_eq (by field_simp; norm_num))
    have := hg.trans (mul_le_mul_of_nonneg_left b (sq_nonneg (Real.sin θ)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
    rw [hτ, div_le_iff₀ (by norm_num)]; calc s ^ 5 = s * s ^ 4 := by ring
      _ ≤ _ := this
  have q : Real.sqrt τ ≤ Real.sin θ := Real.sqrt_le_iff.mpr ⟨s1, key⟩
  have m := min_le_left (Real.sqrt τ) (1 / 2)
  constructor
  · exact m.trans (q.trans (Real.sin_le (InnerProductGeometry.angle_nonneg _ _)))
  · have := Real.sin_le (x := Real.pi - θ) (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _))
    rw [Real.sin_pi_sub] at this; linarith

lemma apart_gram {s : ℝ} (s0 : 0 < s) {u v : E5} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : Apart s u v) : Real.sin s ^ 2 ≤ gram u v := by
  have := h.cos s0 hu hv
  unfold gram; rw [dot_self, dot_self, dot_inner, hu, hv]; linarith

lemma unit_smul {t : ℝ} (ht : 0 < t) (v : E5) : unit (t • v) = unit v := by
  unfold unit; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- a form of length 1, without the last coordinate, that is small near a 3-dimensional subspace -/
lemma normal3 {P : Submodule ℝ E5} (hP : Module.finrank ℝ P = 3) : ∃ w : E5, ‖w‖ = 1 ∧ w 4 = 0 ∧ ∀ v, |(inner ℝ w v : ℝ)| ≤ far v P := by
  have d : Module.finrank ℝ Pᗮ = 2 := by have := Submodule.finrank_add_finrank_orthogonal P; rw [hP] at this; simp at this; omega
  let c4 : Pᗮ →ₗ[ℝ] ℝ := (EuclideanSpace.proj 4 : E5 →L[ℝ] ℝ).toLinearMap ∘ₗ Pᗮ.subtype
  have k : 0 < Module.finrank ℝ (LinearMap.ker c4) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker c4
    have h2 := Submodule.finrank_le (LinearMap.range c4)
    rw [d] at h1; rw [Module.finrank_self] at h2; omega
  haveI := Module.finrank_pos_iff.mp k
  obtain ⟨⟨⟨z, hz⟩, hz4⟩, ne⟩ := exists_ne (0 : LinearMap.ker c4)
  have z0 : z ≠ 0 := fun e => ne (Subtype.ext (Subtype.ext e))
  have z4 : z 4 = 0 := hz4
  refine ⟨unit z, unit_norm z0, by unfold unit; rw [PiLp.smul_apply, z4, smul_zero], fun v => ?_⟩
  obtain ⟨q, hq, e⟩ := far_attained v P
  have o : (inner ℝ (unit z) q : ℝ) = 0 := by unfold unit; rw [real_inner_smul_left, real_inner_comm, Submodule.mem_orthogonal P z |>.mp hz q hq, mul_zero]
  have : (inner ℝ (unit z) v : ℝ) = inner ℝ (unit z) (v - q) := by rw [inner_sub_right, o, sub_zero]
  rw [this, ← e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [unit_norm z0, one_mul]

/-- a matrix as a picture -/
noncomputable def matE (g : Matrix (Fin 5) (Fin 5) ℝ) : E5 →ₗ[ℝ] E5 := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toLinearMap ∘ₗ g.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toLinearMap
lemma matE_apply (g : Matrix (Fin 5) (Fin 5) ℝ) (v : E5) : (matE g v : Fin 5 → ℝ) = g.mulVec v := rfl
lemma matE_inj {g : Matrix (Fin 5) (Fin 5) ℝ} (h : g.det ≠ 0) : Function.Injective (matE g) := by
  have i : Function.Injective g.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr (isUnit_iff_ne_zero.mpr h))
  intro a b e
  have : g.mulVec a = g.mulVec b := by rw [← matE_apply, ← matE_apply, e]
  ext l; exact congrFun (i this) l

/-- a counterexample for one `n` -/
structure Cex (f : ℕ → ℝ) (c s0 : ℝ) where
  n : ℕ
  Q : Class
  cl : Q.Closed
  up : Q.UP f
  A : Type
  B : Type
  X : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fX : Fintype X]
  C : Vec A B X
  g : E5 ≃ₗ[ℝ] E5
  F : Finset (A × B × X)
  hn : AtMost n A B X
  hQ : Q n A B X C
  hF : C.Family F
  big : c * (n : ℝ) ^ 2 ≤ #F
  wide : Wide (C.pic g) F s0
  large : 1 / c < n

namespace Cex
variable {f : ℕ → ℝ} {c s0 : ℝ} (e : Cex f c s0)
attribute [instance] fA fB fX

/-- the three groups -/
def P (i : Fin 3) : Type := match i with | 0 => e.A | 1 => e.B | 2 => e.X
instance (i) : Fintype (e.P i) := match i with | 0 => e.fA | 1 => e.fB | 2 => e.fX
def M : Type := {m // m ∈ e.F}
instance : Fintype e.M := inferInstanceAs (Fintype {m // m ∈ e.F})
def φ (i : Fin 3) (m : e.M) : e.P i := match i with | 0 => m.1.1 | 1 => m.1.2.1 | 2 => m.1.2.2
noncomputable def vec (i : Fin 3) (y : e.P i) : E5 := match i, y with | 0, y => (e.C.pic e.g).a y | 1, y => (e.C.pic e.g).b y | 2, y => (e.C.pic e.g).x y
/-- the vector before it is scaled -/
noncomputable def vec0 (i : Fin 3) (y : e.P i) : E5 := match i, y with | 0, y => e.g (e.C.a y) | 1, y => e.g (e.C.b y) | 2, y => e.g (e.C.x y)
lemma vec_unit (i y) : e.vec i y = unit (e.vec0 i y) := match i, y with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

include e in
lemma npos (c0 : 0 < c) : 0 < e.n := by
  have := e.large; have : (0 : ℝ) < e.n := lt_trans (one_div_pos.mpr c0) this; exact_mod_cast this
lemma Fbig (c0 : 0 < c) : (e.n : ℝ) < #e.F := by
  have h1 := e.big; have h2 := e.large
  have np : (0 : ℝ) < e.n := by exact_mod_cast e.npos c0
  rw [div_lt_iff₀ c0] at h2
  nlinarith
lemma Mne (c0 : 0 < c) : Nonempty e.M := by
  have h1 := e.Fbig c0
  have : 0 < #e.F := by have : (0 : ℝ) < #e.F := lt_of_le_of_lt (Nat.cast_nonneg _) h1; exact_mod_cast this
  obtain ⟨m, hm⟩ := card_pos.mp this; exact ⟨⟨m, hm⟩⟩

lemma nz (c0 : 0 < c) (i y) : e.vec i y ≠ 0 := by
  rcases (e.C.pic e.g).positive (e.hF.pic e.g) e.hn with h | ⟨l, la, lb, lx⟩
  · exact absurd (e.Fbig c0) (not_lt.mpr h)
  · have : 0 < l (e.vec i y) := match i, y with | 0, y => la y | 1, y => lb y | 2, y => lx y
    intro h; rw [h, map_zero] at this; exact lt_irrefl _ this
lemma nz0 (c0 : 0 < c) (i y) : e.vec0 i y ≠ 0 := fun h => e.nz c0 i y (by rw [vec_unit, h, unit, smul_zero])
lemma norm1 (c0 : 0 < c) (i y) : ‖e.vec i y‖ = 1 := by rw [vec_unit]; exact unit_norm (e.nz0 c0 i y)

lemma inj (i j : Fin 3) (hij : i ≠ j) (m m' : e.M) (h : e.φ i m = e.φ i m') (h' : e.φ j m = e.φ j m') : m = m' := by
  by_contra ne
  obtain ⟨h1, h2, h3⟩ := e.hF.2 m.1 m.2 m'.1 m'.2 fun q => ne (Subtype.ext q)
  revert h h'
  fin_cases i <;> fin_cases j <;> intro h h' <;> first
    | exact hij rfl
    | exact h1 ⟨h, h'⟩
    | exact h1 ⟨h', h⟩
    | exact h2 ⟨h, h'⟩
    | exact h2 ⟨h', h⟩
    | exact h3 ⟨h, h'⟩
    | exact h3 ⟨h', h⟩

lemma apart (m : e.M) (i j : Fin 3) (hij : i ≠ j) : Apart s0 (e.vec i (e.φ i m)) (e.vec j (e.φ j m)) := by
  obtain ⟨h1, h2, h3⟩ := e.wide m.1 m.2
  exact match i, j, hij with
    | 0, 1, _ => h1
    | 1, 0, _ => h1.symm
    | 0, 2, _ => h2
    | 2, 0, _ => h2.symm
    | 1, 2, _ => h3
    | 2, 1, _ => h3.symm
    | 0, 0, h => absurd rfl h
    | 1, 1, h => absurd rfl h
    | 2, 2, h => absurd rfl h

/-- the form of a member -/
lemma form (m : e.M) : ∃ y : E5 →ₗ[ℝ] ℝ, (∀ i, y (e.vec i (e.φ i m)) = 0) ∧ ∀ i z, z ≠ e.φ i m → 0 < y (e.vec i z) := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := (e.hF.pic e.g).1 m.1 m.2
  exact ⟨y, fun i => match i with | 0 => h1 | 1 => h2 | 2 => h3, fun i z => match i, z with | 0, z => h4 z | 1, z => h5 z | 2, z => h6 z⟩

set_option maxHeartbeats 2000000 in
/-- **few members with all corners in a 3-dimensional subspace** -/
lemma pl (c0 : 0 < c) {v1 v2 : Fin 5 → ℝ} (li : LinearIndependent ℝ ![v1, v2]) (S : Finset e.M) (h : ∀ m ∈ S, ∀ i, dot v1 (e.vec i (e.φ i m)) = 0 ∧ dot v2 (e.vec i (e.φ i m)) = 0) : #S ≤ 2 * e.n := by
  classical
  -- at most two members at every `a`
  have two : ∀ y : e.P 0, #(S.filter fun m => e.φ 0 m = y) ≤ 2 := fun y => by
    by_contra hc; push Not at hc
    obtain ⟨m1, m2, m3, h1, h2, h3, n12, n13, n23⟩ := two_lt_card_iff.mp hc
    obtain ⟨s1, e1⟩ := mem_filter.mp h1; obtain ⟨s2, e2⟩ := mem_filter.mp h2; obtain ⟨s3, e3⟩ := mem_filter.mp h3
    have bne : ∀ {m m' : e.M}, e.φ 0 m = y → e.φ 0 m' = y → m ≠ m' → e.φ 1 m ≠ e.φ 1 m' := fun h h' ne q => ne (e.inj 0 1 (by decide) _ _ (h.trans h'.symm) q)
    -- four vectors in a 3-dimensional space
    let W : Submodule ℝ E5 := LinearMap.ker (frm v1) ⊓ LinearMap.ker (frm v2)
    have dW : Module.finrank ℝ W ≤ 3 := by
      let T : E5 →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![frm v1, frm v2]
      have kT : LinearMap.ker T = W := by
        ext z; simp only [T, W, LinearMap.mem_ker, Submodule.mem_inf]
        constructor
        · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
        · rintro ⟨h1, h2⟩; ext i; fin_cases i; exacts [h1, h2]
      have r := LinearMap.finrank_range_add_finrank_ker T
      have sur : LinearMap.range T = ⊤ := by
        by_contra ht
        obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ht)
        have hz : ∀ z : E5, φ (Pi.single 0 1) * dot v1 z + φ (Pi.single 1 1) * dot v2 z = 0 := fun z => by
          have h0 := LinearMap.mem_ker.mp (hφ ⟨z, rfl⟩)
          have ez : T z = dot v1 z • Pi.single 0 (1 : ℝ) + dot v2 z • Pi.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp [T, frm]
          rw [ez, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0; linarith
        have := LinearIndependent.pair_iff.mp li (φ (Pi.single 0 1)) (φ (Pi.single 1 1)) (funext fun l => by
          have := hz (EuclideanSpace.single l 1)
          simpa [dot] using this)
        refine φ0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
        fin_cases i
        · simpa using this.1
        · simpa using this.2
      rw [sur, finrank_top, kT] at r; simp at r; omega
    have inW : ∀ m ∈ S, ∀ i, e.vec i (e.φ i m) ∈ W := fun m hm i => Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (h m hm i).1, LinearMap.mem_ker.mpr (h m hm i).2⟩
    let q : Fin 4 → W := ![⟨_, inW m1 s1 0⟩, ⟨_, inW m1 s1 1⟩, ⟨_, inW m2 s2 1⟩, ⟨_, inW m3 s3 1⟩]
    have dep : ¬ LinearIndependent ℝ q := fun hq => by have := hq.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
    obtain ⟨t, ht, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
    have rel : t 0 • e.vec 0 (e.φ 0 m1) + t 1 • e.vec 1 (e.φ 1 m1) + t 2 • e.vec 1 (e.φ 1 m2) + t 3 • e.vec 1 (e.φ 1 m3) = 0 := by
      have := congrArg (Subtype.val : W → E5) ht
      rw [Fin.sum_univ_four] at this; simpa [q] using this
    obtain ⟨y1, a1, b1⟩ := e.form m1
    obtain ⟨y2, a2, b2⟩ := e.form m2
    obtain ⟨y3, a3, b3⟩ := e.form m3
    have z2 : y2 (e.vec 0 (e.φ 0 m1)) = 0 := by rw [e1, ← e2]; exact a2 0
    have z3 : y3 (e.vec 0 (e.φ 0 m1)) = 0 := by rw [e1, ← e3]; exact a3 0
    have r1 := congrArg y1 rel; have r2 := congrArg y2 rel; have r3 := congrArg y3 rel
    simp only [map_add, map_smul, smul_eq_mul, map_zero, a1 0, a1 1, mul_zero, zero_add] at r1
    simp only [map_add, map_smul, smul_eq_mul, map_zero, z2, a2 1, mul_zero, zero_add, add_zero] at r2
    simp only [map_add, map_smul, smul_eq_mul, map_zero, z3, a3 1, mul_zero, zero_add, add_zero] at r3
    have p12 := b1 1 _ (bne e2 e1 n12.symm); have p13 := b1 1 _ (bne e3 e1 n13.symm)
    have p21 := b2 1 _ (bne e1 e2 n12); have p23 := b2 1 _ (bne e3 e2 n23.symm)
    have p31 := b3 1 _ (bne e1 e3 n13); have p32 := b3 1 _ (bne e2 e3 n23)
    have sg : ∀ {x y p q : ℝ}, 0 < p → 0 < q → x * p + y * q = 0 → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := fun {x y p q} hp hq h => by
      refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
      · by_contra hh; push Not at hh; have := mul_pos hx hp; have := mul_nonneg hh hq.le; linarith
      · by_contra hh; push Not at hh; have := mul_neg_of_neg_of_pos hx hp; have := mul_nonpos_of_nonpos_of_nonneg hh hq.le; linarith
      · rw [hx, zero_mul, zero_add] at h; exact (mul_eq_zero.mp h).resolve_right hq.ne'
    have g1 := sg p12 p13 r1; have g2 := sg p21 p23 r2; have g3 := sg p31 p32 r3
    have t1 : t 1 = 0 := by
      rcases lt_trichotomy (t 1) 0 with h | h | h
      · have := g2.2.1 h; have := g1.1 (g3.2.1 h); linarith
      · exact h
      · have := g2.1 h; have := g1.2.1 (g3.1 h); linarith
    have t2 := g3.2.2 t1; have t3 := g2.2.2 t1
    have t0 : t 0 = 0 := by
      rw [t1, t2, t3] at rel; simp only [zero_smul, add_zero] at rel
      exact (smul_eq_zero.mp rel).resolve_right (e.nz c0 _ _)
    fin_cases k <;> exact hk (by assumption)
  have cd : #S = ∑ y : e.P 0, #(S.filter fun m => e.φ 0 m = y) := card_eq_sum_card_fiberwise fun m _ => mem_univ _
  rw [cd]
  refine (sum_le_card_nsmul univ _ 2 fun y _ => two y).trans ?_
  rw [card_univ, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ e.hn.1
end Cex
end Shapes.Bend
