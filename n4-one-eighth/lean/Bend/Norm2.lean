import Bend.Per2
import Bend.Lim3
import Bend.Main21

/-!
# P1099, Lemma 1: the normal form of a configuration, and Theorem 21 for the members with `t + α` of one size
-/
open Finset
namespace Shapes.Bend
open Shapes.Loeb
variable {A B X : Type}

/-- determinant of the coordinates 0, 1 -/
def d2 (u v : E5) : ℝ := u 0 * v 1 - u 1 * v 0
/-- a form in the coordinates 0, 1 -/
def lf2 (l0 l1 : ℝ) (v : E5) : ℝ := l0 * v 0 + l1 * v 1
/-- all corners on the positive side -/
def Pos (l0 l1 : ℝ) (C : Vec A B X) : Prop := ∀ i, 0 < lf2 l0 l1 (C.pt i)

lemma d2_ab {C : Vec A B X} (h : C.Both) (i j) : 0 < d2 (C.a i) (C.b j) := by have := h.2.2.1 i j; unfold d2; rw [h.1, h.2.1]; linarith
lemma d2_ax {C : Vec A B X} (h : C.Both) (i j) : 0 < d2 (C.a i) (C.x j) := by have := h.2.2.2.1 i j; unfold d2; rw [h.1]; linarith
lemma d2_xb {C : Vec A B X} (h : C.Both) (i j) : 0 < d2 (C.x i) (C.b j) := by have := h.2.2.2.2 j i; unfold d2; rw [h.2.1]; linarith

/-- **a second form** `d` with `d < 0` at the corners `a` and `d > 0` at the hubs and at the corners `b` -/
lemma second2 [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] {C : Vec A B X} (h : C.Both) {l0 l1 : ℝ} (hl : Pos l0 l1 C) :
    ∃ m0 m1 : ℝ, 0 < l0 * m1 - l1 * m0 ∧ (∀ i, lf2 m0 m1 (C.a i) < 0) ∧ (∀ k, 0 < lf2 m0 m1 (C.x k)) ∧ ∀ j, 0 < lf2 m0 m1 (C.b j) := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have la : ∀ i, 0 < lf2 l0 l1 (C.a i) := fun i => hl (.inl i)
  have lb : ∀ i, 0 < lf2 l0 l1 (C.b i) := fun i => hl (.inr (.inl i))
  have lx : ∀ i, 0 < lf2 l0 l1 (C.x i) := fun i => hl (.inr (.inr i))
  obtain ⟨k0, -, hk⟩ := exists_min_image (univ : Finset X) (fun k => d2 (C.a a) (C.x k) / lf2 l0 l1 (C.x k)) univ_nonempty
  have xx : ∀ k, 0 ≤ d2 (C.x k0) (C.x k) := fun k => by
    have := hk k (mem_univ _)
    rw [div_le_div_iff₀ (lx _) (lx _)] at this
    have e : lf2 l0 l1 (C.a a) * d2 (C.x k0) (C.x k) = d2 (C.a a) (C.x k) * lf2 l0 l1 (C.x k0) - d2 (C.a a) (C.x k0) * lf2 l0 l1 (C.x k) := by unfold lf2 d2; ring
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg (la a) hc; linarith
  obtain ⟨i0, -, hi⟩ := exists_min_image (univ : Finset A) (fun i => d2 (C.a i) (C.x k0) / lf2 l0 l1 (C.a i)) univ_nonempty
  obtain ⟨η, hη⟩ : ∃ η, η = d2 (C.a i0) (C.x k0) / lf2 l0 l1 (C.a i0) / 2 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact half_pos (div_pos (d2_ax h _ _) (la _))
  have e : ∀ v : E5, lf2 (-C.x k0 1 + η * l0) (C.x k0 0 + η * l1) v = d2 (C.x k0) v + η * lf2 l0 l1 v := fun v => by unfold lf2 d2; ring
  refine ⟨-C.x k0 1 + η * l0, C.x k0 0 + η * l1, ?_, fun i => ?_, fun k => ?_, fun j => ?_⟩
  · have := lx k0; unfold lf2 at this; linarith
  · rw [e]
    have h1 := hi i (mem_univ _)
    have h2 : η < d2 (C.a i) (C.x k0) / lf2 l0 l1 (C.a i) := by
      have := div_pos (d2_ax h i0 k0) (la i0); rw [hη]; linarith
    rw [lt_div_iff₀ (la i)] at h2
    have : d2 (C.x k0) (C.a i) = - d2 (C.a i) (C.x k0) := by unfold d2; ring
    linarith
  · rw [e]; have := mul_pos η0 (lx k); have := xx k; linarith
  · rw [e]; have := mul_pos η0 (lb j); have := d2_xb h k0 j; linarith

/-! ### the normal form -/
/-- coordinates `ℓ, d, v2, v3, v4` -/
def Nn (l0 l1 m0 m1 : ℝ) (v : E5) : Fin 5 → ℝ := ![lf2 l0 l1 v, lf2 m0 m1 v, v 2, v 3, v 4]

lemma dd_N (l0 l1 m0 m1 r s t : ℝ) (u v w : E5) : dd 2 (r • Nn l0 l1 m0 m1 u) (s • Nn l0 l1 m0 m1 v) (t • Nn l0 l1 m0 m1 w) =
      r * s * t * (l0 * m1 - l1 * m0) * (u 0 * (v 1 * w 2 - w 1 * v 2) - v 0 * (u 1 * w 2 - w 1 * u 2) + w 0 * (u 1 * v 2 - v 1 * u 2)) ∧
    dd 3 (r • Nn l0 l1 m0 m1 u) (s • Nn l0 l1 m0 m1 v) (t • Nn l0 l1 m0 m1 w) =
      r * s * t * (l0 * m1 - l1 * m0) * (u 0 * (v 1 * w 3 - w 1 * v 3) - v 0 * (u 1 * w 3 - w 1 * u 3) + w 0 * (u 1 * v 3 - v 1 * u 3)) := by
  constructor <;> simp only [dd, Nn, lf2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- the form with coefficients `v` in the new coordinates -/
noncomputable def bk2 (l0 l1 m0 m1 : ℝ) (v : Fin 5 → ℝ) : E5 →ₗ[ℝ] ℝ := frm ![v 0 * l0 + v 1 * m0, v 0 * l1 + v 1 * m1, v 2, v 3, v 4]
lemma bk_ap (l0 l1 m0 m1 : ℝ) (v : Fin 5 → ℝ) (u : E5) (r : ℝ) : dot v (r • Nn l0 l1 m0 m1 u) = r * bk2 l0 l1 m0 m1 v u := by
  show _ = r * dot _ _
  simp only [dot, Fin.sum_univ_five, Nn, lf2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- area and one minor -/
lemma gram_ge (u v : Fin 5 → ℝ) : (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ gram u v := by
  have : gram u v = (u 0 * v 1 - u 1 * v 0) ^ 2 + ((u 0 * v 2 - u 2 * v 0) ^ 2 + (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 0 * v 4 - u 4 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 +
      (u 1 * v 4 - u 4 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 + (u 2 * v 4 - u 4 * v 2) ^ 2 + (u 3 * v 4 - u 4 * v 3) ^ 2) := by
    simp only [gram, dot, Fin.sum_univ_five]; ring
  rw [this]; exact le_add_of_nonneg_right (by positivity)

/-- the matrix of the picture -/
noncomputable def pm (l0 l1 m0 m1 D η : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := !![l0, l1, 0, 0, 0; m0 / D, m1 / D, 0, 0, 0; 0, 0, η, 0, 0; 0, 0, 0, η, 0; 0, 0, 0, 0, η]
lemma pm_ap (l0 l1 m0 m1 D η : ℝ) (v : E5) : matE (pm l0 l1 m0 m1 D η) v 0 = lf2 l0 l1 v ∧ matE (pm l0 l1 m0 m1 D η) v 1 = lf2 m0 m1 v / D ∧ matE (pm l0 l1 m0 m1 D η) v 2 = η * v 2 ∧
    matE (pm l0 l1 m0 m1 D η) v 3 = η * v 3 ∧ matE (pm l0 l1 m0 m1 D η) v 4 = η * v 4 := by
  have : ∀ l, matE (pm l0 l1 m0 m1 D η) v l = (pm l0 l1 m0 m1 D η).mulVec v l := fun l => congrFun (matE_apply _ v) l
  simp only [this, Matrix.mulVec, dotProduct, Fin.sum_univ_five, lf2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show l0 * v 0 + l1 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 = _; ring
  · show m0 / D * v 0 + m1 / D * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 = _; ring
  · show 0 * v 0 + 0 * v 1 + η * v 2 + 0 * v 3 + 0 * v 4 = _; ring
  · show 0 * v 0 + 0 * v 1 + 0 * v 2 + η * v 3 + 0 * v 4 = _; ring
  · show 0 * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + η * v 4 = _; ring
lemma pm_inj {l0 l1 m0 m1 D η : ℝ} (J : l0 * m1 - l1 * m0 ≠ 0) (hD : D ≠ 0) (hη : η ≠ 0) : Function.Injective (matE (pm l0 l1 m0 m1 D η)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := pm_ap l0 l1 m0 m1 D η v
  rw [hv] at h0 h1 h2 h3 h4
  simp only [PiLp.zero_apply, lf2] at h0 h1 h2 h3 h4
  have h1 : m0 * v 0 + m1 * v 1 = 0 := by rcases div_eq_zero_iff.mp h1.symm with h | h; exacts [h, absurd h hD]
  have e0 : v 0 = 0 := by refine (mul_eq_zero.mp (?_ : (l0 * m1 - l1 * m0) * v 0 = 0)).resolve_left J; linear_combination -m1 * h0 - l1 * h1
  have e1 : v 1 = 0 := by refine (mul_eq_zero.mp (?_ : (l0 * m1 - l1 * m0) * v 1 = 0)).resolve_left J; linear_combination m0 * h0 + l0 * h1
  ext l
  fin_cases l
  · exact e0
  · exact e1
  · exact (mul_eq_zero.mp h2.symm).resolve_left hη
  · exact (mul_eq_zero.mp h3.symm).resolve_left hη
  · exact (mul_eq_zero.mp h4.symm).resolve_left hη

set_option maxHeartbeats 3000000 in
/-- **for members with `t + α` of one size there is a picture with wide angles** -/
lemma wide_of (i : ℕ) (i1 : 1 ≤ i) : ∃ s0 : ℝ, 0 < s0 ∧ s0 < 1 ∧ ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (l0 l1 m0 m1 D : ℝ), 0 < D → Pos l0 l1 C →
    0 < l0 * m1 - l1 * m0 → (∀ i, lf2 m0 m1 (C.a i) < 0) → (∀ k, 0 < lf2 m0 m1 (C.x k)) → (∀ j, 0 < lf2 m0 m1 (C.b j)) → ∀ S : Finset (A × B × X),
    (∀ m ∈ S, lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1) ≤ lf2 m0 m1 (C.b m.2.1) / lf2 l0 l1 (C.b m.2.1) - lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) ∧
      D ≤ i * (lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1)) ∧
      lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1) ≤ i * D) → ∃ g : E5 ≃ₗ[ℝ] E5, Wide (C.pic g) S s0 := by
  classical
  have ip : (1 : ℝ) ≤ i := by exact_mod_cast i1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + i + i ^ 2 := ⟨_, rfl⟩
  have q1 : (i : ℝ) + 1 ≤ q := by rw [hq]; nlinarith
  have q0 : 0 < q := by linarith
  obtain ⟨t, t0, t1, ht⟩ := gram_apart (s := 1 / q ^ 2) (by positivity)
  refine ⟨t, t0, t1, fun A B X _ _ _ C l0 l1 m0 m1 D hD hl J ha hx hb S hS => ?_⟩
  -- the last three coordinates are made small
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ y l, |C.pt y l| ≤ R * lf2 l0 l1 (C.pt y) := by
    refine ⟨1 + ∑ y, ∑ l, |C.pt y l| / lf2 l0 l1 (C.pt y), by have : ∀ y, 0 < lf2 l0 l1 (C.pt y) := hl; have := sum_nonneg fun y (_ : y ∈ univ) => sum_nonneg fun l (_ : l ∈ univ) => div_nonneg (abs_nonneg (C.pt y l)) (this y).le; linarith, fun y l => ?_⟩
    rw [← div_le_iff₀ (hl y)]
    have h0 : ∀ y l, 0 ≤ |C.pt y l| / lf2 l0 l1 (C.pt y) := fun y l => div_nonneg (abs_nonneg _) (hl y).le
    have h1 := single_le_sum (fun l _ => h0 y l) (mem_univ l)
    have h2 := single_le_sum (f := fun y => ∑ l, |C.pt y l| / lf2 l0 l1 (C.pt y)) (fun y _ => sum_nonneg fun l _ => h0 y l) (mem_univ y)
    simp only at h1 h2; linarith
  let T := matE (pm l0 l1 m0 m1 D (1 / R))
  have inj : Function.Injective T := pm_inj J.ne' hD.ne' (one_div_pos.mpr R0).ne'
  refine ⟨LinearEquiv.ofInjectiveEndo T inj, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS m hm
  have la := hl (.inl m.1); have lb := hl (.inr (.inl m.2.1)); have lx := hl (.inr (.inr m.2.2))
  have ra := hR (.inl m.1); have rb := hR (.inr (.inl m.2.1)); have rx := hR (.inr (.inr m.2.2))
  simp only [Vec.pt, Sum.elim_inl, Sum.elim_inr] at la lb lx ra rb rx
  have ha := ha m.1; have hb := hb m.2.1; have hx := hx m.2.2
  obtain ⟨u, hu⟩ : ∃ u, u = C.a m.1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = C.b m.2.1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = C.x m.2.2 := ⟨_, rfl⟩
  rw [← hu] at la ra ha h1 h2 h3; rw [← hv] at lb rb hb h1; rw [← hw] at lx rx hx h1 h2 h3
  obtain ⟨α, hα⟩ : ∃ α, α = - (lf2 m0 m1 u / lf2 l0 l1 u) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = lf2 m0 m1 w / lf2 l0 l1 w := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = lf2 m0 m1 v / lf2 l0 l1 v := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα, neg_pos]; exact div_neg_of_neg_of_pos ha la
  have τ0 : 0 < τ := by rw [hτ]; exact div_pos hx lx
  have β0 : 0 < β := by rw [hβ]; exact div_pos hb lb
  rw [← hτ, ← hβ] at h1; rw [← hτ] at h2 h3
  have h1 : τ + α ≤ β - τ := by rw [hα]; linarith
  have h2 : D ≤ i * (τ + α) := by rw [hα]; linarith
  have h3 : τ + α ≤ i * D := by rw [hα]; linarith
  have Dβ : 0 < D + β := by linarith
  -- the scaled vectors
  have sc : ∀ (z : E5) (r : ℝ), 0 < r → unit (r • T z) = unit (T z) := fun z r hr => unit_smul hr _
  have co : ∀ (z : E5) (r : ℝ), (r • T z) 0 = r * lf2 l0 l1 z ∧ (r • T z) 1 = r * (lf2 m0 m1 z / D) ∧ (r • T z) 2 = r * (1 / R * z 2) ∧ (r • T z) 3 = r * (1 / R * z 3) ∧ (r • T z) 4 = r * (1 / R * z 4) := fun z r => by
    obtain ⟨p0, p1, p2, p3, p4⟩ := pm_ap l0 l1 m0 m1 D (1 / R) z
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨congrArg _ p0, congrArg _ p1, congrArg _ p2, congrArg _ p3, congrArg _ p4⟩
  obtain ⟨ru, hru⟩ : ∃ r, r = 1 / lf2 l0 l1 u := ⟨_, rfl⟩
  obtain ⟨rw', hrw⟩ : ∃ r, r = 1 / lf2 l0 l1 w := ⟨_, rfl⟩
  obtain ⟨rv, hrv⟩ : ∃ r, r = D / (D + β) / lf2 l0 l1 v := ⟨_, rfl⟩
  have ru0 : 0 < ru := by rw [hru]; positivity
  have rw0 : 0 < rw' := by rw [hrw]; positivity
  have rv0 : 0 < rv := by rw [hrv]; positivity
  have small : ∀ (z : E5) (r : ℝ) l, 0 < r → r * lf2 l0 l1 z ≤ 1 → |z l| ≤ R * lf2 l0 l1 z → |r * (1 / R * z l)| ≤ q := fun z r l hr h h' => by
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (one_div_pos.mpr R0)]
    calc r * (1 / R * |z l|) ≤ r * (1 / R * (R * lf2 l0 l1 z)) := by gcongr
      _ = r * lf2 l0 l1 z := by field_simp
      _ ≤ q := by linarith
  have u0 : ru * lf2 l0 l1 u = 1 := by rw [hru]; field_simp
  have w0 : rw' * lf2 l0 l1 w = 1 := by rw [hrw]; field_simp
  have v0 : rv * lf2 l0 l1 v = D / (D + β) := by rw [hrv]; field_simp
  have u1 : ru * (lf2 m0 m1 u / D) = - α / D := by rw [hru, hα]; field_simp
  have w1 : rw' * (lf2 m0 m1 w / D) = τ / D := by rw [hrw, hτ]; field_simp
  have v1 : rv * (lf2 m0 m1 v / D) = β / (D + β) := by
    have : lf2 m0 m1 v = β * lf2 l0 l1 v := by rw [hβ]; field_simp
    rw [hrv, this]; field_simp
  have v0' : D / (D + β) ≤ 1 := by rw [div_le_one Dβ]; linarith
  have q2 : 1 / (1 / q ^ 2) = q ^ 2 := by rw [one_div_one_div]
  have qq : q ≤ q ^ 2 := by nlinarith
  have bu : ∀ l, |(ru • T u) l| ≤ 1 / (1 / q ^ 2) := fun l => by
    rw [q2]; refine le_trans ?_ qq
    obtain ⟨p0, p1, p2, p3, p4⟩ := co u ru
    fin_cases l
    · show |(ru • T u) 0| ≤ q; rw [p0, u0, abs_one]; linarith
    · show |(ru • T u) 1| ≤ q; rw [p1, u1, neg_div, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hD]; nlinarith
    · show |(ru • T u) 2| ≤ q; rw [p2]; exact small _ _ _ ru0 u0.le (ra 2)
    · show |(ru • T u) 3| ≤ q; rw [p3]; exact small _ _ _ ru0 u0.le (ra 3)
    · show |(ru • T u) 4| ≤ q; rw [p4]; exact small _ _ _ ru0 u0.le (ra 4)
  have bw : ∀ l, |(rw' • T w) l| ≤ 1 / (1 / q ^ 2) := fun l => by
    rw [q2]; refine le_trans ?_ qq
    obtain ⟨p0, p1, p2, p3, p4⟩ := co w rw'
    fin_cases l
    · show |(rw' • T w) 0| ≤ q; rw [p0, w0, abs_one]; linarith
    · show |(rw' • T w) 1| ≤ q; rw [p1, w1, abs_of_pos (by positivity), div_le_iff₀ hD]; nlinarith
    · show |(rw' • T w) 2| ≤ q; rw [p2]; exact small _ _ _ rw0 w0.le (rx 2)
    · show |(rw' • T w) 3| ≤ q; rw [p3]; exact small _ _ _ rw0 w0.le (rx 3)
    · show |(rw' • T w) 4| ≤ q; rw [p4]; exact small _ _ _ rw0 w0.le (rx 4)
  have bv : ∀ l, |(rv • T v) l| ≤ 1 / (1 / q ^ 2) := fun l => by
    rw [q2]; refine le_trans ?_ qq
    obtain ⟨p0, p1, p2, p3, p4⟩ := co v rv
    fin_cases l
    · show |(rv • T v) 0| ≤ q; rw [p0, v0, abs_of_pos (by positivity)]; linarith
    · show |(rv • T v) 1| ≤ q; rw [p1, v1, abs_of_pos (by positivity), div_le_iff₀ Dβ]; nlinarith
    · show |(rv • T v) 2| ≤ q; rw [p2]; exact small _ _ _ rv0 (v0.le.trans v0') (rb 2)
    · show |(rv • T v) 3| ≤ q; rw [p3]; exact small _ _ _ rv0 (v0.le.trans v0') (rb 3)
    · show |(rv • T v) 4| ≤ q; rw [p4]; exact small _ _ _ rv0 (v0.le.trans v0') (rb 4)
  -- the minors
  have key : 1 / q ≤ (β - τ) / (D + β) := by
    rw [div_le_div_iff₀ q0 Dβ, hq]
    have h4 : D ≤ i * (β - τ) := h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    have h5 : τ ≤ i * D := by linarith
    have h6 : (i : ℝ) * D ≤ i * (i * (β - τ)) := mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith
  have sqr : ∀ z : ℝ, 1 / q ≤ z → 1 / q ^ 2 ≤ z ^ 2 := fun z hz => by rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hz 2
  have g1 : 1 / q ^ 2 ≤ gram ((ru • T u : E5) : Fin 5 → ℝ) ((rv • T v : E5) : Fin 5 → ℝ) := by
    refine le_trans (sqr _ ?_) (gram_ge _ _)
    rw [(co u ru).1, (co u ru).2.1, (co v rv).1, (co v rv).2.1, u0, u1, v0, v1]
    refine key.trans ?_
    rw [show 1 * (β / (D + β)) - -α / D * (D / (D + β)) = (β + α) / (D + β) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) Dβ.le
  have g2 : 1 / q ^ 2 ≤ gram ((ru • T u : E5) : Fin 5 → ℝ) ((rw' • T w : E5) : Fin 5 → ℝ) := by
    refine le_trans (sqr _ ?_) (gram_ge _ _)
    rw [(co u ru).1, (co u ru).2.1, (co w rw').1, (co w rw').2.1, u0, u1, w0, w1]
    rw [show 1 * (τ / D) - -α / D * 1 = (τ + α) / D by ring, div_le_div_iff₀ q0 hD]
    nlinarith
  have g3 : 1 / q ^ 2 ≤ gram ((rv • T v : E5) : Fin 5 → ℝ) ((rw' • T w : E5) : Fin 5 → ℝ) := by
    refine le_trans (sqr ((β - τ) / (D + β)) key) (le_trans (le_of_eq ?_) (gram_ge _ _))
    rw [(co v rv).1, (co v rv).2.1, (co w rw').1, (co w rw').2.1, v0, v1, w0, w1]
    field_simp; ring
  have nz : ∀ (z : E5) (r : ℝ), 0 < r → 0 < lf2 l0 l1 z → r • T z ≠ 0 := fun z r hr hz e => by
    have := (co z r).1; rw [e] at this; have p := mul_pos hr hz; simp at this; rcases this with h | h <;> linarith
  have f1 := apart_unit (nz u ru ru0 la) (nz v rv rv0 lb) (ht _ _ bu bv g1)
  have f2 := apart_unit (nz u ru ru0 la) (nz w rw' rw0 lx) (ht _ _ bu bw g2)
  have f3 := apart_unit (nz v rv rv0 lb) (nz w rw' rw0 lx) (ht _ _ bv bw g3)
  rw [sc _ _ ru0, sc _ _ rv0] at f1; rw [sc _ _ ru0, sc _ _ rw0] at f2; rw [sc _ _ rv0, sc _ _ rw0] at f3
  rw [hu, hv] at f1; rw [hu, hw] at f2; rw [hv, hw] at f3
  exact ⟨f1, f2, f3⟩
end Shapes.Bend
