import Bend.Tri2
import Bend.Gen2

/-!
# P1099, section 8: four `b` and one `a` give the contradiction
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-! ### determinants of four vectors -/
noncomputable def d3 (a b c d e f g h i : K) : K := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
/-- determinant with the last column `u`, by cofactors -/
noncomputable def c1 (p q r : Fin 4 → K) : K := - d3 (p 1) (q 1) (r 1) (p 2) (q 2) (r 2) (p 3) (q 3) (r 3)
noncomputable def c2 (p q r : Fin 4 → K) : K := d3 (p 0) (q 0) (r 0) (p 2) (q 2) (r 2) (p 3) (q 3) (r 3)
noncomputable def c3 (p q r : Fin 4 → K) : K := - d3 (p 0) (q 0) (r 0) (p 1) (q 1) (r 1) (p 3) (q 3) (r 3)
noncomputable def c4 (p q r : Fin 4 → K) : K := d3 (p 0) (q 0) (r 0) (p 1) (q 1) (r 1) (p 2) (q 2) (r 2)
noncomputable def dt (p q r u : Fin 4 → K) : K := u 0 * c1 p q r + u 1 * c2 p q r + u 2 * c3 p q r + u 3 * c4 p q r

lemma dt_anti (p q r u : Fin 4 → K) : dt p q r u = - dt p q u r := by unfold dt c1 c2 c3 c4 d3; ring
lemma dt_sw (p q r u : Fin 4 → K) : dt p u r q = - dt p q r u := by unfold dt c1 c2 c3 c4 d3; ring
lemma dt_cy (p q r u : Fin 4 → K) : dt q u r p = dt p q r u := by unfold dt c1 c2 c3 c4 d3; ring

/-- the two relations -/
lemma rel1 {b1 b2 b3 b4 y1 y2 y3 y4 h1 h2 h3 h4 α ya ha : K} :
    let v1 : Fin 4 → K := ![b1, 1, y1, h1]; let v2 : Fin 4 → K := ![b2, 1, y2, h2]; let v3 : Fin 4 → K := ![b3, 1, y3, h3]; let v4 : Fin 4 → K := ![b4, 1, y4, h4]
    let w : Fin 4 → K := ![1, α, ya, ha]
    (1 - α * b1) * dt v2 v3 w v4 - (1 - α * b2) * dt v1 v3 w v4 + (1 - α * b3) * dt v1 v2 w v4 - (1 - α * b4) * dt v1 v2 w v3 = 0 := by
  intro v1 v2 v3 v4 w
  simp only [v1, v2, v3, v4, w, dt, c1, c2, c3, c4, d3, Matrix.cons_val]; ring
lemma rel2 {b1 b2 b3 b4 y1 y2 y3 y4 h1 h2 h3 h4 α ya ha : K} :
    let v1 : Fin 4 → K := ![b1, 1, y1, h1]; let v2 : Fin 4 → K := ![b2, 1, y2, h2]; let v3 : Fin 4 → K := ![b3, 1, y3, h3]; let v4 : Fin 4 → K := ![b4, 1, y4, h4]
    let w : Fin 4 → K := ![1, α, ya, ha]
    (y1 - ya * b1) * dt v2 v3 w v4 - (y2 - ya * b2) * dt v1 v3 w v4 + (y3 - ya * b3) * dt v1 v2 w v4 - (y4 - ya * b4) * dt v1 v2 w v3 = 0 := by
  intro v1 v2 v3 v4 w
  simp only [v1, v2, v3, v4, w, dt, c1, c2, c3, c4, d3, Matrix.cons_val]; ring

/-! ### measurability -/
section meas
variable {C B : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
def q1 (q : Pt fun n => C n × B n) : Pt C := mp (fun _ q => q.1) q
def q2 (q : Pt fun n => C n × B n) : Pt B := mp (fun _ q => q.2) q
lemma mq1 : Measurable (q1 (C := C) (B := B)) := meas_mp _
lemma mq2 : Measurable (q2 (C := C) (B := B)) := meas_mp _

/-- the points of one kind, with a parameter -/
def CS (w : Wt B) (MB : Set (Pt fun n => C n × B n)) (G : (Pt fun n => C n × B n) → K) (y : Pt B → K) : Set (Pt fun n => (C n × B n) × B n) :=
  {q | q1 q ∈ MB → pr (q1 (q1 q)) (q2 q) ∈ MB → Cl (loeb w) {b | pr (q1 (q1 q)) b ∈ MB} (fun b => G (pr (q1 (q1 q)) b)) y (q2 (q1 q)) (q2 q)}

lemma mCS (w : Wt B) {MB : Set (Pt fun n => C n × B n)} (hM : MeasurableSet MB) {G : (Pt fun n => C n × B n) → K} (hG : Int G) {y : Pt B → K} (hy : Int y) : MeasurableSet (CS w MB G y) := by
  let φ : ∀ n, (C n × B n) × B n → C n × B n := fun n q => (q.1.1, q.2)
  let KS : Set (Pt fun n => C n × B n) := {p | loeb w (pr p ⁻¹' (mp φ ⁻¹' MB ∩ {q | ap (G (mp φ q)) (G (q1 q))})) ≠ 0}
  have mK : MeasurableSet KS := mne w ((meas_mp φ hM).inter (meas_ap (hG.comp φ) (hG.comp (fun n (q : (C n × B n) × B n) => q.1))))
  have e : ∀ c u, pr c u ∈ KS ↔ Kap (loeb w) {b | pr c b ∈ MB} (fun b => G (pr c b)) u := fun c u => Iff.rfl
  have i1 : Int fun q : Pt (fun n => (C n × B n) × B n) => G (q1 q) := hG.comp (fun n (q : (C n × B n) × B n) => q.1)
  have i2 : Int fun q : Pt (fun n => (C n × B n) × B n) => G (mp φ q) := hG.comp φ
  have i3 : Int fun q : Pt (fun n => (C n × B n) × B n) => y (q2 (q1 q)) := hy.comp (fun n (q : (C n × B n) × B n) => q.1.2)
  have i4 : Int fun q : Pt (fun n => (C n × B n) × B n) => y (q2 q) := hy.comp (fun n (q : (C n × B n) × B n) => q.2)
  have k1 := (mq1 (C := fun n => C n × B n) (B := B)) mK
  have k2 := (meas_mp φ) mK
  have a1 := meas_ap i1 i2
  have a2 := meas_ap (i1.div i3) (i2.div i4)
  exact ((mq1 (C := fun n => C n × B n) (B := B)) hM).imp (((meas_mp φ) hM).imp ((k1.imp (k2.imp a1)).inter (k1.compl.imp (k2.compl.imp a2))))
end meas

/-! ### the argument with three `a` -/
section anti
variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]

lemma ap_neg_self {x : K} (h : ap x (-x)) : False := by
  have h1 : s (-x) < s (x + x) := by have : s (-x) < s (x - -x) := h; rwa [sub_neg_eq_add] at this
  have h2 : s (x + x) ≤ s x := by
    refine s_le_of_abs ?_
    rw [← two_mul, abs_mul, abs_two]; linarith [abs_nonneg x]
  rw [s_neg] at h1; exact absurd h1 (not_lt.mpr h2)

theorem anti3 (w : Wt A) {W : Set (Pt A)} (mW : MeasurableSet W) {φ : (Pt fun n => A n × A n) → K} (hφ : Int φ) (an : ∀ a b, φ (pr a b) = - φ (pr b a)) :
    loeb w (W ∩ {a0 | ∀ᵐ a ∂(loeb w), ∀ᵐ a' ∂(loeb w), a ∈ W → a' ∈ W → ap (φ (pr a0 a)) (φ (pr a0 a'))}) = 0 := by
  let P3 : ℕ → Type := fun n => (A n × A n) × A n
  let ψ : ∀ n, P3 n → A n × A n := fun n q => (q.1.1, q.2)
  let E3 : Set (Pt P3) := {q | q2 (q1 q) ∈ W → q2 q ∈ W → ap (φ (q1 q)) (φ (mp ψ q))}
  have mE3 : MeasurableSet E3 := ((meas_mp (fun n (q : P3 n) => q.1.2)) mW).imp ((mq2 mW).imp (meas_ap (hφ.comp (fun n (q : P3 n) => q.1)) (hφ.comp ψ)))
  let Z : Set (Pt A) := W ∩ {a0 | ∀ᵐ a ∂(loeb w), pr a0 a ∈ {p : Pt fun n => A n × A n | ∀ᵐ a' ∂(loeb w), pr p a' ∈ E3}}
  have mZ : MeasurableSet Z := mW.inter (mae w (mae w mE3))
  change loeb w Z = 0
  by_contra h0
  let F : Set (Pt P3) := {q | q1 (q1 q) ∈ Z → q ∈ E3}
  have mF : MeasurableSet F := ((meas_mp (fun n (q : P3 n) => q.1.1)) mZ).imp mE3
  have F0 : loeb (prW (prW w w) w) Fᶜ = 0 := by
    refine (ae_pr _ _ mF).mp ?_
    have mF2 : MeasurableSet {p : Pt fun n => A n × A n | ∀ᵐ a' ∂(loeb w), pr p a' ∈ F} := mae w mF
    refine (ae_pr _ _ mF2).mp (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Z
    · filter_upwards [ha.2] with b hb; filter_upwards [hb] with c hc _ using hc
    · exact ae_of_all _ fun b => ae_of_all _ fun c h => absurd h ha
  let e1 : ∀ n, P3 n ≃ P3 n := fun n => ⟨fun q => ((q.1.2, q.1.1), q.2), fun q => ((q.1.2, q.1.1), q.2), fun q => rfl, fun q => rfl⟩
  let e2 : ∀ n, P3 n ≃ P3 n := fun n => ⟨fun q => ((q.2, q.1.1), q.1.2), fun q => ((q.1.2, q.2), q.1.1), fun q => rfl, fun q => rfl⟩
  have F1 := perm_null (prW (prW w w) w) (prW (prW w w) w) e1 (fun n c => by simp only [prW, e1, Equiv.coe_fn_mk]; ring) F0
  have F2 := perm_null (prW (prW w w) w) (prW (prW w w) w) e2 (fun n c => by simp only [prW, e2, Equiv.coe_fn_mk]; ring) F0
  -- three points of `Z`
  have mT : MeasurableSet {q : Pt P3 | (q1 (q1 q) ∈ Z ∧ q2 (q1 q) ∈ Z) ∧ q2 q ∈ Z} := ((meas_mp (fun n (q : P3 n) => q.1.1) mZ).inter (meas_mp (fun n (q : P3 n) => q.1.2) mZ)).inter (mq2 mZ)
  have mT2 : MeasurableSet {q : Pt (fun n => A n × A n) | q1 q ∈ Z ∧ q2 q ∈ Z} := (mq1 mZ).inter (mq2 mZ)
  have T0 : loeb (prW (prW w w) w) {q : Pt P3 | (q1 (q1 q) ∈ Z ∧ q2 (q1 q) ∈ Z) ∧ q2 q ∈ Z} ≠ 0 :=
    Two.prod_ne (prW w w) w (S := {q : Pt (fun n => A n × A n) | q1 q ∈ Z ∧ q2 q ∈ Z}) (T := Z) (Two.prod_ne w w h0 h0 mT2 fun a ha b hb => ⟨ha, hb⟩) h0 mT fun a ha b hb => ⟨ha, hb⟩
  refine T0 (null_ae ((measure_eq_zero_iff_ae_notMem.mp F0).and ((measure_eq_zero_iff_ae_notMem.mp F1).and (measure_eq_zero_iff_ae_notMem.mp F2))) fun q hq ⟨g1, g2, g3⟩ => ?_)
  obtain ⟨⟨z1, z2⟩, z3⟩ := hq
  have g1 : q ∈ F := not_not.mp g1
  have g2 : mp (fun n => e1 n) q ∈ F := not_not.mp g2
  have g3 : mp (fun n => e2 n) q ∈ F := not_not.mp g3
  have p1 : ap (φ (pr (q1 (q1 q)) (q2 (q1 q)))) (φ (pr (q1 (q1 q)) (q2 q))) := g1 z1 z2.1 z3.1
  have p2 : ap (φ (pr (q2 (q1 q)) (q1 (q1 q)))) (φ (pr (q2 (q1 q)) (q2 q))) := g2 z2 z1.1 z3.1
  have p3 : ap (φ (pr (q2 q) (q1 (q1 q)))) (φ (pr (q2 q) (q2 (q1 q)))) := g3 z3 z1.1 z2.1
  rw [an (q2 (q1 q)) (q1 (q1 q))] at p2
  rw [an (q2 q) (q1 (q1 q)), an (q2 q) (q2 (q1 q))] at p3
  have p3' := p3.neg; rw [neg_neg, neg_neg] at p3'
  exact ap_neg_self ((p1.trans p3').trans p2.symm)
end anti
end Shapes.Loeb
