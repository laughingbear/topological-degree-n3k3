import Bend.End2

/-!
# P1099, section 8: the end for one triangle
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

section un
variable {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
lemma un (w : Wt A) (w' : Wt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) (h : loeb (prW w w') Eᶜ = 0) :
    MeasurableSet {a : Pt A | ∀ᵐ b ∂(loeb w'), pr a b ∈ E} ∧ loeb w {a : Pt A | ∀ᵐ b ∂(loeb w'), pr a b ∈ E}ᶜ = 0 := ⟨mae w' hE, (ae_pr w w' hE).mpr h⟩
end un

/-- a number near `1` -/
lemma near_one {z : K} (h : s (1 : K) < s z) : ap (1 - z) 1 := by rw [sub_eq_add_neg]; exact ap_of_lt (by rwa [s_neg])

namespace Two
variable (Y : Two) (y h : Fin 5 → K)

/-- the four numbers of a point -/
noncomputable def vA (a : Pt Y.A) : Fin 4 → K := ![1, Y.a2 a, Y.fa y a, Y.fa h a]
noncomputable def vB (b : Pt Y.B) : Fin 4 → K := ![Y.b1 b, 1, Y.fb y b, Y.fb h b]
/-- the form that vanishes at `b`, `b'`, `a0` -/
noncomputable def LT (b b' : Pt Y.B) (a0 : Pt Y.A) : Fin 5 → K :=
  0 + c1 (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) • Y.z1 + c2 (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) • Y.z2 +
    c3 (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) • y + c4 (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) • h
lemma fa_LT (b b' a0 a) : Y.fa (Y.LT y h b b' a0) a = dt (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) (Y.vA y h a) := by
  unfold LT; rw [Y.la, Y.la, Y.la, Y.la, fa0, Y.a1]; simp only [dt, vA, a2, Matrix.cons_val]; ring
lemma fb_LT (b b' a0 u) : Y.fb (Y.LT y h b b' a0) u = dt (Y.vB y h b) (Y.vB y h b') (Y.vA y h a0) (Y.vB y h u) := by
  unfold LT; rw [Y.lb, Y.lb, Y.lb, Y.lb, fb0, Y.b2]; simp only [dt, vB, b1, Matrix.cons_val]; ring

/-- a function of a point given by four internal functions -/
def I4 {P : ℕ → Type} (f : Pt P → Fin 4 → K) : Prop := ∀ i, Int fun p => f p i
variable {Y y h} in
lemma i4B {P : ℕ → Type} (φ : ∀ n, P n → Y.B n) : I4 fun p : Pt P => Y.vB y h (mp φ p) := fun i => by
  fin_cases i
  exacts [(Y.ib Y.z1).comp φ, Int.const 1, (Y.ib y).comp φ, (Y.ib h).comp φ]
variable {Y y h} in
lemma i4A {P : ℕ → Type} (φ : ∀ n, P n → Y.A n) : I4 fun p : Pt P => Y.vA y h (mp φ p) := fun i => by
  fin_cases i
  exacts [Int.const 1, (Y.ia Y.z2).comp φ, (Y.ia y).comp φ, (Y.ia h).comp φ]
lemma i4d {P : ℕ → Type} {p q r u : Pt P → Fin 4 → K} (hp : I4 p) (hq : I4 q) (hr : I4 r) (hu : I4 u) : Int fun z => dt (p z) (q z) (r z) (u z) := by
  have d : ∀ {a b c d e f g h i : Pt P → K}, Int a → Int b → Int c → Int d → Int e → Int f → Int g → Int h → Int i → Int fun z => d3 (a z) (b z) (c z) (d z) (e z) (f z) (g z) (h z) (i z) :=
    fun ha hb hc hd he hf hg hh hi => ((ha.mul ((he.mul hi).sub (hf.mul hh))).sub (hb.mul ((hd.mul hi).sub (hf.mul hg)))).add (hc.mul ((hd.mul hh).sub (he.mul hg)))
  exact (((((hu 0).mul (d (hp 1) (hq 1) (hr 1) (hp 2) (hq 2) (hr 2) (hp 3) (hq 3) (hr 3)).neg)).add ((hu 1).mul (d (hp 0) (hq 0) (hr 0) (hp 2) (hq 2) (hr 2) (hp 3) (hq 3) (hr 3)))).add
    ((hu 2).mul (d (hp 0) (hq 0) (hr 0) (hp 1) (hq 1) (hr 1) (hp 3) (hq 3) (hr 3)).neg)).add ((hu 3).mul (d (hp 0) (hq 0) (hr 0) (hp 1) (hq 1) (hr 1) (hp 2) (hq 2) (hr 2)))

/-- the two kinds of behaviour of a form, for given parts of the `a` and of the `b` -/
def Al (WA : Set (Pt Y.A)) (b b' : Pt Y.B) (a0 : Pt Y.A) : Prop := ∀ᵐ a ∂Y.mA, ∀ᵐ a' ∂Y.mA, a ∈ WA → a' ∈ WA → ap (Y.fa (Y.LT y h b b' a0) a) (Y.fa (Y.LT y h b b' a0) a')
def Bl (WB : Set (Pt Y.B)) (b b' : Pt Y.B) (a0 : Pt Y.A) : Prop := ∀ᵐ u ∂Y.mB, ∀ᵐ u' ∂Y.mB, u ∈ WB → u' ∈ WB → Cl Y.mB WB (Y.fb (Y.LT y h b b' a0)) (Y.fb y) u u'

variable {Y y h}

/-- four points `b` and one `a` -/
lemma four_pts {WB : Set (Pt Y.B)} {τ ε lam : K} (te : s (1 : K) < s (τ * ε)) {a0 : Pt Y.A} (ha : |Y.a2 a0| ≤ τ) (hya : s lam ≤ s (Y.fa y a0))
    (hq : ∀ b ∈ WB, |Y.b1 b| ≤ ε) (hyB : ∀ b ∈ WB, s (Y.fb y b) < s (ε * lam)) {u : ℕ → Pt Y.B} (hu : ∀ i, u i ∈ WB)
    (H : ∀ i j k l, i < j → j < k → k < l → s (Y.fb y (u i)) ≠ s (Y.fb y (u j)) ∧ Cl Y.mB WB (Y.fb (Y.LT y h (u i) (u j) a0)) (Y.fb y) (u k) (u l) ∧
      Cl Y.mB WB (Y.fb (Y.LT y h (u i) (u l) a0)) (Y.fb y) (u j) (u k) ∧ Cl Y.mB WB (Y.fb (Y.LT y h (u k) (u l) a0)) (Y.fb y) (u i) (u j)) : False := by
  classical
  let κ : ℕ → ℕ → ℕ → Bool := fun i j k => decide (Kap Y.mB WB (Y.fb (Y.LT y h (u i) (u j) a0)) (u k))
  let le : ℕ → ℕ → Bool := fun i j => decide (s (Y.fb y (u i)) < s (Y.fb y (u j)))
  obtain ⟨i, j, k, l, hij, hjk, hkl, r1, r2, r3⟩ := ramsey fun i j k => (κ i j k, κ i k j, κ j k i, le i j, le j k)
  simp only [Prod.mk.injEq] at r1 r2 r3
  obtain ⟨n1, C1, C2, C3⟩ := H i j k l hij hjk hkl
  have ne : ∀ {i j}, i < j → s (Y.fb y (u i)) ≠ s (Y.fb y (u j)) := fun {i j} h => (H i j (j + 1) (j + 2) h (by omega) (by omega)).1
  -- the values
  have eb : ∀ b, Y.vB y h b = ![Y.b1 b, 1, Y.fb y b, Y.fb h b] := fun b => rfl
  have ea : Y.vA y h a0 = ![1, Y.a2 a0, Y.fa y a0, Y.fa h a0] := rfl
  set v := fun i => Y.vB y h (u i) with hv
  set w := Y.vA y h a0 with hw
  let ρ : ℕ → K := fun i => 1 - Y.a2 a0 * Y.b1 (u i)
  let t : ℕ → K := fun i => (Y.fb y (u i) - Y.fa y a0 * Y.b1 (u i)) / ρ i
  have ρ1 : ∀ i, ap (ρ i) 1 := fun i => near_one (te.trans_le (s_le_of_abs (by
    rw [abs_mul, abs_mul]; exact mul_le_mul (ha.trans (le_abs_self _)) ((hq _ (hu i)).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))))
  have ρ0 : ∀ i, ρ i ≠ 0 := fun i => (ρ1 i).ne'
  have yn : ∀ i, Y.fb y (u i) ≠ 0 := fun i => ntop (hyB _ (hu i))
  have t1 : ∀ i, ap (t i) (Y.fb y (u i)) := fun i => by
    have h1 : ap (Y.fb y (u i) - Y.fa y a0 * Y.b1 (u i)) (Y.fb y (u i)) := by
      rw [sub_eq_add_neg]
      refine ap_of_lt ?_
      rw [s_neg]
      refine (hyB _ (hu i)).trans_le ?_
      calc s (ε * lam) ≤ s (ε * Y.fa y a0) := by rw [s_mul, s_mul ε]; exact add_le_add_right hya _
        _ ≤ _ := by rw [mul_comm ε]; exact s_le_of_abs (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left ((hq _ (hu i)).trans (le_abs_self _)) (abs_nonneg _))
    have := h1.div (ρ1 i); rwa [div_one] at this
  have ts : ∀ i, s (t i) = s (Y.fb y (u i)) := fun i => (t1 i).size
  let a := ρ l * dt (v i) (v j) w (v k); let b := ρ k * dt (v i) (v j) w (v l); let c := ρ j * dt (v i) (v k) w (v l); let d := ρ i * dt (v j) (v k) w (v l)
  have R1 : d - c + b - a = 0 := rel1
  have R2 : t i * d - t j * c + t k * b - t l * a = 0 := by
    have e : ∀ i z, t i * (ρ i * z) = (Y.fb y (u i) - Y.fa y a0 * Y.b1 (u i)) * z := fun i z => by simp only [t]; rw [← mul_assoc, div_mul_cancel₀ _ (ρ0 i)]
    simp only [a, b, c, d, e]; exact rel2
  -- the values of the three forms
  have f1 : ∀ m, Y.fb (Y.LT y h (u i) (u j) a0) (u m) = dt (v i) (v j) w (v m) := fun m => Y.fb_LT y h _ _ _ _
  have g1 : Y.fb (Y.LT y h (u i) (u l) a0) (u j) = - dt (v i) (v j) w (v l) := by rw [Y.fb_LT]; exact dt_sw _ _ _ _
  have g2 : Y.fb (Y.LT y h (u i) (u l) a0) (u k) = - dt (v i) (v k) w (v l) := by rw [Y.fb_LT]; exact dt_sw _ _ _ _
  have k1 : Y.fb (Y.LT y h (u k) (u l) a0) (u i) = dt (v i) (v k) w (v l) := by rw [Y.fb_LT]; exact dt_cy _ _ _ _
  have k2 : Y.fb (Y.LT y h (u k) (u l) a0) (u j) = dt (v j) (v k) w (v l) := by rw [Y.fb_LT]; exact dt_cy _ _ _ _
  -- from the kinds to the form of `four`
  have con : ∀ {p q : K} {m n : ℕ}, ap p q → ap (ρ m * p) (ρ n * q) := fun h => ((ρ1 _).trans (ρ1 _).symm).mul h
  have lin : ∀ {p q : K} {m n m' n' : ℕ}, ap (p / Y.fb y (u m')) (q / Y.fb y (u n')) → ap (ρ m * p / t m') (ρ n * q / t n') := fun {p q m n m' n'} h => by
    have h1 := (((ρ1 m).trans (ρ1 n).symm).mul h).mul (((t1 m').inv.trans (ap.rfl' (inv_ne_zero (yn m')))).symm.mul (ap.rfl' (one_ne_zero (α := K))))
    have e1 := (t1 m').symm.div (t1 m').symm
    have a1 : ap (ρ m * p / t m') (ρ m * p / Y.fb y (u m')) := by
      have p0 : ρ m * p ≠ 0 := mul_ne_zero (ρ0 m) fun e => h.ne' (by rw [e, zero_div])
      exact (ap.rfl' p0).div (t1 m')
    have a2 : ap (ρ n * q / t n') (ρ n * q / Y.fb y (u n')) := by
      have p0 : ρ n * q ≠ 0 := mul_ne_zero (ρ0 n) fun e => h.ne (by rw [e, zero_div])
      exact (ap.rfl' p0).div (t1 n')
    have a3 : ap (ρ m * p / Y.fb y (u m')) (ρ n * q / Y.fb y (u n')) := by rw [mul_div_assoc, mul_div_assoc]; exact con h
    exact a1.trans (a3.trans a2.symm)
  let e1 : Bool := !κ i j k; let e2 : Bool := !κ i l j; let e3 : Bool := !κ k l i
  have H3 : if e1 then ap (b / t l) (a / t k) else ap b a := by
    have q1 : κ i j l = κ i j k := r1.1.symm
    by_cases hk : κ i j k = true
    · have : e1 = false := by simp only [e1, hk]; rfl
      rw [this]; simp only [Bool.false_eq_true, if_false]
      have := C1.1 (of_decide_eq_true hk) (of_decide_eq_true (q1.trans hk))
      rw [f1, f1] at this; exact con this.symm
    · have : e1 = true := by simp only [e1, Bool.eq_false_iff.mpr hk]; rfl
      rw [this]; simp only [if_true]
      have := C1.2 (fun h => hk (decide_eq_true h)) (fun h => hk (q1.symm.trans (decide_eq_true h)))
      rw [f1, f1] at this; exact lin this.symm
  have H2 : if e2 then ap (c / t k) (b / t j) else ap c b := by
    have q1 : κ i l j = κ i l k := r2.2.1
    by_cases hk : κ i l j = true
    · have : e2 = false := by simp only [e2, hk]; rfl
      rw [this]; simp only [Bool.false_eq_true, if_false]
      have := C2.1 (of_decide_eq_true hk) (of_decide_eq_true (q1.symm.trans hk))
      rw [g1, g2] at this; have := this.neg; rw [neg_neg, neg_neg] at this; exact con this.symm
    · have : e2 = true := by simp only [e2, Bool.eq_false_iff.mpr hk]; rfl
      rw [this]; simp only [if_true]
      have := C2.2 (fun h => hk (decide_eq_true h)) (fun h => hk (q1.trans (decide_eq_true h)))
      rw [g1, g2, neg_div, neg_div] at this; have := this.neg; rw [neg_neg, neg_neg] at this; exact lin this.symm
  have H1 : if e3 then ap (d / t j) (c / t i) else ap d c := by
    have q1 : κ k l i = κ k l j := r3.2.2.1
    by_cases hk : κ k l i = true
    · have : e3 = false := by simp only [e3, hk]; rfl
      rw [this]; simp only [Bool.false_eq_true, if_false]
      have := C3.1 (of_decide_eq_true hk) (of_decide_eq_true (q1.symm.trans hk))
      rw [k1, k2] at this; exact con this.symm
    · have : e3 = true := by simp only [e3, Bool.eq_false_iff.mpr hk]; rfl
      rw [this]; simp only [if_true]
      have := C3.2 (fun h => hk (decide_eq_true h)) (fun h => hk (q1.trans (decide_eq_true h)))
      rw [k1, k2] at this; exact lin this.symm
  have a0' : a ≠ 0 := by
    revert H3; split_ifs
    · exact fun h e => h.ne (by rw [e, zero_div])
    · exact fun h => h.ne
  have d0 : d ≠ 0 := by
    revert H1; split_ifs
    · exact fun h e => h.ne' (by rw [e, zero_div])
    · exact fun h => h.ne'
  refine four e3 e2 e1 (t1 i).ne' (t1 l).ne' a0' d0 R1 R2 H3 H2 H1 ?_
  simp only [ts]
  have o1 : le i j = le j k := r2.2.2.2.1.trans r3.2.2.2.1
  have o2 : le j k = le k l := r1.2.2.2.2.trans r2.2.2.2.2
  by_cases hl : le i j = true
  · exact Or.inr ⟨of_decide_eq_true hl, of_decide_eq_true (o1.symm.trans hl), of_decide_eq_true ((o1.trans o2).symm.trans hl)⟩
  · have no : ∀ {p q}, p < q → ¬ le p q = true → s (Y.fb y (u q)) < s (Y.fb y (u p)) := fun hpq h1 => lt_of_le_of_ne (not_lt.mp fun h2 => h1 (decide_eq_true h2)) (ne hpq).symm
    exact Or.inl ⟨no hij hl, no hjk fun h1 => hl (o1.trans h1), no hkl fun h1 => hl ((o1.trans o2).trans h1)⟩

/-- **no triangle** for which the two kinds of behaviour hold -/
theorem fin {WA : Set (Pt Y.A)} {WB : Set (Pt Y.B)} (mA' : MeasurableSet WA) (mB' : MeasurableSet WB) (A0 : Y.mA WA ≠ 0) (B0 : Y.mB WB ≠ 0) {τ ε lam : K} (te : s (1 : K) < s (τ * ε))
    (hp : ∀ a ∈ WA, |Y.a2 a| ≤ τ) (hyA : ∀ a ∈ WA, s lam ≤ s (Y.fa y a)) (hq : ∀ b ∈ WB, |Y.b1 b| ≤ ε) (hyB : ∀ b ∈ WB, s (Y.fb y b) < s (ε * lam))
    (hn : ∀ b ∈ WB, Y.mB (WB ∩ {b' | s (Y.fb y b') = s (Y.fb y b)}) = 0)
    (H : ∀ᵐ T ∂loeb (prW (prW (uni Y.Z Y.cB) (uni Y.Z Y.cB)) (uni Y.Z Y.cA)), Y.Al y h WA (q1 (q1 T)) (q2 (q1 T)) (q2 T) ∨ Y.Bl y h WB (q1 (q1 T)) (q2 (q1 T)) (q2 T)) : False := by
  classical
  set uA := uni Y.Z Y.cA; set uB := uni Y.Z Y.cB
  let C : ℕ → Type := fun n => (Y.B n × Y.B n) × Y.A n
  let P : ℕ → Type := fun n => (C n × Y.B n) × Y.B n
  let G : (Pt fun n => C n × Y.B n) → K := fun q => dt (Y.vB y h (q1 (q1 (q1 q)))) (Y.vB y h (q2 (q1 (q1 q)))) (Y.vA y h (q2 (q1 q))) (Y.vB y h (q2 q))
  have iG : Int G := i4d (i4B (fun n (q : C n × Y.B n) => q.1.1.1)) (i4B (fun n (q : C n × Y.B n) => q.1.1.2)) (i4A (fun n (q : C n × Y.B n) => q.1.2)) (i4B (fun n (q : C n × Y.B n) => q.2))
  let MB : Set (Pt fun n => C n × Y.B n) := {q | q2 q ∈ WB}
  have mMB : MeasurableSet MB := mq2 mB'
  -- the first kind is null
  let AS : Set (Pt C) := {T | q2 T ∈ WA ∧ Y.Al y h WA (q1 (q1 T)) (q2 (q1 T)) (q2 T)}
  have mAS : MeasurableSet AS := by
    let E3 : Set (Pt fun n => (C n × Y.A n) × Y.A n) := {q | q2 (q1 q) ∈ WA → q2 q ∈ WA → ap (dt (Y.vB y h (q1 (q1 (q1 (q1 q))))) (Y.vB y h (q2 (q1 (q1 (q1 q))))) (Y.vA y h (q2 (q1 (q1 q)))) (Y.vA y h (q2 (q1 q))))
      (dt (Y.vB y h (q1 (q1 (q1 (q1 q))))) (Y.vB y h (q2 (q1 (q1 (q1 q))))) (Y.vA y h (q2 (q1 (q1 q)))) (Y.vA y h (q2 q)))}
    have mE3 : MeasurableSet E3 := (meas_mp (fun n (q : (C n × Y.A n) × Y.A n) => q.1.2) mA').imp ((mq2 mA').imp (meas_ap
      (i4d (i4B (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.1.1)) (i4B (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.1.2)) (i4A (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.2)) (i4A (fun n (q : (C n × Y.A n) × Y.A n) => q.1.2)))
      (i4d (i4B (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.1.1)) (i4B (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.1.2)) (i4A (fun n (q : (C n × Y.A n) × Y.A n) => q.1.1.2)) (i4A (fun n (q : (C n × Y.A n) × Y.A n) => q.2)))))
    have e : AS = {T | q2 T ∈ WA} ∩ {T | ∀ᵐ a ∂(loeb uA), pr T a ∈ {p : Pt fun n => C n × Y.A n | ∀ᵐ a' ∂(loeb uA), pr p a' ∈ E3}} := by
      ext T; simp only [AS, Al, fa_LT]; rfl
    rw [e]; exact (mq2 mA').inter (mae uA (mae uA mE3))
  have AS0 : loeb (prW (prW uB uB) uA) AS = 0 := by
    refine ((sl1 _ _).null mAS).mpr (ae_of_all _ fun p => ?_)
    rw [sl1_at _ _ p mAS]
    let φ : (Pt fun n => Y.A n × Y.A n) → K := fun q => dt (Y.vB y h (q1 p)) (Y.vB y h (q2 p)) (Y.vA y h (q1 q)) (Y.vA y h (q2 q))
    have cst : ∀ v : Fin 4 → K, I4 fun _ : Pt (fun n => Y.A n × Y.A n) => v := fun v i => Int.const _
    have := anti3 uA mA' (φ := φ) (i4d (cst _) (cst _) (i4A (fun n (q : Y.A n × Y.A n) => q.1)) (i4A (fun n (q : Y.A n × Y.A n) => q.2))) (fun a b => dt_anti _ _ _ _)
    refine measure_mono_null (t := WA ∩ {a0 | ∀ᵐ a ∂(loeb uA), ∀ᵐ a' ∂(loeb uA), a ∈ WA → a' ∈ WA → ap (φ (pr a0 a)) (φ (pr a0 a'))}) (fun a0 ha0 => ⟨ha0.1, ?_⟩) this
    have h2 : Y.Al y h WA (q1 p) (q2 p) a0 := ha0.2
    simp only [Al, fa_LT] at h2; exact h2
  -- the second kind holds almost always
  let E : Set (Pt P) := {q | q1 (q1 (q1 (q1 q))) ∈ WB → q2 (q1 (q1 (q1 q))) ∈ WB → q2 (q1 (q1 q)) ∈ WA → q ∈ CS uB MB G (Y.fb y)}
  have mE : MeasurableSet E := (meas_mp (fun n (q : P n) => q.1.1.1.1) mB').imp ((meas_mp (fun n (q : P n) => q.1.1.1.2) mB').imp ((meas_mp (fun n (q : P n) => q.1.1.2) mA').imp (mCS uB mMB iG (Y.ib y))))
  have E0 : loeb (prW (prW (prW (prW uB uB) uA) uB) uB) Eᶜ = 0 := by
    refine (ae_pr _ _ mE).mp ?_
    refine (ae_pr _ _ (mae uB mE)).mp ?_
    filter_upwards [H, measure_eq_zero_iff_ae_notMem.mp AS0] with T h1 h2
    by_cases hT : q1 (q1 T) ∈ WB ∧ q2 (q1 T) ∈ WB ∧ q2 T ∈ WA
    · have h3 := h1.resolve_left fun h4 => h2 ⟨hT.2.2, h4⟩
      filter_upwards [h3] with u h4; filter_upwards [h4] with u' h5 _ _ _ g1 g2
      have := h5 g1 g2
      have e : (fun b => G (pr T b)) = Y.fb (Y.LT y h (q1 (q1 T)) (q2 (q1 T)) (q2 T)) := funext fun b => (Y.fb_LT y h _ _ _ _).symm
      show Cl (loeb uB) WB (fun b => G (pr T b)) (Y.fb y) u u'
      rw [e]; exact this
    · exact ae_of_all _ fun u => ae_of_all _ fun u' g1 g2 g3 => absurd ⟨g1, g2, g3⟩ hT
  -- five points in the order `a0, i, j, k, l`
  let D : ℕ → Type := fun n => (((Y.A n × Y.B n) × Y.B n) × Y.B n) × Y.B n
  let e1 : ∀ n, D n ≃ P n := fun n => ⟨fun q => ((((q.1.1.1.2, q.1.1.2), q.1.1.1.1), q.1.2), q.2), fun q => ((((q.1.1.2, q.1.1.1.1), q.1.1.1.2), q.1.2), q.2), fun q => rfl, fun q => rfl⟩
  let e2 : ∀ n, D n ≃ P n := fun n => ⟨fun q => ((((q.1.1.1.2, q.2), q.1.1.1.1), q.1.1.2), q.1.2), fun q => ((((q.1.1.2, q.1.1.1.1), q.1.2), q.2), q.1.1.1.2), fun q => rfl, fun q => rfl⟩
  let e3 : ∀ n, D n ≃ P n := fun n => ⟨fun q => ((((q.1.2, q.2), q.1.1.1.1), q.1.1.1.2), q.1.1.2), fun q => ((((q.1.1.2, q.1.2), q.2), q.1.1.1.1), q.1.1.1.2), fun q => rfl, fun q => rfl⟩
  have F1 := perm_null (prW (prW (prW (prW uA uB) uB) uB) uB) (prW (prW (prW (prW uB uB) uA) uB) uB) e1 (fun n c => by simp only [prW, e1, Equiv.coe_fn_mk]; ring) E0
  have F2 := perm_null (prW (prW (prW (prW uA uB) uB) uB) uB) (prW (prW (prW (prW uB uB) uA) uB) uB) e2 (fun n c => by simp only [prW, e2, Equiv.coe_fn_mk]; ring) E0
  have F3 := perm_null (prW (prW (prW (prW uA uB) uB) uB) uB) (prW (prW (prW (prW uB uB) uA) uB) uB) e3 (fun n c => by simp only [prW, e3, Equiv.coe_fn_mk]; ring) E0
  let F : Set (Pt D) := mp (fun n => e1 n) ⁻¹' E ∩ (mp (fun n => e2 n) ⁻¹' E ∩ mp (fun n => e3 n) ⁻¹' E)
  have mF : MeasurableSet F := (meas_mp _ mE).inter ((meas_mp _ mE).inter (meas_mp _ mE))
  have F0 : loeb (prW (prW (prW (prW uA uB) uB) uB) uB) Fᶜ = 0 := by
    refine measure_mono_null (fun q hq => ?_) (measure_union_null F1 (measure_union_null F2 F3))
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    exact hq ⟨not_not.mp hc.1, not_not.mp hc.2.1, not_not.mp hc.2.2⟩
  obtain ⟨m4, z4⟩ := un _ _ mF F0
  obtain ⟨m3, z3⟩ := un _ _ m4 z4
  obtain ⟨m2, z2⟩ := un _ _ m3 z3
  obtain ⟨m1, z1⟩ := un _ _ m2 z2
  obtain ⟨a0, ha0, h5⟩ : ∃ a0, a0 ∈ WA ∧ ∀ᵐ i ∂(loeb uB), ∀ᵐ j ∂(loeb uB), ∀ᵐ k ∂(loeb uB), ∀ᵐ l ∂(loeb uB), pr (pr (pr (pr a0 i) j) k) l ∈ F := by
    by_contra hc
    exact A0 (null_ae (measure_eq_zero_iff_ae_notMem.mp z1) fun a ha h1 => hc ⟨a, ha, not_not.mp h1⟩)
  -- a generic sequence
  let R : Pt Y.B → Pt Y.B → Pt Y.B → Pt Y.B → Prop := fun i j k l => s (Y.fb y i) ≠ s (Y.fb y j) ∧ Cl Y.mB WB (Y.fb (Y.LT y h i j a0)) (Y.fb y) k l ∧
      Cl Y.mB WB (Y.fb (Y.LT y h i l a0)) (Y.fb y) j k ∧ Cl Y.mB WB (Y.fb (Y.LT y h k l a0)) (Y.fb y) i j
  obtain ⟨u, hu, hR⟩ := gen_seq B0 R (by
    filter_upwards [h5] with i h1 hi
    filter_upwards [h1, measure_eq_zero_iff_ae_notMem.mp (hn i hi)] with j h2 g1 hj
    filter_upwards [h2] with k h3 hk
    filter_upwards [h3] with l h4 hl
    have eG : ∀ p q b, G (pr (pr (pr p q) a0) b) = Y.fb (Y.LT y h p q a0) b := fun p q b => (Y.fb_LT y h _ _ _ _).symm
    have tr : ∀ {p q c d}, Cl (loeb uB) {b | pr (pr (pr p q) a0) b ∈ MB} (fun b => G (pr (pr (pr p q) a0) b)) (Y.fb y) c d → Cl Y.mB WB (Y.fb (Y.LT y h p q a0)) (Y.fb y) c d := fun {p q c d} hh => by
      have e : (fun b => G (pr (pr (pr p q) a0) b)) = Y.fb (Y.LT y h p q a0) := funext fun b => eG p q b
      rw [e] at hh; exact hh
    exact ⟨fun e => g1 ⟨hj, e.symm⟩, tr (h4.1 hi hj ha0 hk hl), tr (h4.2.1 hi hl ha0 hj hk), tr (h4.2.2 hk hl ha0 hi hj)⟩)
  exact four_pts te (hp a0 ha0) (hyA a0 ha0) hq hyB hu hR
end Two
end Shapes.Loeb
