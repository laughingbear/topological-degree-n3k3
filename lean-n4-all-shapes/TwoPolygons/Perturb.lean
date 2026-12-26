import TwoPolygons.ThmZ
/-! # General position: open dense sets -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset Topology Filter

/-- the vector with `dot (cr3 a b c) v = D a b c v` -/
noncomputable def cr3 (a b c : V4) : V4 :=
  ![ -(a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1)),
      a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0),
     -(a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0)),
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)]

lemma dot_cr3 (a b c v : V4) : dot (cr3 a b c) v = D a b c v := by
  simp only [D_eq, dot, cr3, Matrix.cons_val]; ring

lemma dot_comm (a b : V4) : dot a b = dot b a := by unfold dot; ring

lemma dot_self_pos {v : V4} (h : v ≠ 0) : 0 < dot v v := by
  have : ∃ i, v i ≠ 0 := by by_contra H; push Not at H; exact h (funext H)
  obtain ⟨i, hi⟩ := this
  have h0 := mul_self_nonneg (v 0); have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2); have h3 := mul_self_nonneg (v 3)
  have := mul_self_pos.mpr hi
  unfold dot
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at this <;> linarith

/-- double star on a plane -/
lemma cr3_cr3 (a b x : V4) (ha : dot a x = 0) (hb : dot b x = 0) :
    cr3 a b (cr3 a b x) = -(dot a a * dot b b - dot a b * dot a b) • x := by
  have key : ∀ i, cr3 a b (cr3 a b x) i = -(dot a a * dot b b - dot a b * dot a b) * x i
      + (dot b b * a i - dot a b * b i) * dot a x + (dot a a * b i - dot a b * a i) * dot b x := by
    intro i
    fin_cases i <;> simp only [cr3, dot, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  funext i
  rw [key i, ha, hb]; simp

/-- open and dense -/
def OD {E : Type*} [TopologicalSpace E] (S : Set E) : Prop := IsOpen S ∧ Dense S

lemma OD.inter {E : Type*} [TopologicalSpace E] {S T : Set E} (h : OD S) (k : OD T) : OD (S ∩ T) :=
  ⟨h.1.inter k.1, h.2.inter_of_isOpen_left k.2 h.1⟩

lemma OD.univ {E : Type*} [TopologicalSpace E] : OD (Set.univ : Set E) := ⟨isOpen_univ, dense_univ⟩

lemma OD.ball {E J : Type*} [TopologicalSpace E] (s : Finset J) {S : J → Set E} (h : ∀ j ∈ s, OD (S j)) :
    OD {x | ∀ j ∈ s, x ∈ S j} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OD.univ
  | insert a s _ ih =>
    have := (h a (Finset.mem_insert_self a s)).inter (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    convert this using 1
    ext x; simp

lemma OD.all {E J : Type*} [TopologicalSpace E] [Fintype J] {S : J → Set E} (h : ∀ j, OD (S j)) :
    OD {x | ∀ j, x ∈ S j} := by
  have := OD.ball (Finset.univ : Finset J) (S := S) fun j _ => h j
  simpa using this

lemma OD.range {E : Type*} [TopologicalSpace E] (n : ℕ) {S : ℕ → Set E} (h : ∀ k < n, OD (S k)) :
    OD {x | ∀ k < n, x ∈ S k} := by
  have := OD.ball (Finset.range n) (S := S) fun j hj => h j (Finset.mem_range.mp hj)
  simpa using this

macro "an" : tactic => `(tactic| repeat' (first | assumption | apply AnalyticAt.fun_add | apply AnalyticAt.fun_sub | apply AnalyticAt.fun_mul | apply AnalyticAt.fun_neg))

section An
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- continuous, and analytic along every line -/
def An (F : E → V4) : Prop := Continuous F ∧ ∀ (x d : E) (t : ℝ), ∀ i, AnalyticAt ℝ (fun s : ℝ => F (x + s • d) i) t

lemma An.cr3 {a b c : E → V4} (ha : An a) (hb : An b) (hc : An c) : An (fun x => cr3 (a x) (b x) (c x)) := by
  constructor
  · have a1 := ha.1; have b1 := hb.1; have c1 := hc.1
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [TwoPolygons.cr3, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> fun_prop
  · intro x d t i
    have a1 := ha.2 x d t; have b1 := hb.2 x d t; have c1 := hc.2 x d t
    have a0 := a1 0; have a2 := a1 2; have a3 := a1 3; have a1 := a1 1
    have b0 := b1 0; have b2 := b1 2; have b3 := b1 3; have b1 := b1 1
    have c0 := c1 0; have c2 := c1 2; have c3 := c1 3; have c1 := c1 1
    fin_cases i <;> simp only [TwoPolygons.cr3, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> an

lemma An.D_cont {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d) :
    Continuous fun x => D (a x) (b x) (c x) (d x) := by
  have a1 := ha.1; have b1 := hb.1; have c1 := hc.1; have d1 := hd.1
  simp only [D_eq]; fun_prop

lemma An.D_an {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d) (x e : E) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => D (a (x + s • e)) (b (x + s • e)) (c (x + s • e)) (d (x + s • e))) t := by
  have a1 := ha.2 x e t; have b1 := hb.2 x e t; have c1 := hc.2 x e t; have d1 := hd.2 x e t
  have a0 := a1 0; have a2 := a1 2; have a3 := a1 3; have a1 := a1 1
  have b0 := b1 0; have b2 := b1 2; have b3 := b1 3; have b1 := b1 1
  have c0 := c1 0; have c2 := c1 2; have c3 := c1 3; have c1 := c1 1
  have d0 := d1 0; have d2 := d1 2; have d3 := d1 3; have d1 := d1 1
  simp only [D_eq]; an

lemma OD_of {f : E → ℝ} (hc : Continuous f) (ha : ∀ (x d : E) (t : ℝ), AnalyticAt ℝ (fun s : ℝ => f (x + s • d)) t)
    (hw : ∃ x, f x ≠ 0) : OD {x | f x ≠ 0} := by
  refine ⟨isOpen_ne_fun hc continuous_const, ?_⟩
  obtain ⟨w, hw⟩ := hw
  intro x
  rw [mem_closure_iff_frequently]
  by_contra H
  rw [Filter.not_frequently] at H
  have H : ∀ᶠ y in 𝓝 x, f y = 0 := H.mono fun y hy => by simpa using hy
  let g : ℝ → ℝ := fun s => f (x + s • (w - x))
  have hg : AnalyticOnNhd ℝ g Set.univ := fun t _ => ha x (w - x) t
  have cont : Continuous fun s : ℝ => x + s • (w - x) := by fun_prop
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), g s = 0 := by
    have : Tendsto (fun s : ℝ => x + s • (w - x)) (𝓝 0) (𝓝 x) := by
      have := cont.tendsto 0; simpa using this
    exact this.eventually H
  have := AnalyticOnNhd.eq_of_eventuallyEq hg (analyticOnNhd_const (v := (0:ℝ))) (z₀ := 0) h0
  have h1 := congrFun this 1
  simp [g] at h1
  exact hw h1

lemma OD_D {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d)
    (hw : ∃ x, D (a x) (b x) (c x) (d x) ≠ 0) : OD {x | D (a x) (b x) (c x) (d x) ≠ 0} :=
  OD_of (An.D_cont ha hb hc hd) (An.D_an ha hb hc hd) hw

/-- signs are locally constant -/
lemma nb_ev {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d) {x : E}
    (h : D (a x) (b x) (c x) (d x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, D (a y) (b y) (c y) (d y) ≠ 0 ∧ nb (a y) (b y) (c y) (d y) = nb (a x) (b x) (c x) (d x) := by
  have c := (An.D_cont ha hb hc hd).continuousAt (x := x)
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [c.eventually_lt continuousAt_const h] with y hy
    exact ⟨hy.ne, by unfold nb; simp [hy, h]⟩
  · filter_upwards [continuousAt_const.eventually_lt c h] with y hy
    exact ⟨hy.ne', by unfold nb; simp [hy.le, h.le, not_lt.mpr hy.le, not_lt.mpr h.le]⟩
end An

end TwoPolygons
