import Bend.Build

/-!
# P1080: Theorems 12, 13 and 14
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
open Shapes.Bend

section
variable {P : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)]

/-- a window in the limit gives a window along the sequence -/
lemma window (Z : Size) (hP : ∀ n, Fintype.card (P n) ≤ Z.N n) (r : ∀ n, P n → ℝ) (c D : ℕ → ℝ) (D0 : ∀ n, 0 < D n) (c' D' : K) (hc : c' = ((c : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ))
    (hD : s D' = s ((D : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) {W : Set (Pt P)} (hW : loeb (uni Z hP) W ≠ 0)
    (h : ∀ x ∈ W, s D' ≤ s (ev r x - c') ∧ loeb (uni Z hP) {x' | s D' < s (ev r x' - ev r x)} = 0) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ PointMasses μ ∧ ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → Tendsto (mean Z.N (fun n y => (r n y - c n) / D n) F) U (𝓝 (∫ t, F t ∂μ)) := by
  have fin : ∀ x ∈ W, ∃ R : ℕ, ∀ᶠ n in (U : Filter ℕ), |(r n (x n) - c n) / D n| ≤ R := fun x hx => by
    have := (h x hx).1
    rw [hD, ← not_lt, s_lt] at this
    push Not at this
    obtain ⟨R, hR⟩ := this
    refine ⟨R, ?_⟩
    rw [hc] at hR
    have hR : ∀ᶠ n in (U : Filter ℕ), |r n (x n) - c n| ≤ (R : ℝ) * |D n| := by
      have e1 : |ev r x - ((c : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)| = (((fun n => |r n (x n) - c n|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := Germ.abs_def _
      have e2 : |((D : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)| = (((fun n => |D n|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := Germ.abs_def _
      rw [e1, e2] at hR
      exact Germ.coe_le.mp hR
    filter_upwards [hR] with n hn
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (D0 n).ne')]; exact hn
  have cl : ∀ x ∈ W, loeb (uni Z hP) {y | ∀ R : ℕ, ∀ᶠ n in (U : Filter ℕ), R * |(r n (y n) - c n) / D n - (r n (x n) - c n) / D n| < 1} = 0 := fun x hx => by
    refine measure_mono_null (fun y hy => ?_) (h x hx).2
    show s D' < s (ev r y - ev r x)
    rw [hD, s_lt]
    intro R
    have e1 : |ev r y - ev r x| = (((fun n => |r n (y n) - r n (x n)|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := Germ.abs_def _
    have e2 : |((D : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)| = (((fun n => |D n|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := Germ.abs_def _
    rw [e1, e2]
    refine Germ.coe_lt.mpr ?_
    filter_upwards [hy R] with n hn
    have hn : (R : ℝ) * |(r n (y n) - c n) / D n - (r n (x n) - c n) / D n| < 1 := hn
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, ← mul_div_assoc, div_lt_one (abs_pos.mpr (D0 n).ne')] at hn
    exact hn
  obtain ⟨μ, h1, h2, h3⟩ := law (uni Z hP) (fun n y => (r n y - c n) / D n) hW fin cl
  refine ⟨μ, h1, h2, fun F hF hs => (h3 F hF hs).congr fun n => ?_⟩
  simp only [uni, mean, mul_sum]
end

/-- representatives of centre and size of a window -/
lemma reps (c D : K) (hD : D ≠ 0) : ∃ c' D' : ℕ → ℝ, (∀ n, 0 < D' n) ∧ c = ((c' : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ∧ s D = s ((D' : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := by
  classical
  induction c using Germ.inductionOn with
  | _ c' =>
  induction D using Germ.inductionOn with
  | _ D' =>
  refine ⟨c', fun n => if D' n = 0 then 1 else |D' n|, fun n => ?_, rfl, ?_⟩
  · show 0 < if D' n = 0 then 1 else |D' n|
    split_ifs with h
    exacts [one_pos, abs_pos.mpr h]
  · have h0 : ∀ᶠ n in (U : Filter ℕ), D' n ≠ 0 := Ultrafilter.eventually_not.mpr fun h => hD (Germ.coe_eq.mpr h)
    have : (((fun n => if D' n = 0 then 1 else |D' n|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = |((D' : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)| := by
      rw [show |((D' : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)| = (((fun n => |D' n|) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) from Germ.abs_def _]
      exact Germ.coe_eq.mpr (h0.mono fun n hn => if_neg hn)
    rw [this]; exact (ArchimedeanClass.mk_abs _).symm

namespace Dat
variable (Q : Dat)

lemma mass {c0 : ℝ} (h0 : 0 < c0) (h : ∀ n, c0 * ((Q.Z.N n : ℝ) * Q.Z.N n) ≤ #(Q.F n)) : Q.sys.mM Set.univ ≠ 0 := by
  classical
  unfold Sys.mM
  rw [← int_univ, loeb_int]
  refine (ENNReal.ofReal_pos.mpr (h0.trans_le (ge_of_tendsto' (cnt_tendsto _ _) fun n => ?_))).ne'
  have p : (0 : ℝ) < Q.Z.N n := by exact_mod_cast Q.Z.pos n
  have : cnt (uniM Q.sys.Z Q.sys.cM) (fun n => Set.univ) n = (#(Q.F n) : ℝ) / ((Q.Z.N n : ℝ) * Q.Z.N n) := by
    simp only [cnt, uniM, Set.mem_univ, if_true, sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    rw [card_univ]
    exact_mod_cast Fintype.card_coe (Q.F n)
  rw [this, le_div_iff₀ (by positivity)]; exact h n

/-- the form with coefficients in the limit -/
noncomputable def co (u : ℕ → E4 →ₗ[ℝ] ℝ) : Fin 4 → K := fun j => (((fun n => u n (EuclideanSpace.single j 1)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)

lemma vX_co (u : ℕ → E4 →ₗ[ℝ] ℝ) (x) : Q.sys.vX (co u) x = ev (fun n i => u n ((Q.S n).xhat i)) x := by
  have : (fun n i => u n ((Q.S n).xhat i)) = fun n i => ∑ j, u n (EuclideanSpace.single j 1) * (Q.S n).xhat i j := by funext n i; exact lin4 _ _
  rw [this]
  simp only [Sys.vX, co, Fin.sum_univ_four]
  rfl
lemma vA_co (u : ℕ → E4 →ₗ[ℝ] ℝ) (x) : Q.sys.vA (co u) x = ev (fun n i => u n ((Q.S n).ahat i)) x := by
  have : (fun n i => u n ((Q.S n).ahat i)) = fun n i => ∑ j, u n (EuclideanSpace.single j 1) * (Q.S n).ahat i j := by funext n i; exact lin4 _ _
  rw [this]
  simp only [Sys.vA, co, Fin.sum_univ_four]
  rfl
lemma rt_co (u w : ℕ → E4 →ₗ[ℝ] ℝ) : Q.sys.rt (co u) (co w) = ev fun n => (Q.S n).ratio (u n) (w n) := by
  funext x
  rw [Sys.rt, vX_co, vX_co]; rfl
/-- every form in the limit comes from forms -/
lemma co_surj (v : Fin 4 → K) : ∃ u, co u = v := by
  have : ∀ c : K, ∃ f : ℕ → ℝ, ((f : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = c := fun c => by
    induction c using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose f hf using fun j => this (v j)
  refine ⟨fun n => lf fun j => f j n, funext fun j => ?_⟩
  rw [← hf j]
  show (((fun n => _) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = _
  congr 1; funext n
  rw [lf_apply]; simp

/-- admissible forms in the limit -/
lemma adm {u w : ℕ → E4 →ₗ[ℝ] ℝ} (h : ∀ n, (∀ k, w n ((Q.S n).xhat k) ≠ 0) ∧ Function.Injective ((Q.S n).ratio (u n) (w n))) :
    (∀ x, Q.sys.vX (co w) x ≠ 0) ∧ Q.sys.Inj (Q.sys.rt (co u) (co w)) := by
  constructor
  · intro x hx
    rw [vX_co] at hx
    have : ∀ᶠ n in (U : Filter ℕ), w n ((Q.S n).xhat (x n)) = 0 := Germ.coe_eq.mp hx
    obtain ⟨n, hn⟩ := this.exists
    exact (h n).1 _ hn
  · intro x x' hx
    rw [rt_co] at hx
    have hx : ∀ᶠ n in (U : Filter ℕ), (Q.S n).ratio (u n) (w n) (x n) = (Q.S n).ratio (u n) (w n) (x' n) := Germ.coe_eq.mp hx
    exact hx.mono fun n hn => (h n).2 hn

/-- **Theorem 14 along the sequence**, with the hubs used by the families -/
theorem fourteen {u w : ℕ → E4 →ₗ[ℝ] ℝ} (h : ∀ n, (∀ k, w n ((Q.S n).xhat k) ≠ 0) ∧ Function.Injective ((Q.S n).ratio (u n) (w n))) (h0 : Q.sys.mM Set.univ ≠ 0) :
    ∃ (c D : ℕ → ℝ) (ψ : ℕ → ℕ), (∀ n, 0 < D n) ∧ StrictMono ψ ∧
      (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ PointMasses μ ∧ ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F →
        Tendsto (fun k => mean Q.Z.N (fun n y => ((Q.S n).ratio (u n) (w n) y - c n) / D n) F (ψ k)) atTop (𝓝 (∫ t, F t ∂μ))) ∧
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ PointMasses μ ∧ ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F →
        Tendsto (fun k => mean (P := fun n => Used (Q.F n)) Q.Z.N (fun n y => ((Q.S n).ratio (u n) (w n) y.1 - c n) / D n) F (ψ k)) atTop (𝓝 (∫ t, F t ∂μ)) := by
  classical
  obtain ⟨hw, hi⟩ := Q.adm h
  obtain ⟨c', D', D0', E, -, -, hE, hE'⟩ := Sys.gamma hw hi MeasurableSet.univ h0
  rw [rt_co] at hE'
  obtain ⟨c, D, D0, hc, hD⟩ := reps c' D' D0'
  let r : ∀ n, Q.X n → ℝ := fun n => (Q.S n).ratio (u n) (w n)
  let W : Set (Pt Q.X) := {x | s (ev r x - c') = s D' ∧ Q.sys.mX {x' | s D' < s (ev r x' - ev r x)} = 0}
  haveI nX : ∀ n, Nonempty (Q.X n) := fun n => Q.sys.nX n
  have hW : loeb (uni Q.Z Q.cX) W ≠ 0 := fun hz => hE (measure_mono_null (fun m hm => hE' m hm) (Q.sys.pull_x0 (T := W) hz))
  obtain ⟨μ, m1, m2, m3⟩ := window Q.Z Q.cX r c D D0 c' D' hc hD hW fun x hx => ⟨hx.1.ge, hx.2⟩
  -- the hubs in use
  haveI nU : ∀ n, Nonempty (Used (Q.F n)) := fun n => ⟨⟨(Q.ne n).choose.2.2, _, (Q.ne n).choose_spec, rfl⟩⟩
  have cU : ∀ n, Fintype.card (Used (Q.F n)) ≤ Q.Z.N n := fun n => (Fintype.card_le_of_injective (fun k : Used (Q.F n) => k.1) Subtype.val_injective).trans (Q.cX n)
  let π : ∀ n, Q.sys.M n → Used (Q.F n) := fun n m => ⟨m.1.2.2, m.1, m.2, rfl⟩
  let ι : ∀ n, Used (Q.F n) → Q.X n := fun n k => k.1
  let W' : Set (Pt fun n => Used (Q.F n)) := mp ι ⁻¹' W
  have hW' : loeb (uni Q.Z cU) W' ≠ 0 := fun hz => hE (by
    have h1 := pull_le Q.Z (π := π) (ψ := Q.sys.a) cU Q.cA (fun n m m' h1 h2 => Q.sys.ax n m m' h2 (congrArg Subtype.val h1)) Q.sys.cM W'
    rw [hz, nonpos_iff_eq_zero] at h1
    exact measure_mono_null (fun m hm => hE' m hm) h1)
  have ιle : ∀ T, loeb (uni Q.Z cU) (mp ι ⁻¹' T) ≤ loeb (uni Q.Z Q.cX) T := fun T => loeb_push_le ι (fun n x => by
    simp only [push, uni]
    by_cases hx : ∃ k : Used (Q.F n), ι n k = x
    · obtain ⟨k, rfl⟩ := hx
      rw [sum_eq_single_of_mem k (mem_univ _) fun k' _ h => if_neg fun e => h (Subtype.ext e), if_pos rfl]
    · push Not at hx
      rw [sum_eq_zero fun k _ => if_neg (hx k)]; positivity) T
  obtain ⟨μ', n1, n2, n3⟩ := window (P := fun n => Used (Q.F n)) Q.Z cU (fun n y => r n y.1) c D D0 c' D' hc hD hW' fun x hx => ⟨hx.1.ge, nonpos_iff_eq_zero.mp ((ιle _).trans_eq hx.2)⟩
  -- the subsequence
  obtain ⟨p, p1, p2⟩ := tests
  obtain ⟨ψ, ψ1, ψ2⟩ := diag (fun i => if i % 2 = 0 then mean Q.Z.N (fun n y => (r n y - c n) / D n) (p (i / 2)) else mean (P := fun n => Used (Q.F n)) Q.Z.N (fun n y => (r n y.1 - c n) / D n) (p (i / 2)))
    (fun i => if i % 2 = 0 then ∫ t, p (i / 2) t ∂μ else ∫ t, p (i / 2) t ∂μ') fun i => by
      by_cases hi : i % 2 = 0
      · simp only [if_pos hi]; exact m3 _ (p1 _).1 (p1 _).2
      · simp only [if_neg hi]; exact n3 _ (p1 _).1 (p1 _).2
  refine ⟨c, D, ψ, D0, ψ1, ⟨μ, m1, m2, fun F hF hs => ?_⟩, μ', n1, n2, fun F hF hs => ?_⟩
  · refine extend (fun n => ⟨Q.Z.pos n, Q.cX n⟩) _ μ p1 p2 (fun j => ?_) F hF hs
    have := ψ2 (2 * j)
    simpa using this
  · refine extend (fun n => ⟨Q.Z.pos n, cU n⟩) _ μ' p1 p2 (fun j => ?_) F hF hs
    have := ψ2 (2 * j + 1)
    rw [if_neg (by omega), if_neg (by omega), show (2 * j + 1) / 2 = j by omega] at this
    exact this

/-- **Theorem 13 along the sequence**: some affine function shows the `a` spread out in some window -/
theorem thirteen {u w : ℕ → E4 →ₗ[ℝ] ℝ} (h : ∀ n, (∀ k, w n ((Q.S n).xhat k) ≠ 0) ∧ Function.Injective ((Q.S n).ratio (u n) (w n))) (h0 : Q.sys.mM Set.univ ≠ 0) :
    ∃ (v : ℕ → E4 →ₗ[ℝ] ℝ) (c D : ℕ → ℝ) (ψ : ℕ → ℕ), (∀ n, 0 < D n) ∧ StrictMono ψ ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ PointMasses μ ∧ ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F →
        Tendsto (fun k => mean Q.Z.N (fun n y => (v n ((Q.S n).ahat y) - c n) / D n) F (ψ k)) atTop (𝓝 (∫ t, F t ∂μ)) := by
  classical
  obtain ⟨hw, hi⟩ := Q.adm h
  have : ¬ ∀ v, Sys.At Q.sys.mA (Q.sys.vA v) := fun hat => h0 (Sys.thm13 hw hi hat)
  push Not at this
  obtain ⟨v', hv⟩ := this
  obtain ⟨v, rfl⟩ := co_surj v'
  simp only [Sys.At, not_forall] at hv
  obtain ⟨c', D', D0', hW⟩ := hv
  obtain ⟨c, D, D0, hc, hD⟩ := reps c' D' D0'
  have ev' : Q.sys.vA (co v) = ev fun n i => v n ((Q.S n).ahat i) := funext fun x => Q.vA_co v x
  rw [ev'] at hW
  haveI nA : ∀ n, Nonempty (Q.A n) := fun n => Q.sys.nA n
  obtain ⟨μ, m1, m2, m3⟩ := window Q.Z Q.cA (fun n i => v n ((Q.S n).ahat i)) c D D0 c' D' hc hD hW fun x hx => hx
  obtain ⟨p, p1, p2⟩ := tests
  obtain ⟨ψ, ψ1, ψ2⟩ := diag (fun i => mean Q.Z.N (fun n y => (v n ((Q.S n).ahat y) - c n) / D n) (p i)) (fun i => ∫ t, p i t ∂μ) fun i => m3 _ (p1 _).1 (p1 _).2
  exact ⟨v, c, D, ψ, D0, ψ1, μ, m1, m2, fun F hF hs => extend (fun n => ⟨Q.Z.pos n, Q.cA n⟩) _ μ p1 p2 ψ2 F hF hs⟩
end Dat
end Shapes.Loeb

namespace Shapes.Bend
open Shapes.Loeb

/-- a sequence given along a subsequence -/
noncomputable def along {α : Type} (φ : ℕ → ℕ) (z : ℕ → α) (d : α) (n : ℕ) : α := by
  classical exact if h : ∃ k, φ k = n then z h.choose else d
lemma along_eq {α : Type} {φ : ℕ → ℕ} (hφ : StrictMono φ) (z : ℕ → α) (d : α) (k : ℕ) : along φ z d (φ k) = z k := by
  have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
  unfold along
  rw [dif_pos h, hφ.injective h.choose_spec]
lemma along_all {α : Type} {φ : ℕ → ℕ} {z : ℕ → α} {d : α} {p : α → Prop} (h : ∀ k, p (z k)) (hd : p d) (n : ℕ) : p (along φ z d n) := by
  unfold along; split_ifs; exacts [h _, hd]

theorem theorem14 : Theorem14 := by
  classical
  intro A B X _ _ _ S hsz F c0 h0 hF hinf u w hadm
  obtain ⟨φ, φ1, φ2⟩ := Filter.extraction_of_frequently_atTop (P := fun n => 0 < n ∧ c0 * (n : ℝ) ^ 2 ≤ #(F n))
    ((Nat.frequently_atTop_iff_infinite.mpr hinf).and_eventually (eventually_gt_atTop 0) |>.mono fun n hn => ⟨hn.2, hn.1⟩)
  have npos : ∀ k, (0 : ℝ) < φ k := fun k => by exact_mod_cast (φ2 k).1
  let Q : Dat :=
    { Z := ⟨φ, fun k => (φ2 k).1, φ1.tendsto_atTop⟩, A := fun k => A (φ k), B := fun k => B (φ k), X := fun k => X (φ k)
      cA := fun k => (hsz _).1, cB := fun k => (hsz _).2.1, cX := fun k => (hsz _).2.2, S := fun k => S (φ k), F := fun k => F (φ k)
      mem := fun k => (hF _).1, fam := fun k => (hF _).2
      ne := fun k => card_pos.mp (by
        have := (mul_pos h0 (pow_pos (npos k) 2)).trans_le (φ2 k).2; exact_mod_cast this) }
  obtain ⟨c, D, ψ, D0, ψ1, ⟨μ, m1, m2, m3⟩, μ', n1, n2, n3⟩ := Q.fourteen (u := fun k => u (φ k)) (w := fun k => w (φ k)) (fun k => hadm (φ k))
    (Q.mass h0 fun k => by have := (φ2 k).2; rw [sq] at this; exact this)
  refine ⟨along φ c 0, along φ D 1, φ ∘ ψ, along_all D0 one_pos, φ1.comp ψ1, fun k => (φ2 _).2, ⟨μ, m1, fun f hf hs => ?_, m2⟩, μ', n1, fun f hf hs => ?_, n2⟩
  · simp only [Function.comp_apply, along_eq φ1]; exact m3 f hf hs
  · simp only [Function.comp_apply, along_eq φ1]; exact n3 f hf hs

/-- if it is false that there are few members, there are infinitely many `n` with large families -/
lemma bad {A B X : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] {S : ∀ n, Shape (A n) (B n) (X n)} (h : ¬ FewMembers A B X S) :
    ∃ (F : ∀ n, Finset (A n × B n × X n)) (c0 : ℝ), 0 < c0 ∧ (∀ n, (∀ m ∈ F n, (S n).Member m) ∧ NoShare (F n)) ∧ {n : ℕ | c0 * (n : ℝ) ^ 2 ≤ (F n).card}.Infinite := by
  classical
  unfold FewMembers at h
  push Not at h
  obtain ⟨δ, d0, h⟩ := h
  let p : ∀ n, Finset (A n × B n × X n) → Prop := fun n F => (∀ m ∈ F, (S n).Member m) ∧ NoShare F ∧ δ * (n : ℝ) ^ 2 < F.card
  have ex : ∀ n, ∃ G : Finset (A n × B n × X n), ((∀ m ∈ G, (S n).Member m) ∧ NoShare G) ∧ ((∃ F, p n F) → δ * (n : ℝ) ^ 2 ≤ G.card) := fun n => by
    by_cases h' : ∃ F, p n F
    · obtain ⟨F, h1, h2, h3⟩ := h'; exact ⟨F, ⟨h1, h2⟩, fun _ => h3.le⟩
    · exact ⟨∅, ⟨fun m hm => absurd hm (notMem_empty _), fun m hm => absurd hm (notMem_empty _)⟩, fun h => absurd h h'⟩
  choose G g1 g2 using ex
  refine ⟨G, δ, d0, g1, Nat.frequently_atTop_iff_infinite.mp (frequently_atTop.mpr fun n0 => ?_)⟩
  obtain ⟨n, hn, F, h1, h2, h3⟩ := h n0
  exact ⟨n, hn, g2 n ⟨F, h1, h2, h3⟩⟩

theorem theorem12 : Theorem12 := by
  classical
  intro A B X _ _ _ S hsz ⟨u, w, hadm, hat⟩
  by_contra hc
  obtain ⟨F, c0, h0, hF, hinf⟩ := bad hc
  obtain ⟨c, D, φ, D0, φ1, -, ⟨μ, m1, m2, m3⟩, -⟩ := theorem14 A B X S hsz F c0 h0 hF hinf u w hadm
  exact m3 (hat c D D0 φ φ1 μ m2)

/-- the shape with only the hubs in use -/
def Shape.cut {A B X : Type} (S : Shape A B X) (F : Finset (A × B × X)) : Shape A B (Used F) :=
  { wa := S.wa, ta := S.ta, wb := S.wb, tb := S.tb, wx := fun k => S.wx k.1, above := S.above, below := S.below }

/-- the family with only the hubs in use -/
noncomputable def cutF {A B X : Type} (F : Finset (A × B × X)) : Finset (A × B × Used F) := F.attach.map ⟨fun m => (m.1.1, m.1.2.1, ⟨m.1.2.2, m.1, m.2, rfl⟩), fun m m' h => by
  have h1 : m.1.1 = m'.1.1 := congrArg (fun z => z.1) h
  have h2 : m.1.2.1 = m'.1.2.1 := congrArg (fun z => z.2.1) h
  have h3 : m.1.2.2 = m'.1.2.2 := congrArg (fun z => z.2.2.1) h
  exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))⟩

lemma cutF_mem {A B X : Type} {S : Shape A B X} {F : Finset (A × B × X)} (h : ∀ m ∈ F, S.Member m) : ∀ m ∈ cutF F, (S.cut F).Member m := fun m hm => by
  obtain ⟨m', _, rfl⟩ := mem_map.mp hm
  obtain ⟨y, c, h1, h2, h3, h4, h5, h6⟩ := h m'.1 m'.2
  exact ⟨y, c, h1, h2, h3, h4, h5, fun k hk => h6 k.1 fun e => hk (Subtype.ext e)⟩

lemma cutF_fam {A B X : Type} {F : Finset (A × B × X)} (h : NoShare F) : NoShare (cutF F) := fun _ h1 _ h2 ne => by
  obtain ⟨m, _, rfl⟩ := mem_map.mp h1
  obtain ⟨m', _, rfl⟩ := mem_map.mp h2
  have := h m.1 m.2 m'.1 m'.2 fun e => ne (by rw [Subtype.ext e])
  exact ⟨this.1, fun h => this.2.1 ⟨h.1, congrArg Subtype.val h.2⟩, fun h => this.2.2 ⟨h.1, congrArg Subtype.val h.2⟩⟩

/-- different hubs in use are different points; some form has different values at them -/
lemma genericU {A B X : Type} [Fintype X] {S : Shape A B X} {F : Finset (A × B × X)} (h : ∀ m ∈ F, S.Member m) :
    ∃ u : E4 →ₗ[ℝ] ℝ, (∀ k, cr 3 ((S.cut F).xhat k) ≠ 0) ∧ Function.Injective ((S.cut F).ratio u (cr 3)) := by
  classical
  have one : ∀ k, cr 3 ((S.cut F).xhat k) = 1 := fun k => by simp [cr_apply, Shape.xhat, lift]
  have ne : ∀ k k' : Used F, k ≠ k' → ∃ j : Fin 4, (S.cut F).xhat k j ≠ (S.cut F).xhat k' j := fun k k' hk => by
    by_contra hc
    push Not at hc
    have e0 := hc 0; have e1 := hc 1; have e2 := hc 2
    simp [Shape.xhat, lift, Shape.cut] at e0 e1 e2
    have e : S.wx k.1 = S.wx k'.1 := Prod.ext e0 (Prod.ext e1 e2)
    obtain ⟨m, hm, hmk⟩ := k.2
    obtain ⟨y, c, -, -, h3, -, -, h6⟩ := h m hm
    have := h6 k'.1 fun e' => hk (Subtype.ext (hmk.symm.trans e'.symm))
    rw [← e, ← hmk, h3] at this; exact lt_irrefl _ this
  -- the polynomials `∑ d_j T^j`
  let q : Used F × Used F → Polynomial ℝ := fun p => ∑ j : Fin 4, Polynomial.monomial (j : ℕ) ((S.cut F).xhat p.1 j - (S.cut F).xhat p.2 j)
  have qc : ∀ p (j : Fin 4), (q p).coeff j = (S.cut F).xhat p.1 j - (S.cut F).xhat p.2 j := fun p j => by
    simp only [q, Polynomial.finsetSum_coeff]
    rw [sum_eq_single_of_mem j (mem_univ _) fun i _ hi => Polynomial.coeff_monomial_of_ne _ fun e => hi (Fin.ext e.symm), Polynomial.coeff_monomial_same]
  obtain ⟨t, ht⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ)) ((univ.filter fun p : Used F × Used F => p.1 ≠ p.2).biUnion fun p => (q p).roots.toFinset)
  refine ⟨lf fun j => t ^ (j : ℕ), fun k => by rw [one]; exact one_ne_zero, fun k k' hk => ?_⟩
  by_contra hkk
  obtain ⟨j, hj⟩ := ne k k' hkk
  refine ht.2 (mem_biUnion.mpr ⟨(k, k'), mem_filter.mpr ⟨mem_univ _, hkk⟩, ?_⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def]
  refine ⟨fun e => hj (sub_eq_zero.mp (by rw [← qc (k, k') j, e, Polynomial.coeff_zero])), ?_⟩
  simp only [Shape.ratio, one, div_one, lf_apply] at hk
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, sub_mul, sum_sub_distrib]
  rw [sub_eq_zero]
  simpa only [mul_comm] using hk

theorem theorem13 : Theorem13 := by
  classical
  intro A B X _ _ _ S hsz hat
  by_contra hc
  obtain ⟨F, c0, h0, hF, hinf⟩ := bad hc
  obtain ⟨φ, φ1, φ2⟩ := Filter.extraction_of_frequently_atTop (P := fun n => 0 < n ∧ c0 * (n : ℝ) ^ 2 ≤ #(F n))
    ((Nat.frequently_atTop_iff_infinite.mpr hinf).and_eventually (eventually_gt_atTop 0) |>.mono fun n hn => ⟨hn.2, hn.1⟩)
  have npos : ∀ k, (0 : ℝ) < φ k := fun k => by exact_mod_cast (φ2 k).1
  have cc : ∀ n, #(cutF (F n)) = #(F n) := fun n => by simp [cutF]
  let Q : Dat :=
    { Z := ⟨φ, fun k => (φ2 k).1, φ1.tendsto_atTop⟩, A := fun k => A (φ k), B := fun k => B (φ k), X := fun k => Used (F (φ k))
      cA := fun k => (hsz _).1, cB := fun k => (hsz _).2.1, cX := fun k => (Fintype.card_le_of_injective (fun z : Used (F (φ k)) => z.1) Subtype.val_injective).trans (hsz _).2.2
      S := fun k => (S (φ k)).cut (F (φ k)), F := fun k => cutF (F (φ k))
      mem := fun k => cutF_mem (hF _).1, fam := fun k => cutF_fam (hF _).2
      ne := fun k => card_pos.mp (by
        rw [cc]
        have := (mul_pos h0 (pow_pos (npos k) 2)).trans_le (φ2 k).2; exact_mod_cast this) }
  choose u hu using fun k => genericU (hF (φ k)).1
  obtain ⟨v, c, D, ψ, D0, ψ1, μ, m1, m2, m3⟩ := Q.thirteen (u := u) (w := fun _ => cr 3) hu (Q.mass h0 fun k => by
    have := (φ2 k).2; rw [sq] at this
    show c0 * ((φ k : ℝ) * φ k) ≤ #(cutF (F (φ k)))
    rw [cc]; exact this)
  refine m2 (hat (along φ (fun k => (v k).toAffineMap) 0) (along φ c 0) (along φ D 1) (along_all D0 one_pos) (φ ∘ ψ) (φ1.comp ψ1) μ fun f hf hs => ?_)
  simp only [Function.comp_apply, along_eq φ1]; exact m3 f hf hs

theorem theorem13b : Theorem13b := by
  classical
  intro A B X _ _ _ S hsz hat δ hδ
  obtain ⟨n0, h⟩ := theorem13 B A X (fun n => (S n).swap) (fun n => ⟨(hsz n).2.1, (hsz n).1, (hsz n).2.2⟩) hat δ hδ
  refine ⟨n0, fun n hn F hF fam => ?_⟩
  let e : A n × B n × X n ↪ B n × A n × X n := ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩
  have := h n hn (F.map e) (fun _ h' => by obtain ⟨m, hm, rfl⟩ := mem_map.mp h'; exact (S n).swap_member (hF m hm)) (fun _ h' _ h'' ne => by
    obtain ⟨m, hm, rfl⟩ := mem_map.mp h'
    obtain ⟨m', hm', rfl⟩ := mem_map.mp h''
    have := fam m hm m' hm' fun h => ne (by rw [h])
    exact ⟨fun h => this.1 ⟨h.2, h.1⟩, this.2.2, this.2.1⟩)
  rwa [card_map] at this
end Shapes.Bend
#print axioms Shapes.Bend.theorem12
#print axioms Shapes.Bend.theorem13
#print axioms Shapes.Bend.theorem13b
#print axioms Shapes.Bend.theorem14
