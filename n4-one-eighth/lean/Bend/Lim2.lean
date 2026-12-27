import Bend.Raw2

/-!
# P1099, Lemma 1: from normal forms with `n → ∞` to the limit
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

section same
variable (Z : Size) {A B M : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
variable {π : ∀ n, M n → A n} {ψ : ∀ n, M n → B n} (hA : ∀ n, Fintype.card (A n) ≤ Z.N n) (hB : ∀ n, Fintype.card (B n) ≤ Z.N n)
  (inj : ∀ n m m', π n m = π n m' → ψ n m = ψ n m' → m = m') (hM : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n)

include hA hB inj in
/-- if the sizes of `f` lie in null classes, then almost never `f` and `g` have the same size -/
lemma same {S : Set (Pt M)} (mS : MeasurableSet S) {f : Pt A → K} {g : Pt B → K} (hf : Int f) (hg : Int g) (g0 : ∀ y, g y ≠ 0)
    (h : ∀ σ, loeb (uniM Z hM) (S ∩ {m | s (f (mp π m)) = σ}) = 0) : loeb (uniM Z hM) (S ∩ {m | s (f (mp π m)) = s (g (mp ψ m))}) = 0 := by
  obtain ⟨c, hc⟩ := quant (uni Z hB) hg.abs
  let N : Set (Pt M) := ⋃ l, S ∩ {m | s (f (mp π m)) = s (c l)}
  have mN : MeasurableSet N := MeasurableSet.iUnion fun l => mS.inter (meas_seq (hf.comp π) (Int.const _))
  have N0 : loeb (uniM Z hM) N = 0 := measure_iUnion_null fun l => h _
  let E : Set (Pt M) := (S ∩ {m | s (f (mp π m)) = s (g (mp ψ m))}) ∩ Nᶜ
  have mE : MeasurableSet E := (mS.inter (meas_seq (hf.comp π) (hg.comp ψ))).inter mN.compl
  have E0 : loeb (uniM Z hM) E = 0 := ((fib Z π ψ hA hB inj hM).null mE).mpr (ae_of_all _ fun a => by
    by_contra h1
    have sup := fib_supp Z hA hB inj hM a
    obtain ⟨m0, hm0, e0⟩ : ∃ m ∈ E, eqv (mp π m) a := by
      by_contra hc'; push Not at hc'
      exact h1 (null_ae sup fun m hm hm' => hc' m hm hm')
    have ef : s (f (mp π m0)) = s (f a) := by rw [e0.ev hf]
    by_cases h2 : loeb (uni Z hB) {y | s (g y) = s (f a)} = 0
    · refine h1 (null_ae (sup.and (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp ((fib_le Z hA hB inj hM a _).trans h2.le)))) fun m h5 ⟨h3, h4⟩ => h4 ?_)
      show s (g (mp ψ m)) = s (f a)
      rw [← h5.1.2, (show eqv (mp π m) a from h3).ev hf]
    · obtain ⟨l, hl⟩ := Qu.cl hc (σ := s (f a)) (by rw [← ef, hm0.1.2]; exact fun h => g0 _ (s_top.mp h)) h2
      exact hm0.2 (Set.mem_iUnion.mpr ⟨l, hm0.1.1, by rw [Set.mem_setOf_eq, ef, hl]⟩))
  refine null_ae ((measure_eq_zero_iff_ae_notMem.mp E0).and (measure_eq_zero_iff_ae_notMem.mp N0)) fun m h3 ⟨h1, h2⟩ => h1 ⟨h3, h2⟩
end same

/-- determinant of the coordinates `0`, `1`, `e` of three vectors -/
def dd (e : Fin 5) (u v w : Fin 5 → ℝ) : ℝ := u 0 * (v 1 * w e - w 1 * v e) - v 0 * (u 1 * w e - w 1 * u e) + w 0 * (u 1 * v e - v 1 * u e)

/-- **a normal form** with a family: `a = (1, -α, …)`, `x = (1, t, …)`, `b = (1/β, 1, …)`, `α, t, β > 0`, `t + α ≤ β - t` -/
structure Fn (f : ℕ → ℝ) (c : ℝ) (k : ℕ) where
  n : ℕ
  A : Type
  B : Type
  X : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fX : Fintype X]
  F : Finset (A × B × X)
  cA : Fintype.card A ≤ n
  cB : Fintype.card B ≤ n
  cX : Fintype.card X ≤ n
  ab : ∀ m ∈ F, ∀ m' ∈ F, m.1 = m'.1 → m.2.1 = m'.2.1 → m = m'
  ax : ∀ m ∈ F, ∀ m' ∈ F, m.1 = m'.1 → m.2.2 = m'.2.2 → m = m'
  bx : ∀ m ∈ F, ∀ m' ∈ F, m.2.1 = m'.2.1 → m.2.2 = m'.2.2 → m = m'
  na : A → Fin 5 → ℝ
  nb : B → Fin 5 → ℝ
  nx : X → Fin 5 → ℝ
  a0 : ∀ i, na i 0 = 1
  a1 : ∀ i, na i 1 < 0
  x0 : ∀ i, nx i 0 = 1
  x1 : ∀ i, 0 < nx i 1
  b1 : ∀ i, nb i 1 = 1
  b0 : ∀ i, 0 < nb i 0
  half : ∀ m ∈ F, nx m.2.2 1 - na m.1 1 ≤ 1 / nb m.2.1 0 - nx m.2.2 1
  cut : ∀ v : Fin 5 → ℝ, ∀ S ⊆ F, (∀ m ∈ S, 0 < dot v (na m.1) ∧ 0 < dot v (nb m.2.1) ∧ dot v (nx m.2.2) < 0) → (#S : ℝ) ≤ f n
  big : c * (n : ℝ) ^ 2 ≤ #F
  kn : k ≤ n
  np : 0 < n
  sz : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ D : ℝ, 0 < D → ∀ S ⊆ F, (∀ m ∈ S, D ≤ i * (nx m.2.2 1 - na m.1 1) ∧ nx m.2.2 1 - na m.1 1 ≤ i * D) → (i : ℝ) * #S ≤ (n : ℝ) ^ 2
  g1a : ∀ i i' j, i ≠ i' → dd 2 (na i) (na i') (nb j) ≠ 0
  g2a : ∀ i i' j k k' m, i ≠ i' → k ≠ k' → dd 2 (na i) (na i') (nb j) * dd 3 (nb k) (nb k') (na m) ≠ dd 3 (na i) (na i') (nb j) * dd 2 (nb k) (nb k') (na m)
  g1x : ∀ i i' j, i ≠ i' → dd 2 (nx i) (nx i') (nb j) ≠ 0
  g2x : ∀ i i' j k k' m, i ≠ i' → k ≠ k' → dd 2 (nx i) (nx i') (nb j) * dd 3 (nb k) (nb k') (nx m) ≠ dd 3 (nx i) (nx i') (nb j) * dd 2 (nb k) (nb k') (nx m)

/-! ### forms on one group -/
section frm
variable {A : ℕ → Type} (p : ∀ n, A n → Fin 5 → ℝ)
noncomputable def fm (v : Fin 5 → K) (y : Pt A) : K := ∑ l, v l * ev (fun n y => p n y l) y
lemma fm_int (v) : Int (fm p v) := Int.sum _ fun _ _ => (Int.const _).mul ⟨_, fun _ => rfl⟩
lemma fm_lin (v w : Fin 5 → K) (c y) : fm p (v + c • w) y = fm p v y + c * fm p w y := by
  simp only [fm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
/-- unit vectors -/
noncomputable def uu (k : Fin 5) : Fin 5 → K := fun l => if k = l then 1 else 0
lemma fm_uu (k y) : fm p (uu k) y = ev (fun n y => p n y k) y := by simp only [fm, uu, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
lemma fm_neg (v y) : fm p (-v) y = - fm p v y := by simp only [fm, Pi.neg_apply, neg_mul, sum_neg_distrib]
end frm

lemma repK (v : Fin 5 → K) : ∃ f : ℕ → Fin 5 → ℝ, ∀ {A : ℕ → Type} (p : ∀ n, A n → Fin 5 → ℝ) (y : Pt A), fm p v y = ev (fun n y => dot (f n) (p n y)) y := by
  have : ∀ c : K, ∃ f : ℕ → ℝ, ((f : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = c := fun c => by
    induction c using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose f hf using fun j => this (v j)
  refine ⟨fun n j => f j n, fun {A} p y => ?_⟩
  have e : (fun n y => dot (fun j => f j n) (p n y)) = fun n y => f 0 n * p n y 0 + f 1 n * p n y 1 + f 2 n * p n y 2 + f 3 n * p n y 3 + f 4 n * p n y 4 := by
    funext n y; simp only [dot, Fin.sum_univ_five]
  rw [e]
  simp only [fm, Fin.sum_univ_five, ← hf]; rfl

lemma dd_ev {A B C : ℕ → Type} (p : ∀ n, A n → Fin 5 → ℝ) (q : ∀ n, B n → Fin 5 → ℝ) (r : ∀ n, C n → Fin 5 → ℝ) (e : Fin 5) (y : Pt A) (z : Pt B) (w : Pt C) :
    ((fun n => dd e (p n (y n)) (q n (z n)) (r n (w n)) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) =
    d3 (fm p (uu 0) y) (fm q (uu 0) z) (fm r (uu 0) w) (fm p (uu 1) y) (fm q (uu 1) z) (fm r (uu 1) w) (fm p (uu e) y) (fm q (uu e) z) (fm r (uu e) w) := by
  simp only [fm_uu]; rfl

lemma neqv {A : ℕ → Type} {y y' : Pt A} (h : ¬ eqv y y') : ∀ᶠ n in (U : Filter ℕ), y n ≠ y' n := Ultrafilter.eventually_not.mpr h
end Shapes.Loeb
