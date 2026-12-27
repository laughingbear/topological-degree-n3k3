import Bend.Lim2

/-!
# P1099, Lemma 1 and the end of the proof: no sequence of normal forms with `n → ∞`
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
attribute [instance] Fn.fA Fn.fB Fn.fX

lemma s_max {x y : K} (hx : 0 < x) (hy : 0 < y) : s (x + y) = min (s x) (s y) := by
  refine le_antisymm (le_min (s_le_of_abs ?_) (s_le_of_abs ?_)) (s_add (min_le_left _ _) (min_le_right _ _))
  · rw [abs_of_pos hx, abs_of_pos (add_pos hx hy)]; linarith
  · rw [abs_of_pos hy, abs_of_pos (add_pos hx hy)]; linarith

/-- **the limit of normal forms** -/
structure Nl where
  Z : Size
  A : ℕ → Type
  B : ℕ → Type
  X : ℕ → Type
  M : ℕ → Type
  [fA : ∀ n, Fintype (A n)]
  [fB : ∀ n, Fintype (B n)]
  [fX : ∀ n, Fintype (X n)]
  [fM : ∀ n, Fintype (M n)]
  [nA : ∀ n, Nonempty (A n)]
  [nB : ∀ n, Nonempty (B n)]
  [nX : ∀ n, Nonempty (X n)]
  [nM : ∀ n, Nonempty (M n)]
  cA : ∀ n, Fintype.card (A n) ≤ Z.N n
  cB : ∀ n, Fintype.card (B n) ≤ Z.N n
  cX : ∀ n, Fintype.card (X n) ≤ Z.N n
  a : ∀ n, M n → A n
  b : ∀ n, M n → B n
  x : ∀ n, M n → X n
  ab : ∀ n m m', a n m = a n m' → b n m = b n m' → m = m'
  ax : ∀ n m m', a n m = a n m' → x n m = x n m' → m = m'
  bx : ∀ n m m', b n m = b n m' → x n m = x n m' → m = m'
  na : ∀ n, A n → Fin 5 → ℝ
  nb : ∀ n, B n → Fin 5 → ℝ
  nx : ∀ n, X n → Fin 5 → ℝ
  a0 : ∀ n i, na n i 0 = 1
  a1 : ∀ n i, na n i 1 < 0
  x0 : ∀ n i, nx n i 0 = 1
  x1 : ∀ n i, 0 < nx n i 1
  b1 : ∀ n i, nb n i 1 = 1
  b0 : ∀ n i, 0 < nb n i 0
  half : ∀ n m, nx n (x n m) 1 - na n (a n m) 1 ≤ 1 / nb n (b n m) 0 - nx n (x n m) 1
  cut : ∀ (g : ℕ → Fin 5 → ℝ) (S : ∀ k, Finset (M k)), (∀ k, ∀ m ∈ S k, 0 < dot (g k) (na k (a k m)) ∧ 0 < dot (g k) (nb k (b k m)) ∧ dot (g k) (nx k (x k m)) < 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (U : Filter ℕ), (#(S k) : ℝ) ≤ ε * (Z.N k : ℝ) ^ 2
  c : ℝ
  c0 : 0 < c
  big : ∀ k, c * (Z.N k : ℝ) ^ 2 ≤ Fintype.card (M k)
  sz : ∀ (D : ℕ → ℝ) (j : ℕ) (S : ∀ k, Finset (M k)), (∀ k, 0 < D k) → (∀ k, ∀ m ∈ S k, D k ≤ j * (nx k (x k m) 1 - na k (a k m) 1) ∧ nx k (x k m) 1 - na k (a k m) 1 ≤ j * D k) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (U : Filter ℕ), (#(S k) : ℝ) ≤ ε * (Z.N k : ℝ) ^ 2
  g1a : ∀ n i i' j, i ≠ i' → dd 2 (na n i) (na n i') (nb n j) ≠ 0
  g2a : ∀ n i i' j k k' m, i ≠ i' → k ≠ k' → dd 2 (na n i) (na n i') (nb n j) * dd 3 (nb n k) (nb n k') (na n m) ≠ dd 3 (na n i) (na n i') (nb n j) * dd 2 (nb n k) (nb n k') (na n m)
  g1x : ∀ n i i' j, i ≠ i' → dd 2 (nx n i) (nx n i') (nb n j) ≠ 0
  g2x : ∀ n i i' j k k' m, i ≠ i' → k ≠ k' → dd 2 (nx n i) (nx n i') (nb n j) * dd 3 (nb n k) (nb n k') (nx n m) ≠ dd 3 (nx n i) (nx n i') (nb n j) * dd 2 (nb n k) (nb n k') (nx n m)

namespace Nl
attribute [instance] fA fB fX fM nA nB nX nM
variable (Y : Nl)
lemma cM (n : ℕ) : Fintype.card (Y.M n) ≤ Y.Z.N n * Y.Z.N n := card_M Y.Z Y.cA Y.cB Y.ab n
noncomputable def μ := loeb (uniM Y.Z Y.cM)
instance : IsFiniteMeasure Y.μ := by unfold μ; infer_instance
noncomputable def t : Pt Y.X → K := fm Y.nx (uu 1)
noncomputable def α : Pt Y.A → K := fm Y.na (-uu 1)
noncomputable def β : Pt Y.B → K := fm Y.nb (uu 0)
lemma it : Int Y.t := fm_int _ _
lemma iα : Int Y.α := fm_int _ _
lemma iβ : Int Y.β := fm_int _ _
lemma tp (y) : 0 < Y.t y := by simp only [t, fm_uu]; exact Germ.coe_pos.mpr (Eventually.of_forall fun k => Y.x1 k (y k))
lemma αp (y) : 0 < Y.α y := by simp only [α, fm_neg, fm_uu]; exact neg_pos.mpr (Germ.coe_lt.mpr (Eventually.of_forall fun k => Y.a1 k (y k)))
lemma βp (y) : 0 < Y.β y := by simp only [β, fm_uu]; exact Germ.coe_pos.mpr (Eventually.of_forall fun k => Y.b0 k (y k))
noncomputable def d (m : Pt Y.M) : K := Y.t (mp Y.x m) + Y.α (mp Y.a m)
def df (k) (m : Y.M k) : ℝ := Y.nx k (Y.x k m) 1 - Y.na k (Y.a k m) 1
lemma dv (m) : Y.d m = ev Y.df m := by
  simp only [d, t, α, fm_neg, fm_uu]; rw [← sub_eq_add_neg]; rfl
lemma idd : Int Y.d := (Y.it.comp Y.x).add (Y.iα.comp Y.a)
lemma dp (m) : 0 < Y.d m := add_pos (Y.tp _) (Y.αp _)
lemma sd (m) : s (Y.d m) = min (s (Y.t (mp Y.x m))) (s (Y.α (mp Y.a m))) := s_max (Y.tp _) (Y.αp _)
lemma dfp (k m) : 0 < Y.df k m := by have := Y.x1 k (Y.x k m); have := Y.a1 k (Y.a k m); unfold df; linarith

open Classical in
lemma real (S : ∀ k, Finset (Y.M k)) : Y.μ.real (int fun k => (S k : Set (Y.M k))) = ulim fun k => (#(S k) : ℝ) / (Y.Z.N k * Y.Z.N k) := by
  unfold μ
  rw [loeb_real]; refine congrArg _ (funext fun k => ?_)
  simp only [cnt, uniM, mem_coe]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_mem_eq_inter, univ_inter]
lemma null (S : ∀ k, Finset (Y.M k)) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (U : Filter ℕ), (#(S k) : ℝ) ≤ ε * (Y.Z.N k : ℝ) ^ 2) : Y.μ (int fun k => (S k : Set (Y.M k))) = 0 := by
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_
  rw [real]; refine ulim_eq (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  have np : (0 : ℝ) < Y.Z.N k := by exact_mod_cast Y.Z.pos k
  have h2 : (#(S k) : ℝ) / (Y.Z.N k * Y.Z.N k) ≤ ε / 2 := by rw [div_le_iff₀ (by positivity), ← sq]; exact hk
  have h3 : (0 : ℝ) ≤ (#(S k) : ℝ) / (Y.Z.N k * Y.Z.N k) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]; linarith

/-- **the sizes of `d` lie in null classes** -/
lemma nd (σ) : Y.μ {m | s (Y.d m) = σ} = 0 := by
  classical
  by_cases he : ∃ m0, s (Y.d m0) = σ
  swap
  · push Not at he; rw [show {m | s (Y.d m) = σ} = ∅ from Set.eq_empty_iff_forall_notMem.mpr he]; exact measure_empty
  obtain ⟨m0, h0⟩ := he
  let S : ℕ → ∀ k, Finset (Y.M k) := fun j k => univ.filter fun m => Y.df k (m0 k) ≤ j * Y.df k m ∧ Y.df k m ≤ j * Y.df k (m0 k)
  have hS : ∀ j, Y.μ (int fun k => (S j k : Set (Y.M k))) = 0 := fun j => Y.null _ (Y.sz (fun k => Y.df k (m0 k)) j _ (fun k => Y.dfp _ _) fun k m hm => (mem_filter.mp hm).2)
  refine measure_mono_null (t := ⋃ j, int fun k => (S j k : Set (Y.M k))) (fun m hm => ?_) (measure_iUnion_null hS)
  have e : s (Y.d m) = s (Y.d m0) := (show s (Y.d m) = σ from hm).trans h0.symm
  have key : ∀ m m', s (Y.d m) = s (Y.d m') → ∃ j : ℕ, Y.d m ≤ j * Y.d m' := fun m m' e => by
    by_contra hc; push Not at hc
    exact absurd e (ne_of_lt (s_lt.mpr fun k => by rw [abs_of_pos (Y.dp _), abs_of_pos (Y.dp _)]; exact hc k))
  obtain ⟨j1, h1⟩ := key m m0 e; obtain ⟨j2, h2⟩ := key m0 m e.symm
  refine Set.mem_iUnion.mpr ⟨max j1 j2, ?_⟩
  have h1 : Y.d m ≤ ((max j1 j2 : ℕ) : K) * Y.d m0 := h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (Y.dp _).le)
  have h2 : Y.d m0 ≤ ((max j1 j2 : ℕ) : K) * Y.d m := h2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (Y.dp _).le)
  rw [dv, dv] at h1 h2
  have h1 := Germ.coe_le.mp h1; have h2 := Germ.coe_le.mp h2
  filter_upwards [h1, h2] with k h3 h4
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h4, h3⟩)

lemma cut1 (v : Fin 5 → K) : ∀ᵐ m ∂Y.μ, ¬ (0 < fm Y.na v (mp Y.a m) ∧ 0 < fm Y.nb v (mp Y.b m) ∧ fm Y.nx v (mp Y.x m) < 0) := by
  classical
  obtain ⟨g, hg⟩ := repK v
  let S : ∀ k, Finset (Y.M k) := fun k => univ.filter fun m => 0 < dot (g k) (Y.na k (Y.a k m)) ∧ 0 < dot (g k) (Y.nb k (Y.b k m)) ∧ dot (g k) (Y.nx k (Y.x k m)) < 0
  have := Y.null S (Y.cut g S fun k m hm => (mem_filter.mp hm).2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm ⟨h1, h2, h3⟩
  rw [hg] at h1 h2 h3
  have h1 := Germ.coe_lt.mp h1; have h2 := Germ.coe_lt.mp h2; have h3 := Germ.coe_lt.mp h3
  refine hm ?_
  filter_upwards [h1, h2, h3] with k q1 q2 q3
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q1, q2, q3⟩)
lemma cut2 (v : Fin 5 → K) : ∀ᵐ m ∂Y.μ, ¬ (0 < fm Y.na v (mp Y.a m) ∧ 0 < fm Y.nb v (mp Y.b m) ∧ fm Y.nx v (mp Y.x m) < 0) ∧
    ¬ (fm Y.na v (mp Y.a m) < 0 ∧ fm Y.nb v (mp Y.b m) < 0 ∧ 0 < fm Y.nx v (mp Y.x m)) := by
  filter_upwards [Y.cut1 v, Y.cut1 (-v)] with m h1 h2
  refine ⟨h1, fun h => h2 ?_⟩
  simp only [fm_neg]; exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

lemma hle (m : Pt Y.M) : s (1 / Y.β (mp Y.b m)) ≤ s (Y.d m) := s_le_of_abs (by
  rw [abs_of_pos (Y.dp _), abs_of_pos (one_div_pos.mpr (Y.βp _))]
  have h1 : Y.d m + Y.t (mp Y.x m) ≤ 1 / Y.β (mp Y.b m) := by
    rw [dv]; simp only [t, β, fm_uu]
    refine Germ.coe_le.mpr (Eventually.of_forall fun k => ?_)
    have := Y.half k (m k)
    show (Y.nx k (Y.x k (m k)) 1 - Y.na k (Y.a k (m k)) 1) + Y.nx k (Y.x k (m k)) 1 ≤ 1 / Y.nb k (Y.b k (m k)) 0
    linarith
  linarith [Y.tp (mp Y.x m)])
lemma all0 : Y.μ Set.univ ≠ 0 := by
  classical
  have e : (int fun k => ((univ : Finset (Y.M k)) : Set (Y.M k))) = Set.univ := by simp only [coe_univ]; exact int_univ
  intro hz
  have h1 := Y.real fun k => univ
  rw [e, Measure.real, hz, ENNReal.toReal_zero] at h1
  have h2 := ulim_spec (f := fun k => (#(univ : Finset (Y.M k)) : ℝ) / (Y.Z.N k * Y.Z.N k)) (C := 1) (Eventually.of_forall fun k => by
    have np : (0 : ℝ) < Y.Z.N k := by exact_mod_cast Y.Z.pos k
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity), card_univ]; exact_mod_cast Y.cM k)
  rw [← h1] at h2
  refine absurd (ge_of_tendsto' h2 fun k => ?_) (not_le.mpr Y.c0)
  have np : (0 : ℝ) < Y.Z.N k := by exact_mod_cast Y.Z.pos k
  rw [card_univ, le_div_iff₀ (by positivity), ← sq]; exact Y.big k

/-- `t` large, `β` larger -/
def W1 : Set (Pt Y.M) := {m | s (Y.t (mp Y.x m)) < s (Y.α (mp Y.a m))} ∩ {m | s (1 / Y.β (mp Y.b m)) < s (Y.t (mp Y.x m))}
def W2 : Set (Pt Y.M) := {m | s (Y.α (mp Y.a m)) < s (Y.t (mp Y.x m))} ∩ {m | s (1 / Y.β (mp Y.b m)) < s (Y.α (mp Y.a m))}
lemma ib : Int fun y => 1 / Y.β y := (Int.const 1).div Y.iβ
lemma mW1 : MeasurableSet Y.W1 := (meas_slt (Y.it.comp Y.x) (Y.iα.comp Y.a)).inter (meas_slt (Y.ib.comp Y.b) (Y.it.comp Y.x))
lemma mW2 : MeasurableSet Y.W2 := (meas_slt (Y.iα.comp Y.a) (Y.it.comp Y.x)).inter (meas_slt (Y.ib.comp Y.b) (Y.iα.comp Y.a))

lemma mt : MeasurableSet {m : Pt Y.M | s (Y.d m) = s (Y.t (mp Y.x m))} := meas_seq Y.idd (Y.it.comp Y.x)
lemma ma : MeasurableSet {m : Pt Y.M | s (Y.d m) = s (Y.α (mp Y.a m))} := meas_seq Y.idd (Y.iα.comp Y.a)
lemma q1 : Y.μ ({m | s (Y.d m) = s (Y.t (mp Y.x m))} ∩ {m | s (Y.t (mp Y.x m)) = s (Y.α (mp Y.a m))}) = 0 := by
  refine same Y.Z (π := Y.x) (ψ := Y.a) (f := Y.t) (g := Y.α) Y.cX Y.cA (fun k m m' h h' => Y.ax k m m' h' h) Y.cM Y.mt Y.it Y.iα (fun y => (Y.αp y).ne') fun σ => ?_
  refine measure_mono_null (t := {m | s (Y.d m) = σ}) (fun m hm => ?_) (Y.nd σ)
  obtain ⟨h1, h2⟩ := hm; rw [Set.mem_setOf_eq] at h1 h2 ⊢; rw [h1, h2]
lemma q2 : Y.μ ({m | s (Y.d m) = s (Y.t (mp Y.x m))} ∩ {m | s (Y.t (mp Y.x m)) = s (1 / Y.β (mp Y.b m))}) = 0 := by
  refine same Y.Z (π := Y.x) (ψ := Y.b) (f := Y.t) (g := fun y => 1 / Y.β y) Y.cX Y.cB (fun k m m' h h' => Y.bx k m m' h' h) Y.cM Y.mt Y.it Y.ib (fun y => (one_div_pos.mpr (Y.βp y)).ne') fun σ => ?_
  refine measure_mono_null (t := {m | s (Y.d m) = σ}) (fun m hm => ?_) (Y.nd σ)
  obtain ⟨h1, h2⟩ := hm; rw [Set.mem_setOf_eq] at h1 h2 ⊢; rw [h1, h2]
lemma q3 : Y.μ ({m | s (Y.d m) = s (Y.α (mp Y.a m))} ∩ {m | s (Y.α (mp Y.a m)) = s (1 / Y.β (mp Y.b m))}) = 0 := by
  refine same Y.Z (π := Y.a) (ψ := Y.b) (f := Y.α) (g := fun y => 1 / Y.β y) Y.cA Y.cB Y.ab Y.cM Y.ma Y.iα Y.ib (fun y => (one_div_pos.mpr (Y.βp y)).ne') fun σ => ?_
  refine measure_mono_null (t := {m | s (Y.d m) = σ}) (fun m hm => ?_) (Y.nd σ)
  obtain ⟨h1, h2⟩ := hm; rw [Set.mem_setOf_eq] at h1 h2 ⊢; rw [h1, h2]

/-- the three sizes differ almost everywhere -/
lemma split : Y.μ Y.W1 ≠ 0 ∨ Y.μ Y.W2 ≠ 0 := by
  have q1 := Y.q1; have q2 := Y.q2; have q3 := Y.q3
  by_contra hc; push Not at hc
  refine Y.all0 (null_ae ((measure_eq_zero_iff_ae_notMem.mp hc.1).and ((measure_eq_zero_iff_ae_notMem.mp hc.2).and ((measure_eq_zero_iff_ae_notMem.mp q1).and ((measure_eq_zero_iff_ae_notMem.mp q2).and (measure_eq_zero_iff_ae_notMem.mp q3))))) fun m _ ⟨h1, h2, h3, h4, h5⟩ => ?_)
  have l := Y.hle m
  rcases lt_trichotomy (s (Y.t (mp Y.x m))) (s (Y.α (mp Y.a m))) with h | h | h
  · have e : s (Y.d m) = s (Y.t (mp Y.x m)) := by rw [sd, min_eq_left h.le]
    rw [e] at l
    exact h1 ⟨h, lt_of_le_of_ne l fun q => h4 ⟨e, q.symm⟩⟩
  · exact h3 ⟨by rw [Set.mem_setOf_eq, sd, h, min_self], h⟩
  · have e : s (Y.d m) = s (Y.α (mp Y.a m)) := by rw [sd, min_eq_right h.le]
    rw [e] at l
    exact h2 ⟨h, lt_of_le_of_ne l fun q => h5 ⟨e, q.symm⟩⟩
lemma inv (m : Pt Y.M) (z : K) (h : s (1 / Y.β (mp Y.b m)) < s z) : s (1 : K) < s (Y.β (mp Y.b m) * z) := by
  have b0 := (Y.βp (mp Y.b m)).ne'
  rw [← s_mul_lt b0, one_div_mul_cancel b0, mul_comm] at h; exact h
lemma na0 (y) : fm Y.na (uu 0) y = 1 := by rw [fm_uu]; exact Germ.coe_eq.mpr (Eventually.of_forall fun k => Y.a0 k (y k))
lemma nx0 (y) : fm Y.nx (uu 0) y = 1 := by rw [fm_uu]; exact Germ.coe_eq.mpr (Eventually.of_forall fun k => Y.x0 k (y k))
lemma nb1 (y) : fm Y.nb (uu 1) y = 1 := by rw [fm_uu]; exact Germ.coe_eq.mpr (Eventually.of_forall fun k => Y.b1 k (y k))

/-- case `t` larger than `α` -/
noncomputable def R1 (h : Y.μ Y.W1 ≠ 0) : Raw where
  Z := Y.Z
  A := Y.A
  B := Y.B
  X := Y.X
  M := Y.M
  cA := Y.cA
  cB := Y.cB
  cX := Y.cX
  a := Y.a
  b := Y.b
  x := Y.x
  ab := Y.ab
  xa := fun k m m' h h' => Y.ax k m m' h' h
  xb := fun k m m' h h' => Y.bx k m m' h' h
  fa := fm Y.na
  fb := fm Y.nb
  fx := fm Y.nx
  ia := fm_int _
  ib := fm_int _
  ix := fm_int _
  la := fm_lin _
  lb := fm_lin _
  lx := fm_lin _
  z1 := uu 0
  z2 := uu 1
  a1 := Y.na0
  b2 := Y.nb1
  x1 := Y.nx0
  tp := Y.tp
  bn := fun y => (Y.βp y).ne'
  W := Y.W1
  mW := Y.mW1
  W0 := h
  ta := fun m hm => by have := hm.1; simp only [α, Set.mem_setOf_eq, fm_neg, s_neg] at this; exact this
  tb := fun m hm => Y.inv m _ hm.2
  cut := fun v => (Y.cut2 v).mono fun m h _ => ⟨fun h1 h2 => not_lt.mp fun h3 => h.1 ⟨h1, h2, h3⟩, fun h1 h2 => not_lt.mp fun h3 => h.2 ⟨h1, h2, h3⟩⟩
  nt := fun σ => measure_mono_null (t := {m | s (Y.d m) = σ}) (fun m hm => by
    rw [Set.mem_setOf_eq, sd, min_eq_left (le_of_lt hm.1.1)]; exact hm.2) (Y.nd σ)

/-- case `α` larger than `t`: the hubs take the place of the corners `a` -/
noncomputable def R2 (h : Y.μ Y.W2 ≠ 0) : Raw where
  Z := Y.Z
  A := Y.X
  B := Y.B
  X := Y.A
  M := Y.M
  cA := Y.cX
  cB := Y.cB
  cX := Y.cA
  a := Y.x
  b := Y.b
  x := Y.a
  ab := fun k m m' h h' => Y.bx k m m' h' h
  xa := Y.ax
  xb := Y.ab
  fa := fm Y.nx
  fb := fun v y => - fm Y.nb v y
  fx := fm Y.na
  ia := fm_int _
  ib := fun v => (fm_int _ _).neg
  ix := fm_int _
  la := fm_lin _
  lb := fun v w c y => by rw [fm_lin]; ring
  lx := fm_lin _
  z1 := uu 0
  z2 := -uu 1
  a1 := Y.nx0
  b2 := fun y => by rw [fm_neg, nb1, neg_neg]
  x1 := Y.na0
  tp := Y.αp
  bn := fun y => neg_ne_zero.mpr (Y.βp y).ne'
  W := Y.W2
  mW := Y.mW2
  W0 := h
  ta := fun m hm => by
    show s (fm Y.na (-uu 1) (mp Y.a m)) < s (fm Y.nx (-uu 1) (mp Y.x m))
    rw [fm_neg Y.nx, s_neg]; exact hm.1
  tb := fun m hm => by rw [neg_mul, s_neg]; exact Y.inv m _ hm.2
  cut := fun v => (Y.cut2 v).mono fun m h _ => ⟨fun h1 h2 => not_lt.mp fun h3 => h.2 ⟨h3, by linarith, h1⟩, fun h1 h2 => not_lt.mp fun h3 => h.1 ⟨h3, by linarith, h1⟩⟩
  nt := fun σ => measure_mono_null (t := {m | s (Y.d m) = σ}) (fun m hm => by
    rw [Set.mem_setOf_eq, sd, min_eq_right (le_of_lt hm.1.1)]; exact hm.2) (Y.nd σ)

lemma no1 (h : Y.μ Y.W1 ≠ 0) : False := by
  refine (Y.R1 h).no (e := uu 2) (h := uu 3) (fun (y y' : Pt Y.A) (z : Pt Y.B) hy => ?_) fun (y y' : Pt Y.A) (z u u' : Pt Y.B) (a0 : Pt Y.A) hy hu => ?_
  · have := dd_ev Y.na Y.na Y.nb 2 y y' z
    rw [na0, na0, nb1] at this
    show d3 1 1 (fm Y.nb (uu 0) z) (fm Y.na (uu 1) y) (fm Y.na (uu 1) y') 1 (fm Y.na (uu 2) y) (fm Y.na (uu 2) y') (fm Y.nb (uu 2) z) ≠ 0
    rw [← this]; intro h1
    obtain ⟨k, h2, h3⟩ := ((neqv hy).and (Germ.coe_eq.mp h1)).exists
    exact Y.g1a _ _ _ _ h2 h3
  · have e1 := dd_ev Y.na Y.na Y.nb 2 y y' z; have e2 := dd_ev Y.nb Y.nb Y.na 3 u u' a0; have e3 := dd_ev Y.na Y.na Y.nb 3 y y' z; have e4 := dd_ev Y.nb Y.nb Y.na 2 u u' a0
    rw [na0, na0, nb1] at e1 e3; rw [na0, nb1, nb1] at e2 e4
    show d3 1 1 (fm Y.nb (uu 0) z) (fm Y.na (uu 1) y) (fm Y.na (uu 1) y') 1 (fm Y.na (uu 2) y) (fm Y.na (uu 2) y') (fm Y.nb (uu 2) z) * d3 (fm Y.nb (uu 0) u) (fm Y.nb (uu 0) u') 1 1 1 (fm Y.na (uu 1) a0) (fm Y.nb (uu 3) u) (fm Y.nb (uu 3) u') (fm Y.na (uu 3) a0) ≠
      d3 1 1 (fm Y.nb (uu 0) z) (fm Y.na (uu 1) y) (fm Y.na (uu 1) y') 1 (fm Y.na (uu 3) y) (fm Y.na (uu 3) y') (fm Y.nb (uu 3) z) * d3 (fm Y.nb (uu 0) u) (fm Y.nb (uu 0) u') 1 1 1 (fm Y.na (uu 1) a0) (fm Y.nb (uu 2) u) (fm Y.nb (uu 2) u') (fm Y.na (uu 2) a0)
    rw [← e1, ← e2, ← e3, ← e4]; intro h1
    obtain ⟨k, h2, h3, h4⟩ := ((neqv hy).and ((neqv hu).and (Germ.coe_eq.mp h1))).exists
    exact Y.g2a _ _ _ _ _ _ _ h2 h3 h4

lemma no2 (h : Y.μ Y.W2 ≠ 0) : False := by
  refine (Y.R2 h).no (e := uu 2) (h := uu 3) (fun (y y' : Pt Y.X) (z : Pt Y.B) hy => ?_) fun (y y' : Pt Y.X) (z u u' : Pt Y.B) (a0 : Pt Y.X) hy hu => ?_
  · have := dd_ev Y.nx Y.nx Y.nb 2 y y' z
    rw [nx0, nx0, nb1] at this
    show d3 1 1 (-fm Y.nb (uu 0) z) (fm Y.nx (-uu 1) y) (fm Y.nx (-uu 1) y') 1 (fm Y.nx (uu 2) y) (fm Y.nx (uu 2) y') (-fm Y.nb (uu 2) z) ≠ 0
    rw [fm_neg, fm_neg]; intro h1
    have h1 := this.trans (Eq.trans (by unfold d3; ring) h1)
    obtain ⟨k, h2, h3⟩ := ((neqv hy).and (Germ.coe_eq.mp h1)).exists
    exact Y.g1x _ _ _ _ h2 h3
  · have e1 := dd_ev Y.nx Y.nx Y.nb 2 y y' z; have e2 := dd_ev Y.nb Y.nb Y.nx 3 u u' a0; have e3 := dd_ev Y.nx Y.nx Y.nb 3 y y' z; have e4 := dd_ev Y.nb Y.nb Y.nx 2 u u' a0
    rw [nx0, nx0, nb1] at e1 e3; rw [nx0, nb1, nb1] at e2 e4
    show d3 1 1 (-fm Y.nb (uu 0) z) (fm Y.nx (-uu 1) y) (fm Y.nx (-uu 1) y') 1 (fm Y.nx (uu 2) y) (fm Y.nx (uu 2) y') (-fm Y.nb (uu 2) z) * d3 (-fm Y.nb (uu 0) u) (-fm Y.nb (uu 0) u') 1 1 1 (fm Y.nx (-uu 1) a0) (-fm Y.nb (uu 3) u) (-fm Y.nb (uu 3) u') (fm Y.nx (uu 3) a0) ≠
      d3 1 1 (-fm Y.nb (uu 0) z) (fm Y.nx (-uu 1) y) (fm Y.nx (-uu 1) y') 1 (fm Y.nx (uu 3) y) (fm Y.nx (uu 3) y') (-fm Y.nb (uu 3) z) * d3 (-fm Y.nb (uu 0) u) (-fm Y.nb (uu 0) u') 1 1 1 (fm Y.nx (-uu 1) a0) (-fm Y.nb (uu 2) u) (-fm Y.nb (uu 2) u') (fm Y.nx (uu 2) a0)
    simp only [fm_neg]; intro h1
    have h2 : d3 1 1 (fm Y.nb (uu 0) z) (fm Y.nx (uu 1) y) (fm Y.nx (uu 1) y') 1 (fm Y.nx (uu 2) y) (fm Y.nx (uu 2) y') (fm Y.nb (uu 2) z) * d3 (fm Y.nb (uu 0) u) (fm Y.nb (uu 0) u') 1 1 1 (fm Y.nx (uu 1) a0) (fm Y.nb (uu 3) u) (fm Y.nb (uu 3) u') (fm Y.nx (uu 3) a0) =
      d3 1 1 (fm Y.nb (uu 0) z) (fm Y.nx (uu 1) y) (fm Y.nx (uu 1) y') 1 (fm Y.nx (uu 3) y) (fm Y.nx (uu 3) y') (fm Y.nb (uu 3) z) * d3 (fm Y.nb (uu 0) u) (fm Y.nb (uu 0) u') 1 1 1 (fm Y.nx (uu 1) a0) (fm Y.nb (uu 2) u) (fm Y.nb (uu 2) u') (fm Y.nx (uu 2) a0) := by
      have p : ∀ a b c d e f g : K, d3 1 1 (-a) (-b) (-c) 1 d e (-f) = d3 1 1 a b c 1 d e f := fun a b c d e f g => by unfold d3; ring
      have q : ∀ a b c d e f : K, d3 (-a) (-b) 1 1 1 (-c) (-d) (-e) f = d3 a b 1 1 1 c d e f * (-1) := fun a b c d e f => by unfold d3; ring
      rw [p _ _ _ _ _ _ 0, p _ _ _ _ _ _ 0, q, q] at h1; linear_combination -h1
    rw [← e1, ← e2, ← e3, ← e4] at h2
    obtain ⟨k, h3, h4, h5⟩ := ((neqv hy).and ((neqv hu).and (Germ.coe_eq.mp h2))).exists
    exact Y.g2x _ _ _ _ _ _ _ h3 h4 h5

theorem no (Y : Nl) : False := Y.split.elim Y.no1 Y.no2
end Nl

/-- **no sequence of normal forms** -/
theorem no_fn {f : ℕ → ℝ} (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) {c : ℝ} (c0 : 0 < c) (E : ∀ k, Fn f c k) : False := by
  classical
  have nM : ∀ k, Nonempty {m // m ∈ (E k).F} := fun k => by
    have h := (E k).big
    have np : (0 : ℝ) < (E k).n := by exact_mod_cast (E k).np
    have : 0 < #(E k).F := by have : (0 : ℝ) < #(E k).F := lt_of_lt_of_le (by positivity) h; exact_mod_cast this
    obtain ⟨m, hm⟩ := card_pos.mp this; exact ⟨⟨m, hm⟩⟩
  have mc : ∀ k (S : Finset {m // m ∈ (E k).F}), (#S : ℝ) = #(S.map (Function.Embedding.subtype _)) := fun k S => by rw [card_map]
  have ms : ∀ k (S : Finset {m // m ∈ (E k).F}), S.map (Function.Embedding.subtype _) ⊆ (E k).F := fun k S m hm => by obtain ⟨m', _, rfl⟩ := mem_map.mp hm; exact m'.2
  exact Nl.no {
    Z := ⟨fun k => (E k).n, fun k => (E k).np, tendsto_atTop_mono (fun k => (E k).kn) tendsto_id⟩
    A := fun k => (E k).A
    B := fun k => (E k).B
    X := fun k => (E k).X
    M := fun k => {m // m ∈ (E k).F}
    nM := nM
    nA := fun k => (nM k).map fun m => m.1.1
    nB := fun k => (nM k).map fun m => m.1.2.1
    nX := fun k => (nM k).map fun m => m.1.2.2
    cA := fun k => (E k).cA
    cB := fun k => (E k).cB
    cX := fun k => (E k).cX
    a := fun k m => m.1.1
    b := fun k m => m.1.2.1
    x := fun k m => m.1.2.2
    ab := fun k m m' h h' => Subtype.ext ((E k).ab _ m.2 _ m'.2 h h')
    ax := fun k m m' h h' => Subtype.ext ((E k).ax _ m.2 _ m'.2 h h')
    bx := fun k m m' h h' => Subtype.ext ((E k).bx _ m.2 _ m'.2 h h')
    na := fun k => (E k).na
    nb := fun k => (E k).nb
    nx := fun k => (E k).nx
    a0 := fun k => (E k).a0
    a1 := fun k => (E k).a1
    x0 := fun k => (E k).x0
    x1 := fun k => (E k).x1
    b1 := fun k => (E k).b1
    b0 := fun k => (E k).b0
    half := fun k m => (E k).half _ m.2
    cut := fun g S hS ε hε => by
      obtain ⟨n0, h0⟩ := hf ε hε
      filter_upwards [U_le (eventually_ge_atTop n0)] with k hk
      rw [mc]
      refine ((E k).cut (g k) _ (ms k _) fun m hm => ?_).trans (h0 _ (hk.trans (E k).kn))
      obtain ⟨m', h1, rfl⟩ := mem_map.mp hm; exact hS k _ h1
    c := c
    c0 := c0
    big := fun k => (E k).big.trans (le_of_eq (by rw [Fintype.card_coe]))
    sz := fun D j S hD hS ε hε => by
      obtain ⟨i0, hi⟩ := exists_nat_gt (1 / ε)
      obtain ⟨i, i1, i2, i3⟩ : ∃ i : ℕ, i0 ≤ i ∧ j ≤ i ∧ 1 ≤ i := ⟨max i0 (max j 1), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
      filter_upwards [U_le (eventually_ge_atTop i)] with k hk
      have ji : (j : ℝ) ≤ i := by exact_mod_cast i2
      have h1 := (E k).sz i i3 hk (D k) (hD k) _ (ms k (S k)) fun m hm => by
        obtain ⟨m', h1, rfl⟩ := mem_map.mp hm
        obtain ⟨h2, h3⟩ := hS k m' h1
        have := (E k).x1 m'.1.2.2; have := (E k).a1 m'.1.1
        exact ⟨h2.trans (mul_le_mul_of_nonneg_right ji (by linarith)), h3.trans (mul_le_mul_of_nonneg_right ji (hD k).le)⟩
      rw [← mc] at h1
      have h4 : 1 / ε < i := hi.trans_le (by exact_mod_cast i1)
      rw [div_lt_iff₀ hε] at h4
      show (#(S k) : ℝ) ≤ ε * ((E k).n : ℝ) ^ 2
      have h5 : (0 : ℝ) ≤ #(S k) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
    g1a := fun k => (E k).g1a
    g2a := fun k => (E k).g2a
    g1x := fun k => (E k).g1x
    g2x := fun k => (E k).g2x }
end Shapes.Loeb
