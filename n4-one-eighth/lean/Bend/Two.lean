import Bend.Ctx21

/-!
# P1088, P1099: the normal form (N) in the limit, both sides bent, symmetric in `a` and `b`; quantiles at one hub
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- **the normal form**: `a = (1, a2, p)`, `b = (b1, 1, q)`, `x = (1, t, w)`, `|a2| ≤ τ`, `|b1| ≤ ε`, `τ ≪ t ≪ 1/ε`, the sizes of `t` lie in null classes; (Cut).
`G` = the members that are considered. -/
structure Two where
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
  xa : ∀ n m m', x n m = x n m' → a n m = a n m' → m = m'
  xb : ∀ n m m', x n m = x n m' → b n m = b n m' → m = m'
  fa : (Fin 5 → K) → Pt A → K
  fb : (Fin 5 → K) → Pt B → K
  fx : (Fin 5 → K) → Pt X → K
  ia : ∀ v, Int (fa v)
  ib : ∀ v, Int (fb v)
  ix : ∀ v, Int (fx v)
  la : ∀ v w c y, fa (v + c • w) y = fa v y + c * fa w y
  lb : ∀ v w c y, fb (v + c • w) y = fb v y + c * fb w y
  lx : ∀ v w c y, fx (v + c • w) y = fx v y + c * fx w y
  z1 : Fin 5 → K
  z2 : Fin 5 → K
  a1 : ∀ y, fa z1 y = 1
  b2 : ∀ y, fb z2 y = 1
  x1 : ∀ y, fx z1 y = 1
  tp : ∀ y, 0 < fx z2 y
  G : Set (Pt M)
  mG : MeasurableSet G
  τ : K
  ε : K
  τ0 : 0 < τ
  ε0 : 0 < ε
  aτ : ∀ m ∈ G, |fa z2 (mp a m)| ≤ τ
  bε : ∀ m ∈ G, |fb z1 (mp b m)| ≤ ε
  tτ : ∀ m ∈ G, s (fx z2 (mp x m)) < s τ
  tε : ∀ m ∈ G, s (1 : K) < s (ε * fx z2 (mp x m))
  cut : ∀ v, ∀ᵐ m ∂(loeb (uniM Z (card_M Z cA cB ab))), m ∈ G → (0 < fa v (mp a m) → 0 < fb v (mp b m) → 0 ≤ fx v (mp x m)) ∧ (fa v (mp a m) < 0 → fb v (mp b m) < 0 → fx v (mp x m) ≤ 0)
  nt : ∀ σ : ArchimedeanClass K, loeb (uniM Z (card_M Z cA cB ab)) (G ∩ {m | s (fx z2 (mp x m)) = σ}) = 0

namespace Two
attribute [instance] fA fB fX fM nA nB nX nM
variable (Y : Two)

lemma cM (n : ℕ) : Fintype.card (Y.M n) ≤ Y.Z.N n * Y.Z.N n := card_M Y.Z Y.cA Y.cB Y.ab n
noncomputable def mA := loeb (uni Y.Z Y.cA)
noncomputable def mB := loeb (uni Y.Z Y.cB)
noncomputable def mX := loeb (uni Y.Z Y.cX)
noncomputable def mM := loeb (uniM Y.Z Y.cM)
instance : IsFiniteMeasure Y.mA := by unfold mA; infer_instance
instance : IsFiniteMeasure Y.mB := by unfold mB; infer_instance
instance : IsFiniteMeasure Y.mX := by unfold mX; infer_instance
instance : IsFiniteMeasure Y.mM := by unfold mM; infer_instance
def pA (m : Pt Y.M) : Pt Y.A := mp Y.a m
def pB (m : Pt Y.M) : Pt Y.B := mp Y.b m
def pX (m : Pt Y.M) : Pt Y.X := mp Y.x m
/-- `a2`, `b1`, `t` -/
noncomputable def a2 : Pt Y.A → K := Y.fa Y.z2
noncomputable def b1 : Pt Y.B → K := Y.fb Y.z1
noncomputable def t : Pt Y.X → K := Y.fx Y.z2

/-- the members at a hub -/
noncomputable def H : Slices (uniM Y.Z Y.cM) (uni Y.Z Y.cX) := fib Y.Z Y.x Y.a Y.cX Y.cA Y.xa Y.cM
noncomputable def kx (x : Pt Y.X) : Measure (Pt Y.M) := loeb (Y.H.at x)
instance (x) : IsFiniteMeasure (Y.kx x) := by unfold kx; infer_instance
lemma kx_at (x : Pt Y.X) : ∀ᵐ m ∂Y.kx x, eqv (Y.pX m) x := fib_supp Y.Z Y.cX Y.cA Y.xa Y.cM x
lemma kx_a (x : Pt Y.X) (T : Set (Pt Y.A)) : Y.kx x (Y.pA ⁻¹' T) ≤ Y.mA T := fib_le Y.Z Y.cX Y.cA Y.xa Y.cM x T
lemma kx_b (x : Pt Y.X) (T : Set (Pt Y.B)) : Y.kx x (Y.pB ⁻¹' T) ≤ Y.mB T := fib_le Y.Z Y.cX Y.cB Y.xb Y.cM x T
lemma kx_cg {x x' : Pt Y.X} (h : eqv x x') : Y.kx x = Y.kx x' := fib_congr Y.Z Y.cX Y.cA Y.xa Y.cM h
lemma pull_x0 {T : Set (Pt Y.X)} (h : Y.mX T = 0) : Y.mM (Y.pX ⁻¹' T) = 0 := nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA Y.xa Y.cM T).trans_eq h)
lemma ae_kx {P : Pt Y.M → Prop} (h : ∀ᵐ m ∂Y.mM, P m) : ∀ᵐ x ∂Y.mX, ∀ᵐ m ∂Y.kx x, P m := Y.H.ae h
lemma of_kx {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h : ∀ᵐ x ∂Y.mX, Y.kx x E = 0) : Y.mM E = 0 := (Y.H.null hE).mpr h

/-- **`a` and `b` exchanged** -/
noncomputable def swap : Two where
  Z := Y.Z
  A := Y.B
  B := Y.A
  X := Y.X
  M := Y.M
  cA := Y.cB
  cB := Y.cA
  cX := Y.cX
  a := Y.b
  b := Y.a
  x := Y.x
  ab := fun n m m' h h' => Y.ab n m m' h' h
  xa := Y.xb
  xb := Y.xa
  fa := Y.fb
  fb := Y.fa
  fx := fun v y => Y.fx v y / Y.fx Y.z2 y
  ia := Y.ib
  ib := Y.ia
  ix := fun v => (Y.ix v).div (Y.ix _)
  la := Y.lb
  lb := Y.la
  lx := fun v w c y => by simp only [Y.lx]; ring
  z1 := Y.z2
  z2 := Y.z1
  a1 := Y.b2
  b2 := Y.a1
  x1 := fun y => div_self (Y.tp y).ne'
  tp := fun y => by rw [Y.x1]; exact one_div_pos.mpr (Y.tp y)
  G := Y.G
  mG := Y.mG
  τ := Y.ε
  ε := Y.τ
  τ0 := Y.ε0
  ε0 := Y.τ0
  aτ := Y.bε
  bε := Y.aτ
  tτ := fun m hm => by
    have t0 := (Y.tp (mp Y.x m)).ne'
    rw [Y.x1, ← s_mul_lt t0, one_div_mul_cancel t0]; exact Y.tε m hm
  tε := fun m hm => by
    have t0 := (Y.tp (mp Y.x m)).ne'
    rw [Y.x1, ← s_mul_lt t0, mul_assoc, one_div_mul_cancel t0, one_mul, mul_one]; exact Y.tτ m hm
  cut := fun v => by
    filter_upwards [Y.cut v] with m h hm
    have t0 := Y.tp (mp Y.x m)
    exact ⟨fun h1 h2 => div_nonneg ((h hm).1 h2 h1) t0.le, fun h1 h2 => div_nonpos_of_nonpos_of_nonneg ((h hm).2 h2 h1) t0.le⟩
  nt := fun σ => by
    by_cases hσ : ∃ z : K, z ≠ 0 ∧ s z = σ
    · obtain ⟨z, z0, rfl⟩ := hσ
      refine measure_mono_null (t := Y.G ∩ {m | s (Y.fx Y.z2 (mp Y.x m)) = s (1 / z)}) (fun m hm => ⟨hm.1, ?_⟩) (Y.nt (s (1 / z)))
      have t0 := (Y.tp (mp Y.x m)).ne'
      have h : s (Y.fx Y.z1 (mp Y.x m) / Y.fx Y.z2 (mp Y.x m)) = s z := hm.2
      rw [Y.x1] at h
      show s (Y.fx Y.z2 (mp Y.x m)) = s (1 / z)
      rw [← s_mul_eq z0, one_div_mul_cancel z0, mul_comm, ← s_mul_eq (one_div_ne_zero t0), one_mul, mul_assoc, mul_one_div_cancel t0, mul_one]; exact h.symm
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro m ⟨_, hm⟩
      refine hσ ⟨Y.fx Y.z1 (mp Y.x m) / Y.fx Y.z2 (mp Y.x m), ?_, hm⟩
      rw [Y.x1]; exact one_div_ne_zero (Y.tp _).ne'

lemma swap_kx (x : Pt Y.X) : Y.swap.kx x = Y.kx x := rfl
lemma swap_t (x : Pt Y.X) : Y.swap.t x = 1 / Y.t x := by show Y.fx Y.z1 x / Y.fx Y.z2 x = _; rw [Y.x1]; rfl
end Two

/-! ### quantiles -/
section qu
variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] {μ : Measure (Pt A)} {g : Pt A → K} {c : ℕ → K}

/-- in a set that is not null a quantile lies between two values -/
lemma Qu.btw (h : Qu μ g c) {H : Set (Pt A)} (h0 : μ H ≠ 0) : ∃ m1 ∈ H, ∃ m2 ∈ H, ∃ l, g m1 ≤ c l ∧ c l ≤ g m2 := by
  let J : Set K := {z | ∃ m1 ∈ H, ∃ m2 ∈ H, g m1 ≤ z ∧ z ≤ g m2}
  have oc : J.OrdConnected := ⟨fun z ⟨m1, h1, _, _, h3, _⟩ w ⟨_, _, m4, h4, _, h6⟩ y hy => ⟨m1, h1, m4, h4, h3.trans hy.1, hy.2.trans h6⟩⟩
  obtain ⟨l, m1, h1, m2, h2, h3, h4⟩ := h J oc fun hz => h0 (measure_mono_null (show H ⊆ g ⁻¹' J from fun m hm => ⟨m, hm, m, hm, le_rfl, le_rfl⟩) hz)
  exact ⟨m1, h1, m2, h2, l, h3, h4⟩

/-- many values below a quantile that is not larger than some value -/
lemma Qu.lo (h : Qu μ g c) {H : Set (Pt A)} (h0 : μ H ≠ 0) : ∃ l, μ (H ∩ {m | g m ≤ c l}) ≠ 0 ∧ ∃ m ∈ H, c l ≤ g m := by
  by_contra hc; push Not at hc
  let N : Set (Pt A) := ⋃ l : {l // ∃ m ∈ H, c l ≤ g m}, H ∩ {m | g m ≤ c l}
  have hN : μ N = 0 := measure_iUnion_null fun l => by
    by_contra h1
    obtain ⟨m, hm, h2⟩ := l.2
    exact absurd h2 (not_le.mpr (hc l h1 m hm))
  obtain ⟨m1, k1, m2, k2, l, k3, k4⟩ := h.btw (H := H \ N) (by rwa [measure_sdiff_null hN])
  exact k1.2 (Set.mem_iUnion.mpr ⟨⟨l, m2, k2.1, k4⟩, k1.1, k3⟩)
/-- many values above a quantile that is not smaller than some value -/
lemma Qu.hi (h : Qu μ g c) {H : Set (Pt A)} (h0 : μ H ≠ 0) : ∃ l, μ (H ∩ {m | c l ≤ g m}) ≠ 0 ∧ ∃ m ∈ H, g m ≤ c l := by
  by_contra hc; push Not at hc
  let N : Set (Pt A) := ⋃ l : {l // ∃ m ∈ H, g m ≤ c l}, H ∩ {m | c l ≤ g m}
  have hN : μ N = 0 := measure_iUnion_null fun l => by
    by_contra h1
    obtain ⟨m, hm, h2⟩ := l.2
    exact absurd h2 (not_le.mpr (hc l h1 m hm))
  obtain ⟨m1, k1, m2, k2, l, k3, k4⟩ := h.btw (H := H \ N) (by rwa [measure_sdiff_null hN])
  exact k2.2 (Set.mem_iUnion.mpr ⟨⟨l, m1, k1.1, k3⟩, k2.1, k4⟩)
/-- the size of a non-null class is the size of a quantile -/
lemma Qu.cl (h : Qu μ (fun a => |g a|) c) {σ : ArchimedeanClass K} (hσ : σ ≠ ⊤) (h0 : μ {a | s (g a) = σ} ≠ 0) : ∃ l, s (c l) = σ := by
  obtain ⟨l, hl⟩ := h.shell 0 hσ (by simpa only [sub_zero, ArchimedeanClass.mk_abs] using h0)
  exact ⟨l, by rwa [sub_zero] at hl⟩
end qu

/-- a non-zero internal function on a finite set has a positive lower bound for its non-zero sizes -/
lemma tiny {A : ℕ → Type} [∀ n, Fintype (A n)] {g : Pt A → K} (hg : Int g) : ∃ η : K, 0 < η ∧ ∀ y, g y ≠ 0 → s (g y) < s η := by
  classical
  obtain ⟨f, hf⟩ := hg
  have : ∀ n, ∃ e : ℝ, 0 < e ∧ ∀ y, f n y ≠ 0 → e ≤ |f n y| := fun n => by
    by_cases h : ((univ : Finset (A n)).filter fun y => f n y ≠ 0).Nonempty
    · obtain ⟨y0, h1, h2⟩ := exists_min_image _ (fun y => |f n y|) h
      exact ⟨|f n y0|, abs_pos.mpr (mem_filter.mp h1).2, fun y hy => h2 y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
    · exact ⟨1, one_pos, fun y hy => absurd ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩ h⟩
  choose e e0 he using this
  refine ⟨((fun n => e n / (n + 1) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ), Germ.coe_pos.mpr (Eventually.of_forall fun n => div_pos (e0 n) (by positivity)), fun y hy => s_lt.mpr fun k => ?_⟩
  rw [hf] at hy ⊢
  have h1 : ∀ᶠ n in (U : Filter ℕ), f n (y n) ≠ 0 := by
    by_contra h2
    refine hy (Germ.coe_eq.mpr ?_)
    filter_upwards [Ultrafilter.eventually_not.mpr h2] with n hn using not_not.mp hn
  refine Germ.coe_lt.mpr ?_
  filter_upwards [h1, U_le (eventually_ge_atTop k)] with n h2 h3
  have p : (0 : ℝ) < n + 1 := by positivity
  show (k : ℝ) * |e n / (n + 1)| < |f n (y n)|
  rw [abs_of_pos (div_pos (e0 n) p)]
  have h4 : (k : ℝ) ≤ n := by exact_mod_cast h3
  calc (k : ℝ) * (e n / (n + 1)) = e n * (k / (n + 1)) := by ring
    _ < e n * 1 := mul_lt_mul_of_pos_left ((div_lt_one p).mpr (by linarith)) (e0 n)
    _ ≤ _ := by rw [mul_one]; exact he n _ h2
end Shapes.Loeb
