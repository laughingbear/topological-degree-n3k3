import Bend.Nf2

/-!
# P1099, end of Lemma 1: the numbers `τ`, `ε` are chosen; no members in general position
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

section pick
variable (Z : Size) {A B M : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
variable {π : ∀ n, M n → A n} {ψ : ∀ n, M n → B n} (hA : ∀ n, Fintype.card (A n) ≤ Z.N n) (hB : ∀ n, Fintype.card (B n) ≤ Z.N n)
  (inj : ∀ n m m', π n m = π n m' → ψ n m = ψ n m' → m = m') (hM : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n)

include hA hB inj in
/-- a constant between a function of one corner and a larger function of the other corner -/
lemma pick_hi {S : Set (Pt M)} (mS : MeasurableSet S) (h0 : loeb (uniM Z hM) S ≠ 0) {f : Pt A → K} {g : Pt B → K} (hf : Int f) (hg : Int g) (h : ∀ m ∈ S, f (mp π m) ≤ g (mp ψ m)) (gp : ∀ y, 0 < g y) :
    ∃ c : K, 0 < c ∧ loeb (uniM Z hM) (S ∩ {m | f (mp π m) ≤ c ∧ c ≤ g (mp ψ m)}) ≠ 0 := by
  obtain ⟨c, hc⟩ := quant (uni Z hB) hg
  by_contra hcon; push Not at hcon
  have mE : ∀ l, MeasurableSet {m : Pt M | f (mp π m) ≤ c l ∧ c l ≤ g (mp ψ m)} := fun l => (meas_le (hf.comp π) (Int.const _)).inter (meas_le (Int.const _) (hg.comp ψ))
  let E : Set (Pt M) := S ∩ {m | ∃ l : {l // 0 < c l}, f (mp π m) ≤ c l ∧ c l ≤ g (mp ψ m)}ᶜ
  have mE' : MeasurableSet E := by
    refine mS.inter (MeasurableSet.compl ?_)
    simp only [Set.setOf_exists]; exact MeasurableSet.iUnion fun l => mE l
  have E0 : loeb (uniM Z hM) E = 0 := ((fib Z π ψ hA hB inj hM).null mE').mpr (ae_of_all _ fun a => by
    by_contra h1
    have sup := fib_supp Z hA hB inj hM a
    have h2 : loeb ((fib Z π ψ hA hB inj hM).at a) (E ∩ {m | eqv (mp π m) a}) ≠ 0 := fun hz => h1 (null_ae (sup.and (measure_eq_zero_iff_ae_notMem.mp hz)) fun m hm h => h.2 ⟨hm, h.1⟩)
    have q : Qu (loeb ((fib Z π ψ hA hB inj hM).at a)) (fun m => g (mp ψ m)) c := fun J hJ h2 => hc J hJ fun hz => h2 (nonpos_iff_eq_zero.mp ((fib_le Z hA hB inj hM a (g ⁻¹' J)).trans hz.le))
    obtain ⟨l, h3, m2, hm2, h4⟩ := q.hi h2
    obtain ⟨m, hm⟩ : ∃ m, m ∈ E ∩ {m | eqv (mp π m) a} ∩ {m | c l ≤ g (mp ψ m)} := by
      by_contra hc'; push Not at hc'
      exact h3 (by rw [Set.eq_empty_iff_forall_notMem.mpr hc']; exact measure_empty)
    have e : f (mp π m) = f (mp π m2) := (eqv.trans hm.1.2 hm2.2.symm).ev hf
    exact hm.1.1.2 ⟨⟨l, (gp _).trans_le h4⟩, by rw [e]; exact (h m2 hm2.1.1).trans h4, hm.2⟩)
  refine h0 (null_ae ((measure_eq_zero_iff_ae_notMem.mp E0).and (ae_all_iff.mpr fun l : {l // 0 < c l} => measure_eq_zero_iff_ae_notMem.mp (hcon (c l) l.2))) fun m hm ⟨h1, h2⟩ => ?_)
  refine h1 ⟨hm, fun ⟨l, h3⟩ => h2 l ⟨hm, h3⟩⟩

include hA hB inj in
lemma pick_lo {S : Set (Pt M)} (mS : MeasurableSet S) (h0 : loeb (uniM Z hM) S ≠ 0) {f : Pt A → K} {g : Pt B → K} (hf : Int f) (hg : Int g) (h : ∀ m ∈ S, g (mp ψ m) ≤ f (mp π m)) (gp : ∀ y, 0 < g y) :
    ∃ c : K, 0 < c ∧ loeb (uniM Z hM) (S ∩ {m | g (mp ψ m) ≤ c ∧ c ≤ f (mp π m)}) ≠ 0 := by
  obtain ⟨c, hc⟩ := quant (uni Z hB) hg
  by_contra hcon; push Not at hcon
  have mE : ∀ l, MeasurableSet {m : Pt M | g (mp ψ m) ≤ c l ∧ c l ≤ f (mp π m)} := fun l => (meas_le (hg.comp ψ) (Int.const _)).inter (meas_le (Int.const _) (hf.comp π))
  let E : Set (Pt M) := S ∩ {m | ∃ l : {l // 0 < c l}, g (mp ψ m) ≤ c l ∧ c l ≤ f (mp π m)}ᶜ
  have mE' : MeasurableSet E := by
    refine mS.inter (MeasurableSet.compl ?_)
    simp only [Set.setOf_exists]; exact MeasurableSet.iUnion fun l => mE l
  have E0 : loeb (uniM Z hM) E = 0 := ((fib Z π ψ hA hB inj hM).null mE').mpr (ae_of_all _ fun a => by
    by_contra h1
    have sup := fib_supp Z hA hB inj hM a
    have h2 : loeb ((fib Z π ψ hA hB inj hM).at a) (E ∩ {m | eqv (mp π m) a}) ≠ 0 := fun hz => h1 (null_ae (sup.and (measure_eq_zero_iff_ae_notMem.mp hz)) fun m hm h => h.2 ⟨hm, h.1⟩)
    have q : Qu (loeb ((fib Z π ψ hA hB inj hM).at a)) (fun m => g (mp ψ m)) c := fun J hJ h2 => hc J hJ fun hz => h2 (nonpos_iff_eq_zero.mp ((fib_le Z hA hB inj hM a (g ⁻¹' J)).trans hz.le))
    obtain ⟨l, h3, m2, hm2, h4⟩ := q.lo h2
    obtain ⟨m, hm⟩ : ∃ m, m ∈ E ∩ {m | eqv (mp π m) a} ∩ {m | g (mp ψ m) ≤ c l} := by
      by_contra hc'; push Not at hc'
      exact h3 (by rw [Set.eq_empty_iff_forall_notMem.mpr hc']; exact measure_empty)
    have e : f (mp π m) = f (mp π m2) := (eqv.trans hm.1.2 hm2.2.symm).ev hf
    exact hm.1.1.2 ⟨⟨l, (gp _).trans_le hm.2⟩, hm.2, by rw [e]; exact h4.trans (h m2 hm2.1.1)⟩)
  refine h0 (null_ae ((measure_eq_zero_iff_ae_notMem.mp E0).and (ae_all_iff.mpr fun l : {l // 0 < c l} => measure_eq_zero_iff_ae_notMem.mp (hcon (c l) l.2))) fun m hm ⟨h1, h2⟩ => ?_)
  refine h1 ⟨hm, fun ⟨l, h3⟩ => h2 l ⟨hm, h3⟩⟩
end pick

/-- **the normal form before the numbers `τ`, `ε` are chosen** (`W` = the members that are considered) -/
structure Raw where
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
  bn : ∀ y, fb z1 y ≠ 0
  W : Set (Pt M)
  mW : MeasurableSet W
  W0 : loeb (uniM Z (card_M Z cA cB ab)) W ≠ 0
  ta : ∀ m ∈ W, s (fx z2 (mp x m)) < s (fa z2 (mp a m))
  tb : ∀ m ∈ W, s (1 : K) < s (fb z1 (mp b m) * fx z2 (mp x m))
  cut : ∀ v, ∀ᵐ m ∂(loeb (uniM Z (card_M Z cA cB ab))), m ∈ W → (0 < fa v (mp a m) → 0 < fb v (mp b m) → 0 ≤ fx v (mp x m)) ∧ (fa v (mp a m) < 0 → fb v (mp b m) < 0 → fx v (mp x m) ≤ 0)
  nt : ∀ σ : ArchimedeanClass K, loeb (uniM Z (card_M Z cA cB ab)) (W ∩ {m | s (fx z2 (mp x m)) = σ}) = 0

namespace Raw
attribute [instance] fA fB fX fM nA nB nX nM

/-- **impossible in general position** -/
theorem no (R : Raw) {e h : Fin 5 → K}
    (g1 : ∀ y y' z, ¬ eqv y y' → d3 1 1 (R.fb R.z1 z) (R.fa R.z2 y) (R.fa R.z2 y') 1 (R.fa e y) (R.fa e y') (R.fb e z) ≠ 0)
    (g2 : ∀ y y' z b b' a0, ¬ eqv y y' → ¬ eqv b b' →
      d3 1 1 (R.fb R.z1 z) (R.fa R.z2 y) (R.fa R.z2 y') 1 (R.fa e y) (R.fa e y') (R.fb e z) * d3 (R.fb R.z1 b) (R.fb R.z1 b') 1 1 1 (R.fa R.z2 a0) (R.fb h b) (R.fb h b') (R.fa h a0) ≠
      d3 1 1 (R.fb R.z1 z) (R.fa R.z2 y) (R.fa R.z2 y') 1 (R.fa h y) (R.fa h y') (R.fb h z) * d3 (R.fb R.z1 b) (R.fb R.z1 b') 1 1 1 (R.fa R.z2 a0) (R.fb e b) (R.fb e b') (R.fa e a0)) : False := by
  classical
  have cM := card_M R.Z R.cA R.cB R.ab
  have tp := R.tp
  -- `τ`
  obtain ⟨τ, τ0, h1⟩ := pick_hi R.Z R.cA R.cX (fun n m m' h h' => R.xa n m m' h' h) cM R.mW R.W0 (f := fun y => |R.fa R.z2 y|) (g := R.fx R.z2) (R.ia _).abs (R.ix _) (fun m hm => by
    have := Two.s_lt1 (R.ta m hm) 1
    rw [Nat.cast_one, one_mul, abs_of_pos (tp _)] at this; exact this.le) tp
  let W1 : Set (Pt R.M) := R.W ∩ {m | |R.fa R.z2 (mp R.a m)| ≤ τ ∧ τ ≤ R.fx R.z2 (mp R.x m)}
  have mW1 : MeasurableSet W1 := R.mW.inter ((meas_le ((R.ia _).comp R.a).abs (Int.const _)).inter (meas_le (Int.const _) ((R.ix _).comp R.x)))
  -- `ε`
  obtain ⟨c, c0, h2⟩ := pick_lo R.Z R.cB R.cX (fun n m m' h h' => R.xb n m m' h' h) cM mW1 h1 (f := fun y => 1 / |R.fb R.z1 y|) (g := R.fx R.z2) ((Int.const _).div (R.ib _).abs) (R.ix _) (fun m hm => by
    have := Two.s_lt1 (R.tb m hm.1) 1
    rw [Nat.cast_one, one_mul, abs_one, abs_mul, abs_of_pos (tp _)] at this
    show _ ≤ 1 / |R.fb R.z1 (mp R.b m)|
    rw [le_div_iff₀ (abs_pos.mpr (R.bn _)), mul_comm]; exact this.le) tp
  let W2 : Set (Pt R.M) := W1 ∩ {m | R.fx R.z2 (mp R.x m) ≤ c ∧ c ≤ 1 / |R.fb R.z1 (mp R.b m)|}
  have mW2 : MeasurableSet W2 := mW1.inter ((meas_le ((R.ix _).comp R.x) (Int.const _)).inter (meas_le (Int.const _) ((Int.const 1).div ((R.ib _).comp R.b).abs)))
  let G : Set (Pt R.M) := W2 ∩ ({m | s (R.fx R.z2 (mp R.x m)) = s τ}ᶜ ∩ {m | s (R.fx R.z2 (mp R.x m)) = s c}ᶜ)
  have mG : MeasurableSet G := mW2.inter ((meas_seq ((R.ix _).comp R.x) (Int.const _)).compl.inter (meas_seq ((R.ix _).comp R.x) (Int.const _)).compl)
  have G0 : loeb (uniM R.Z cM) G ≠ 0 := fun hz => h2 (null_ae ((measure_eq_zero_iff_ae_notMem.mp hz).and ((measure_eq_zero_iff_ae_notMem.mp (R.nt (s τ))).and (measure_eq_zero_iff_ae_notMem.mp (R.nt (s c))))) fun m hm ⟨h3, h4, h5⟩ =>
    h3 ⟨hm, fun h6 => h4 ⟨hm.1.1, h6⟩, fun h6 => h5 ⟨hm.1.1, h6⟩⟩)
  let Y : Two := { R with
    G := G
    mG := mG
    τ := τ
    ε := 1 / c
    τ0 := τ0
    ε0 := one_div_pos.mpr c0
    aτ := fun m hm => hm.1.1.2.1
    bε := fun m hm => by
      have h3 : c ≤ 1 / |R.fb R.z1 (mp R.b m)| := hm.1.2.2
      rw [le_div_iff₀ (abs_pos.mpr (R.bn _))] at h3
      rw [le_div_iff₀ c0, mul_comm]; exact h3
    tτ := fun m hm => lt_of_le_of_ne (s_le_of_abs (by rw [abs_of_pos τ0, abs_of_pos (tp _)]; exact hm.1.1.2.2)) hm.2.1
    tε := fun m hm => by
      have h3 : s c < s (R.fx R.z2 (mp R.x m)) := lt_of_le_of_ne (s_le_of_abs (by rw [abs_of_pos c0, abs_of_pos (tp _)]; exact hm.1.2.1)) (Ne.symm hm.2.2)
      rw [← s_mul_lt c0.ne', one_mul, mul_right_comm, one_div_mul_cancel c0.ne', one_mul]; exact h3
    cut := fun v => (R.cut v).mono fun m h hm => h hm.1.1.1
    nt := fun σ => measure_mono_null (Set.inter_subset_inter_left _ fun m hm => hm.1.1.1) (R.nt σ) }
  exact G0 (Two.no_members (Y := Y) (e := e) (h := h) g1 g2)
end Raw
end Shapes.Loeb
