import Bend.UPTabC
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Polynomial

/-!
# P1128, part (3): the Z table is impossible without any condition of general position, and with shared hubs
-/
open Finset Filter Topology
open Shapes.Grid
set_option maxRecDepth 100000
namespace Shapes.UP

def e1 : Grid.V5 := ![0, 0, 0, 1, 0]
def e2 : Grid.V5 := ![0, 0, 0, 0, 1]
/-- point of the moment curve -/
def mo (k : ℝ) : Grid.V5 := ![1, k, k ^ 2, k ^ 3, k ^ 4]
def W (c : ℕ) : Grid.V5 := if c < 20 then mo (c + 1) else if c = 20 then e1 else e2

lemma mo5 (a b c d e : ℝ) : E5 (mo a) (mo b) (mo c) (mo d) (mo e) =
    (b - a) * (c - a) * (d - a) * (e - a) * (c - b) * (d - b) * (e - b) * (d - c) * (e - c) * (e - d) := by
  simp only [E5_eq, m3, mo]; simp; ring
lemma mo4a (a b c d : ℝ) : E5 (mo a) (mo b) (mo c) (mo d) e1 = - ((b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) * (a + b + c + d)) := by
  simp only [E5_eq, m3, mo, e1]; simp; ring
lemma mo4b (a b c d : ℝ) : E5 (mo a) (mo b) (mo c) (mo d) e2 = (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) := by
  simp only [E5_eq, m3, mo, e2]; simp; ring
lemma mo3 (a b c : ℝ) : E5 (mo a) (mo b) (mo c) e1 e2 = (b - a) * (c - a) * (c - b) := by
  simp only [E5_eq, m3, mo, e1, e2]; simp; ring

lemma W_ne {a b c d e : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < 22) : E5 (W a) (W b) (W c) (W d) (W e) ≠ 0 := by
  have s : ∀ {i j : ℕ}, i < j → ((j : ℝ) + 1) - (i + 1) ≠ 0 := fun {i j} h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    intro h; linarith
  have lo : ∀ i < 20, W i = mo (i + 1) := fun i hi => by simp [W, hi]
  have w20 : W 20 = e1 := by simp [W]
  have w21 : W 21 = e2 := by simp [W]
  rw [lo a (by omega), lo b (by omega), lo c (by omega)]
  have ab := s h1; have ac := s (h1.trans h2); have ad := s ((h1.trans h2).trans h3); have ae := s (((h1.trans h2).trans h3).trans h4)
  have bc := s h2; have bd := s (h2.trans h3); have be := s ((h2.trans h3).trans h4)
  have cd := s h3; have ce := s (h3.trans h4); have de := s h4
  by_cases he : e < 20
  · rw [lo d (by omega), lo e he, mo5]
    simp only [mul_ne_zero_iff]; tauto
  by_cases hd : d < 20
  · rw [lo d hd]
    obtain rfl | rfl : e = 20 ∨ e = 21 := by omega
    · rw [w20, mo4a]
      have : ((a : ℝ) + 1) + (b + 1) + (c + 1) + (d + 1) ≠ 0 := by positivity
      rw [neg_ne_zero]; simp only [mul_ne_zero_iff]; tauto
    · rw [w21, mo4b]; simp only [mul_ne_zero_iff]; tauto
  · obtain rfl : d = 20 := by omega
    obtain rfl : e = 21 := by omega
    rw [w20, w21, mo3]; simp only [mul_ne_zero_iff]; tauto

/-- the points moved a little -/
def mvL (L : ℕ → Grid.V5) (ε : ℝ) (c : ℕ) : Grid.V5 := fun i => (1 - ε) * L c i + ε * W c i

lemma E5_an {u v w x y : ℝ → Grid.V5} (hu : ∀ i, AnalyticOnNhd ℝ (fun r => u r i) Set.univ) (hv : ∀ i, AnalyticOnNhd ℝ (fun r => v r i) Set.univ)
    (hw : ∀ i, AnalyticOnNhd ℝ (fun r => w r i) Set.univ) (hx : ∀ i, AnalyticOnNhd ℝ (fun r => x r i) Set.univ)
    (hy : ∀ i, AnalyticOnNhd ℝ (fun r => y r i) Set.univ) : AnalyticOnNhd ℝ (fun r => E5 (u r) (v r) (w r) (x r) (y r)) Set.univ := by
  simp only [E5_eq, m3]
  fun_prop

lemma mv_an (L : ℕ → Grid.V5) (c : ℕ) (i : Fin 5) : AnalyticOnNhd ℝ (fun r => mvL L r c i) Set.univ := by
  unfold mvL; fun_prop

/-- an analytic function that is not 0 at 1 has no zeros near 0 except perhaps 0 -/
lemma an_ne {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f Set.univ) (h1 : f 1 ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≠ 0 := by
  rcases (h 0 trivial).eventually_eq_zero_or_eventually_ne_zero with k | k
  · exact absurd (h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) k (Set.mem_univ 1)) h1
  · exact k.filter_mono (nhdsWithin_mono (0 : ℝ) (fun r (hr : r ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hr : r ≠ 0)))

lemma mv_ne (L : ℕ → Grid.V5) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b c d e : Fin 22, a < b → b < c → c < d → d < e →
    E5 (mvL L r a) (mvL L r b) (mvL L r c) (mvL L r d) (mvL L r e) ≠ 0 := by
  simp only [eventually_all]
  intro a b c d e h1 h2 h3 h4
  refine an_ne (E5_an (mv_an L a) (mv_an L b) (mv_an L c) (mv_an L d) (mv_an L e)) ?_
  have : ∀ c, mvL L 1 c = W c := fun c => by funext i; simp [mvL]
  simp only [this]
  exact W_ne h1 h2 h3 h4 e.2

lemma chi5 {L : ℕ → Grid.V5} (h : ∀ a b c d e : Fin 22, a < b → b < c → c < d → d < e → E5 (L a) (L b) (L c) (L d) (L e) ≠ 0) : Chi (d5 L) 5 22 := by
  refine Chi.mk' (d5_swap L) (fun l h1 h2 h3 => ?_) fun A a b c d hA => ?_
  · obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, l = [a, b, c, d, e] := by
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, l⟩⟩⟩⟩⟩⟩ <;> simp at h2
      exact ⟨a, b, c, d, e, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at h1 h3
    obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h1
    exact h ⟨a, h3.1⟩ ⟨b, h3.2.1⟩ ⟨c, h3.2.2.1⟩ ⟨d, h3.2.2.2.1⟩ ⟨e, h3.2.2.2.2⟩ ab bc cd de
  · obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp (by omega : A.length = 3)
    exact GP5 (L u) (L v) (L w) (L a) (L b) (L c) (L d)

/-- the form that is 0 at `a, x, b` and at `e2 - s e1` and 1 at `e1` -/
noncomputable def fo (a x b : Grid.V5) (s : ℝ) : Grid.V5 := fun i => E5 a x b (Pi.single i 1) (fun j => e2 j - s * e1 j) / E5 a x b e1 e2

lemma fo_val (a x b v : Grid.V5) (s : ℝ) : ph5 (fo a x b s) v = E5 a x b v (fun j => e2 j - s * e1 j) / E5 a x b e1 e2 := by
  simp only [ph5, fo, Fin.sum_univ_five]
  simp only [div_mul_eq_mul_div, ← add_div]
  congr 1
  simp only [E5_eq, m3, e1, e2]; simp [Pi.single_apply]; ring

lemma E5_same (a x b w : Grid.V5) : E5 a x b a w = 0 ∧ E5 a x b x w = 0 ∧ E5 a x b b w = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [E5_eq, m3]; ring)

lemma E5_t1 (a x b : Grid.V5) (s : ℝ) : E5 a x b e1 (fun j => e2 j - s * e1 j) = E5 a x b e1 e2 := by simp only [E5_eq, m3, e1, e2]; simp
lemma E5_t2 (a x b : Grid.V5) (s : ℝ) : E5 a x b e2 (fun j => e2 j - s * e1 j) = s * E5 a x b e1 e2 := by simp only [E5_eq, m3, e1, e2]; simp; ring

lemma E5_form {Y a x b v : Grid.V5} {s : ℝ} (h1 : ph5 Y a = 0) (h2 : ph5 Y x = 0) (h3 : ph5 Y b = 0) (h4 : ph5 Y e1 = 1) (h5 : ph5 Y e2 = s) :
    E5 a x b v (fun j => e2 j - s * e1 j) = ph5 Y v * E5 a x b e1 e2 := by
  have hw : ph5 Y (fun j => e2 j - s * e1 j) = 0 := by
    have : ph5 Y (fun j => e2 j - s * e1 j) = ph5 Y e2 - s * ph5 Y e1 := by simp only [ph5, Fin.sum_univ_five]; ring
    rw [this, h4, h5]; ring
  have := cramY Y a x b v (fun j => e2 j - s * e1 j) e1
  rw [h1, h2, h3, h4, hw, E5_sw4 a x b e1, E5_t1] at this
  linarith

lemma mm_mem {T : ℕ} (hT : T < 12) : ∃ a b, a < 4 ∧ b < 4 ∧ mm T = [a, b + 4, T + 8] := by
  have : ∀ T : Fin 12, ∃ a : Fin 4, ∃ b : Fin 4, mm T = [a.1, b.1 + 4, T.1 + 8] := by decide
  obtain ⟨a, b, h⟩ := this ⟨T, hT⟩
  exact ⟨a, b, a.2, b.2, h⟩

set_option maxHeartbeats 2000000 in
/-- **no condition of general position** -/
theorem z_nogen {L : ℕ → Grid.V5} {y : ℕ → Grid.V5} {t : ℕ → ℝ} (l20 : L 20 = e1) (l21 : L 21 = e2)
    (zero : ∀ T < 12, ∀ c ∈ mm T, ph5 (y T) (L c) = 0) (pos : ∀ T < 12, ∀ c < 20, c ∉ mm T → 0 < ph5 (y T) (L c))
    (one : ∀ T < 12, ph5 (y T) e1 = 1) (tim : ∀ T < 12, ph5 (y T) e2 = t T) (mono : ∀ i j, i < j → j < 12 → t i < t j)
    (dir : ∀ a x b, a < 4 → 8 ≤ x → x < 20 → 4 ≤ b → b < 8 → 0 < E5 (L a) (L x) (L b) e1 e2) : False := by
  have m0 : ∀ c, mvL L 0 c = L c := fun c => by funext i; simp [mvL]
  have m20 : ∀ r, mvL L r 20 = e1 := fun r => by funext i; simp [mvL, l20, W]; ring
  have m21 : ∀ r, mvL L r 21 = e2 := fun r => by funext i; simp [mvL, l21, W]; ring
  have cc : ∀ v : Grid.V5, ∀ i, AnalyticOnNhd ℝ (fun _ : ℝ => v i) Set.univ := fun v i => analyticOnNhd_const
  have D : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a x b : Fin 22, a.1 < 4 → 8 ≤ x.1 → x.1 < 20 → 4 ≤ b.1 → b.1 < 8 → 0 < E5 (mvL L r a) (mvL L r x) (mvL L r b) e1 e2 := by
    simp only [eventually_all]
    intro a x b h1 h2 h3 h4 h5
    have c := (E5_an (mv_an L a) (mv_an L x) (mv_an L b) (cc e1) (cc e2)).continuousOn.continuousAt (x := 0) univ_mem
    refine nhdsWithin_le_nhds (c.eventually (lt_mem_nhds ?_))
    simp only [m0]; exact dir a x b h1 h2 h3 h4 h5
  have Q : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ T : Fin 12, ∀ c : Fin 20, ∀ a b : Fin 4, mm T = [a.1, b.1 + 4, T + 8] → c.1 ∉ mm T →
      0 < E5 (mvL L r a) (mvL L r (T + 8)) (mvL L r (b + 4)) (mvL L r c) (fun j => e2 j - t T * e1 j) := by
    simp only [eventually_all]
    intro T c a b h1 h2
    have c' := (E5_an (mv_an L a) (mv_an L (T + 8)) (mv_an L (b + 4)) (mv_an L c) (cc fun j => e2 j - t T * e1 j)).continuousOn.continuousAt (x := 0) univ_mem
    refine nhdsWithin_le_nhds (c'.eventually (lt_mem_nhds ?_))
    simp only [m0]
    rw [E5_form (Y := y T) (zero T T.2 _ (by simp [h1])) (zero T T.2 _ (by simp [h1])) (zero T T.2 _ (by simp [h1])) (one T T.2) (tim T T.2)]
    exact mul_pos (pos T T.2 c c.2 h2) (dir a (T + 8) (b + 4) a.2 (by omega) (by omega) (by omega) (by omega))
  obtain ⟨r, G, D, Q⟩ := ((mv_ne L).and (D.and Q)).exists
  have D' : ∀ a x b, a < 4 → 8 ≤ x → x < 20 → 4 ≤ b → b < 8 → 0 < E5 (mvL L r a) (mvL L r x) (mvL L r b) e1 e2 := fun a x b h1 h2 h3 h4 h5 =>
    D ⟨a, by omega⟩ ⟨x, by omega⟩ ⟨b, by omega⟩ h1 h2 h3 h4 h5
  have E : ∀ T < 12, ∃ a b, a < 4 ∧ b < 4 ∧ mm T = [a, b + 4, T + 8] ∧ (mm T).getD 0 0 = a ∧ (mm T).getD 1 0 = b + 4 := fun T hT => by
    obtain ⟨a, b, ha, hb, e⟩ := mm_mem hT
    exact ⟨a, b, ha, hb, e, by rw [e]; rfl, by rw [e]; rfl⟩
  refine ZGeo.absurd (L := mvL L r) (t := t)
    (y := fun T => fo (mvL L r ((mm T).getD 0 0)) (mvL L r (T + 8)) (mvL L r ((mm T).getD 1 0)) (t T)) ⟨chi5 G, ?_, ?_, ?_, ?_, mono, ?_⟩
  · intro T hT c hc
    obtain ⟨a, b, ha, hb, e, g1, g2⟩ := E T hT
    rw [fo_val]
    rw [g1, g2]
    have := E5_same (mvL L r a) (mvL L r (T + 8)) (mvL L r (b + 4)) (fun j => e2 j - t T * e1 j)
    rw [e] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [this.1, zero_div]
    · rw [this.2.2, zero_div]
    · rw [this.2.1, zero_div]
  · intro T hT c hc h
    obtain ⟨a, b, ha, hb, e, g1, g2⟩ := E T hT
    rw [fo_val]
    rw [g1, g2]
    exact div_pos (Q ⟨T, hT⟩ ⟨c, hc⟩ ⟨a, ha⟩ ⟨b, hb⟩ e h) (D' _ _ _ ha (by omega) (by omega) (by omega) (by omega))
  · intro T hT
    obtain ⟨a, b, ha, hb, e, g1, g2⟩ := E T hT
    rw [m20, fo_val, E5_t1]
    rw [g1, g2]
    exact div_self (D' _ _ _ ha (by omega) (by omega) (by omega) (by omega)).ne'
  · intro T hT
    obtain ⟨a, b, ha, hb, e, g1, g2⟩ := E T hT
    rw [m21, fo_val, E5_t2]
    rw [g1, g2]
    exact mul_div_cancel_right₀ _ (D' _ _ _ ha (by omega) (by omega) (by omega) (by omega)).ne'
  · intro a x b h1 h2 h3 h4 h5
    show 0 < E5 _ _ _ (mvL L r 20) (mvL L r 21)
    rw [m20, m21]; exact D' a x b h1 h2 h3 h4 h5

/-- first and second index of the twelve members, in the order of time -/
def ia (T : ℕ) : ℕ := [0, 1, 1, 0, 1, 1, 2, 2, 3, 2, 2, 3].getD T 0
def ib (T : ℕ) : ℕ := [1, 0, 1, 3, 2, 3, 0, 1, 0, 2, 3, 2].getD T 0

lemma mm_eq {T : ℕ} (hT : T < 12) : mm T = [ia T, ib T + 4, T + 8] ∧ ia T < 4 ∧ ib T < 4 := by
  have : ∀ T : Fin 12, mm T = [ia T, ib T + 4, T + 8] ∧ ia T < 4 ∧ ib T < 4 := by decide
  exact this ⟨T, hT⟩

lemma ii_inj {T U : ℕ} (hT : T < 12) (hU : U < 12) (h1 : ia T = ia U) (h2 : ib T = ib U) : T = U := by
  have : ∀ T U : Fin 12, ia T = ia U → ib T = ib U → T = U := by decide
  exact congrArg Fin.val (this ⟨T, hT⟩ ⟨U, hU⟩ h1 h2)

lemma ph5_add (Y u v w : Grid.V5) (s : ℝ) : ph5 Y (fun i => u i + s * (v i + w i)) = ph5 Y u + s * (ph5 Y v + ph5 Y w) := by
  simp only [ph5, Fin.sum_univ_five]; ring

/-- **the Z table is impossible, shared hubs allowed.** `x T` = hub of member number `T`; two members may have the same hub. -/
theorem z_table {a b x y : ℕ → Grid.V5} {t : ℕ → ℝ}
    (za : ∀ T < 12, ph5 (y T) (a (ia T)) = 0) (zb : ∀ T < 12, ph5 (y T) (b (ib T)) = 0) (zx : ∀ T < 12, ph5 (y T) (x T) = 0)
    (pa : ∀ T < 12, ∀ i < 4, i ≠ ia T → 0 < ph5 (y T) (a i)) (pb : ∀ T < 12, ∀ i < 4, i ≠ ib T → 0 < ph5 (y T) (b i))
    (px : ∀ T < 12, ∀ U < 12, x U ≠ x T → 0 < ph5 (y T) (x U))
    (one : ∀ T < 12, ph5 (y T) e1 = 1) (tim : ∀ T < 12, ph5 (y T) e2 = t T) (mono : ∀ i j, i < j → j < 12 → t i < t j)
    (dir : ∀ i < 4, ∀ T < 12, ∀ j < 4, 0 < E5 (a i) (x T) (b j) e1 e2) : False := by
  have cc : ∀ v : Grid.V5, ∀ i, AnalyticOnNhd ℝ (fun _ : ℝ => v i) Set.univ := fun v i => analyticOnNhd_const
  let x' : ℝ → ℕ → Grid.V5 := fun r T i => x T i + r * (a (ia T) i + b (ib T) i)
  have xa : ∀ T i, AnalyticOnNhd ℝ (fun r => x' r T i) Set.univ := fun T i => by simp only [x']; fun_prop
  have D : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 4, ∀ T : Fin 12, ∀ j : Fin 4, 0 < E5 (a i) (x' r T) (b j) e1 e2 := by
    simp only [eventually_all]
    intro i T j
    have c := (E5_an (cc (a i)) (xa T) (cc (b j)) (cc e1) (cc e2)).continuousOn.continuousAt (x := 0) univ_mem
    refine nhdsWithin_le_nhds (c.eventually (lt_mem_nhds ?_))
    have : x' 0 T = x T := by funext i; simp [x']
    show 0 < E5 _ (x' 0 T) _ _ _
    rw [this]; exact dir i i.2 T T.2 j j.2
  obtain ⟨r, D, r0⟩ := (D.and self_mem_nhdsWithin).exists
  have r0 : 0 < r := r0
  let L : ℕ → Grid.V5 := fun c => if c < 4 then a c else if c < 8 then b (c - 4) else if c < 20 then x' r (c - 8) else if c = 20 then e1 else e2
  have La : ∀ i < 4, L i = a i := fun i hi => by simp [L, hi]
  have Lb : ∀ i < 4, L (i + 4) = b i := fun i hi => by simp [L, show i + 4 < 8 by omega]
  have Lx : ∀ i < 12, L (i + 8) = x' r i := fun i hi => by simp [L, show i + 8 < 20 by omega]
  have na : ∀ T < 12, ∀ i < 4, 0 ≤ ph5 (y T) (a i) := fun T hT i hi => by
    by_cases h : i = ia T
    · rw [h, za T hT]
    · exact (pa T hT i hi h).le
  have nb : ∀ T < 12, ∀ i < 4, 0 ≤ ph5 (y T) (b i) := fun T hT i hi => by
    by_cases h : i = ib T
    · rw [h, zb T hT]
    · exact (pb T hT i hi h).le
  refine z_nogen (L := L) (y := y) (t := t) (by simp [L]) (by simp [L]) ?_ ?_ one tim mono ?_
  · intro T hT c hc
    obtain ⟨e, h1, h2⟩ := mm_eq hT
    rw [e] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [La _ h1, za T hT]
    · rw [Lb _ h2, zb T hT]
    · rw [Lx _ hT, ph5_add, zx T hT, za T hT, zb T hT]; ring
  · intro T hT c hc hn
    obtain ⟨e, h1, h2⟩ := mm_eq hT
    rw [e] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    by_cases c4 : c < 4
    · rw [La _ c4]; exact pa T hT c c4 hn.1
    by_cases c8 : c < 8
    · obtain ⟨j, rfl⟩ : ∃ j, c = j + 4 := ⟨c - 4, by omega⟩
      rw [Lb _ (by omega)]; exact pb T hT j (by omega) (by omega)
    · obtain ⟨U, rfl⟩ : ∃ U, c = U + 8 := ⟨c - 8, by omega⟩
      have hU : U < 12 := by omega
      obtain ⟨-, u1, u2⟩ := mm_eq hU
      rw [Lx _ hU, ph5_add]
      by_cases hx : x U = x T
      · rw [hx, zx T hT, zero_add]
        refine mul_pos r0 ?_
        by_cases ha : ia U = ia T
        · have hb : ib U ≠ ib T := fun hb => hn.2.2 (by rw [ii_inj hU hT ha hb])
          linarith [na T hT _ u1, pb T hT _ u2 hb]
        · linarith [nb T hT _ u2, pa T hT _ u1 ha]
      · have := px T hT U hU hx
        have := mul_nonneg r0.le (add_nonneg (na T hT _ u1) (nb T hT _ u2))
        linarith
  · intro i c j h1 h2 h3 h4 h5
    obtain ⟨T, rfl⟩ : ∃ T, c = T + 8 := ⟨c - 8, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    rw [La i h1, Lx T (by omega), Lb k (by omega)]
    exact D ⟨i, h1⟩ ⟨T, by omega⟩ ⟨k, by omega⟩
end Shapes.UP
#print axioms Shapes.UP.z_table
