import Bend.UPPl
import Bend.StatementM

/-!
# P1128, Theorem B: with an uphill direction a family has `o(n²)` members (both sides bent, any ratios)
-/
open Finset Filter Topology
open Shapes.CP
namespace Shapes.Bend
variable {A B X : Type}

/-- the affine function on the chart that belongs to the form `p0 v0 + p1 v1 + γ E` -/
noncomputable def gf (t p0 p1 γ : ℝ) : Aff := ((p1 - t * p0) / (1 + t ^ 2), γ, (p0 + t * p1) / (1 + t ^ 2))
/-- the chart: first coordinates `v0, v1`, value `e` of `E` -/
noncomputable def ch (t v0 v1 e : ℝ) : Pl := ((v1 - t * v0) / (v0 + t * v1), e / (v0 + t * v1))

lemma ev_gf {t v0 v1 : ℝ} (h : 0 < v0 + t * v1) (p0 p1 γ e : ℝ) : ev (gf t p0 p1 γ) (ch t v0 v1 e) = (p0 * v0 + p1 * v1 + γ * e) / (v0 + t * v1) := by
  have : (1 + t ^ 2) ≠ 0 := by positivity
  unfold ev gf ch; field_simp; ring

lemma or_ch {t a0 a1 ae x0 x1 xe b0 b1 be : ℝ} (ha : 0 < a0 + t * a1) (hx : 0 < x0 + t * x1) (hb : 0 < b0 + t * b1)
    (h : 0 < a0 * (x1 * be - xe * b1) - a1 * (x0 * be - xe * b0) + ae * (x0 * b1 - x1 * b0)) :
    0 < CP.orient (ch t a0 a1 ae) (ch t x0 x1 xe) (ch t b0 b1 be) := by
  have e : CP.orient (ch t a0 a1 ae) (ch t x0 x1 xe) (ch t b0 b1 be) = (1 + t ^ 2) * (a0 * (x1 * be - xe * b1) - a1 * (x0 * be - xe * b0) + ae * (x0 * b1 - x1 * b0)) /
      ((a0 + t * a1) * (x0 + t * x1) * (b0 + t * b1)) := by
    obtain ⟨u, hu⟩ : ∃ u, u = a0 + t * a1 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ u, u = x0 + t * x1 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ u, u = b0 + t * b1 := ⟨_, rfl⟩
    unfold CP.orient ch
    rw [← hu] at ha ⊢; rw [← hv] at hx ⊢; rw [← hw] at hb ⊢
    obtain rfl : a0 = u - t * a1 := by linarith
    obtain rfl : x0 = v - t * x1 := by linarith
    obtain rfl : b0 = w - t * b1 := by linarith
    have h1 := ha.ne'; have h2 := hx.ne'; have h3 := hb.ne'
    field_simp; ring
  rw [e]; positivity

lemma Low.sub {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → Pl} {H : ι → ℝ} {S S' : Finset ι} {a x b : ι} (h : Low z H S a x b) (e : S' ⊆ S) : Low z H S' a x b := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h
  exact ⟨g, g1, g2, g3, fun c hc => g4 c (e hc)⟩

/-- a member with heights: one class of the coefficients `f1, f2` -/
lemma low_of {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → Pl} {G : Aff} {h1 h2 s d : ι → ℝ} {f1 f2 μ τ : ℝ} {a x b : ι} (μ0 : 0 < μ)
    (e : ∀ c, μ * (s c + τ * d c) = f1 * h1 c + f2 * h2 c) (ha : ev G (z a) + f1 * h1 a + f2 * h2 a = 0) (hx : ev G (z x) + f1 * h1 x + f2 * h2 x = 0)
    (hb : ev G (z b) + f1 * h1 b + f2 * h2 b = 0) (ho : ∀ c, c ≠ a → c ≠ x → c ≠ b → 0 < ev G (z c) + f1 * h1 c + f2 * h2 c) : Low z (ht s d τ) univ a x b := by
  have k : ∀ c, ht s d τ c - ev ((-(1 / μ)) • G) (z c) = (1 / μ) * (ev G (z c) + f1 * h1 c + f2 * h2 c) := fun c => by
    rw [ev_smul]; unfold ht
    have := e c
    field_simp
    linarith
  refine ⟨(-(1 / μ)) • G, ?_, ?_, ?_, fun c _ n1 n2 n3 => ?_⟩
  · have := k a; rw [ha, mul_zero] at this; linarith
  · have := k x; rw [hx, mul_zero] at this; linarith
  · have := k b; rw [hb, mul_zero] at this; linarith
  · have := k c; have := mul_pos (one_div_pos.mpr μ0) (ho c n1 n2 n3); linarith

/-- the five classes -/
noncomputable def sC {ι : Type} (h1 h2 : ι → ℝ) (κ : Fin 5) (c : ι) : ℝ := ![h1 c, - h1 c, h2 c, - h2 c, 0] κ
noncomputable def dC {ι : Type} (h2 : ι → ℝ) (κ : Fin 5) (c : ι) : ℝ := ![h2 c, h2 c, 0, 0, 0] κ

lemma low_class {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → Pl} {G : Aff} {h1 h2 : ι → ℝ} {f1 f2 : ℝ} {a x b : ι}
    (ha : ev G (z a) + f1 * h1 a + f2 * h2 a = 0) (hx : ev G (z x) + f1 * h1 x + f2 * h2 x = 0)
    (hb : ev G (z b) + f1 * h1 b + f2 * h2 b = 0) (ho : ∀ c, c ≠ a → c ≠ x → c ≠ b → 0 < ev G (z c) + f1 * h1 c + f2 * h2 c) :
    ∃ κ : Fin 5, ∃ τ : ℝ, Low z (ht (sC h1 h2 κ) (dC h2 κ) τ) univ a x b := by
  rcases lt_trichotomy f1 0 with h | h | h
  · exact ⟨1, f2 / (- f1), low_of (neg_pos.mpr h) (fun c => by have := h.ne; simp [sC, dC]; field_simp; ring) ha hx hb ho⟩
  · rcases lt_trichotomy f2 0 with h' | h' | h'
    · exact ⟨3, 0, low_of (neg_pos.mpr h') (fun c => by simp [sC, dC, h]) ha hx hb ho⟩
    · exact ⟨4, 0, low_of one_pos (fun c => by simp [sC, dC, h, h']) ha hx hb ho⟩
    · exact ⟨2, 0, low_of h' (fun c => by simp [sC, dC, h]) ha hx hb ho⟩
  · exact ⟨0, f2 / f1, low_of h (fun c => by have := h.ne'; simp [sC, dC]; field_simp) ha hx hb ho⟩

/-- a linear form in coordinates -/
lemma form5 (y : E5 →ₗ[ℝ] ℝ) : ∃ p : Fin 5 → ℝ, ∀ v : E5, y v = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3 + p 4 * v 4 := by
  refine ⟨fun i => y (EuclideanSpace.single i 1), fun v => ?_⟩
  have : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]; ring

/-- a number just above the largest `f i` that keeps finitely many strict inequalities -/
lemma above {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] (f : I → ℝ) (g : J → ℝ) (c0 c1 : K → ℝ) (h1 : ∀ i j, f i * g j < 1) (h2 : ∀ i k, f i * c0 k < c1 k) :
    ∃ m, (∀ i, f i < m) ∧ (∀ j, m * g j < 1) ∧ ∀ k, m * c0 k < c1 k := by
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset I) f univ_nonempty
  have e1 : ∀ᶠ m in 𝓝[>] (f i), ∀ j, m * g j < 1 := by
    simp only [eventually_all]
    exact fun j => nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const (h1 i j))
  have e2 : ∀ᶠ m in 𝓝[>] (f i), ∀ k, m * c0 k < c1 k := by
    simp only [eventually_all]
    exact fun j => nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const (h2 i j))
  obtain ⟨m, k1, k2, k3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  exact ⟨m, fun j => (hi j (mem_univ _)).trans_lt k3, k1, k2⟩

/-- the chart exists -/
lemma tilt {I J : Type} [Fintype I] [Fintype J] [Nonempty J] (a : I → ℝ) (b : J → ℝ) (h : ∀ i j, 0 < 1 - a i * b j) : ∃ t : ℝ, (∀ i, 0 < 1 + t * a i) ∧ ∀ j, 0 < b j + t := by
  obtain ⟨m, k1, k2, _⟩ := above (K := Empty) (fun j => - b j) (fun i => - a i) (fun _ => 0) (fun _ => 0) (fun j i => by linarith [h i j]) (fun _ k => k.elim)
  exact ⟨m, fun i => by linarith [k2 i], fun j => by linarith [k1 j]⟩

/-- **the bound for one configuration**, `N` = bound for the plane families -/
lemma up_plane [Fintype A] [Fintype B] [Fintype X] [Nonempty A] [Nonempty B] [Nonempty X] {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (P : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : FamU ι), S.A.card ≤ n → S.X.card ≤ n → S.B.card ≤ n → (S.F.card : ℝ) ≤ β)
    (C : Vec A B X) (hn : AtMost n A B X) (hC : C.Both) {E : E5 →ₗ[ℝ] ℝ} (Ea : ∀ i, 0 < E (C.a i)) (Eb : ∀ j, 0 < E (C.b j)) (Ex : ∀ k, E (C.x k) < 0)
    (F : Finset (A × B × X)) (hF : C.Family F) : (F.card : ℝ) ≤ 5 * β := by
  classical
  obtain ⟨a0, b1, ab, ax, bx⟩ := hC
  obtain ⟨t, ta, tb⟩ := tilt (fun i => C.a i 1) (fun j => C.b j 0) ab
  obtain ⟨ma, ma1, ma2, ma3⟩ := above (fun i => C.a i 1) (fun j => C.b j 0) (fun k => C.x k 0) (fun k => C.x k 1) (fun i j => by linarith [ab i j]) (fun i k => by linarith [ax i k])
  obtain ⟨mb, mb1, mb2, mb3⟩ := above (fun j => C.b j 0) (fun i => C.a i 1) (fun k => C.x k 1) (fun k => C.x k 0) (fun j i => by linarith [ab i j]) (fun j k => by linarith [bx j k])
  have i0 : A := Classical.arbitrary A
  have j0 : B := Classical.arbitrary B
  have k0 : X := Classical.arbitrary X
  have ra : ∀ i, 0 < C.a i 0 + t * C.a i 1 := fun i => by rw [a0]; exact ta i
  have rb : ∀ j, 0 < C.b j 0 + t * C.b j 1 := fun j => by rw [b1]; linarith [tb j]
  have rx : ∀ k, 0 < C.x k 0 + t * C.x k 1 := fun k => by
    have e : (1 - C.a i0 1 * C.b j0 0) * (C.x k 0 + t * C.x k 1) = (C.x k 0 - C.b j0 0 * C.x k 1) * (1 + t * C.a i0 1) + (C.x k 1 - C.a i0 1 * C.x k 0) * (C.b j0 0 + t) := by ring
    have := add_pos (mul_pos (bx j0 k) (ta i0)) (mul_pos (ax i0 k) (tb j0))
    rw [← e] at this
    exact (mul_pos_iff_of_pos_left (ab i0 j0)).mp this
  obtain ⟨p, hp⟩ := form5 E
  -- `E` uses one of the last three coordinates
  have pne : ¬ (p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0) := by
    rintro ⟨h2, h3, h4⟩
    have e1 := Ea i0; have e2 := Eb j0; have e3 := Ex k0
    rw [hp, h2, h3, h4, a0] at e1; rw [hp, h2, h3, h4, b1] at e2; rw [hp, h2, h3, h4] at e3
    have := add_pos (mul_pos (bx j0 k0) e1) (mul_pos (ax i0 k0) e2)
    have := mul_neg_of_pos_of_neg (ab i0 j0) e3
    linarith
  let ι := A ⊕ X ⊕ B
  let V : ι → E5 := Sum.elim C.a (Sum.elim C.x C.b)
  have rV : ∀ c, 0 < V c 0 + t * V c 1 := by rintro (i | k | j); exacts [ra i, rx k, rb j]
  let z : ι → Pl := fun c => ch t (V c 0) (V c 1) (E (V c))
  -- the two height functions, and the shape of every form
  obtain ⟨h1, h2, hh⟩ : ∃ h1 h2 : ι → ℝ, ∀ y : E5 →ₗ[ℝ] ℝ, ∃ (G : Aff) (f1 f2 : ℝ), ∀ c, ev G (z c) + f1 * h1 c + f2 * h2 c = y (V c) / (V c 0 + t * V c 1) := by
    by_cases q2 : p 2 = 0
    · by_cases q3 : p 3 = 0
      · have q4 : p 4 ≠ 0 := fun q => pne ⟨q2, q3, q⟩
        refine ⟨fun c => V c 2 / (V c 0 + t * V c 1), fun c => V c 3 / (V c 0 + t * V c 1), fun y => ?_⟩
        obtain ⟨q, hq⟩ := form5 y
        refine ⟨gf t (q 0 - q 4 / p 4 * p 0) (q 1 - q 4 / p 4 * p 1) (q 4 / p 4), q 2 - q 4 / p 4 * p 2, q 3 - q 4 / p 4 * p 3, fun c => ?_⟩
        rw [ev_gf (rV c), hq, hp]; have := (rV c).ne'; field_simp; ring
      · refine ⟨fun c => V c 2 / (V c 0 + t * V c 1), fun c => V c 4 / (V c 0 + t * V c 1), fun y => ?_⟩
        obtain ⟨q, hq⟩ := form5 y
        refine ⟨gf t (q 0 - q 3 / p 3 * p 0) (q 1 - q 3 / p 3 * p 1) (q 3 / p 3), q 2 - q 3 / p 3 * p 2, q 4 - q 3 / p 3 * p 4, fun c => ?_⟩
        rw [ev_gf (rV c), hq, hp]; have := (rV c).ne'; field_simp; ring
    · refine ⟨fun c => V c 3 / (V c 0 + t * V c 1), fun c => V c 4 / (V c 0 + t * V c 1), fun y => ?_⟩
      obtain ⟨q, hq⟩ := form5 y
      refine ⟨gf t (q 0 - q 2 / p 2 * p 0) (q 1 - q 2 / p 2 * p 1) (q 2 / p 2), q 3 - q 2 / p 2 * p 3, q 4 - q 2 / p 2 * p 4, fun c => ?_⟩
      rw [ev_gf (rV c), hq, hp]; have := (rV c).ne'; field_simp; ring
  let nm : A × B × X → ι × ι × ι := fun m => (.inl m.1, .inr (.inl m.2.2), .inr (.inr m.2.1))
  have nmi : Function.Injective nm := fun m m' e => by
    exact Prod.ext (Sum.inl.inj (congrArg (fun f => f.1) e)) (Prod.ext (Sum.inr.inj (Sum.inr.inj (congrArg (fun f => f.2.2) e))) (Sum.inl.inj (Sum.inr.inj (congrArg (fun f => f.2.1) e))))
  have cls : ∀ m : A × B × X, ∃ κ : Fin 5, ∃ τ : ℝ, m ∈ F → Low z (ht (sC h1 h2 κ) (dC h2 κ) τ) univ (nm m).1 (nm m).2.1 (nm m).2.2 := fun m => by
    by_cases hm : m ∈ F
    · obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := hF.1 m hm
      obtain ⟨G, f1, f2, e⟩ := hh y
      obtain ⟨κ, τ, h⟩ := low_class (z := z) (G := G) (h1 := h1) (h2 := h2) (f1 := f1) (f2 := f2) (a := (nm m).1) (x := (nm m).2.1) (b := (nm m).2.2)
        (by rw [e]; simp only [nm, V, Sum.elim_inl]; rw [y1, zero_div]) (by rw [e]; simp only [nm, V, Sum.elim_inl, Sum.elim_inr]; rw [y3, zero_div])
        (by rw [e]; simp only [nm, V, Sum.elim_inr]; rw [y2, zero_div]) (by
          intro c n1 n2 n3
          rw [e]
          refine div_pos ?_ (rV c)
          rcases c with i | k | j
          · exact y4 i fun q => n1 (by rw [q])
          · exact y6 k fun q => n2 (by rw [q])
          · exact y5 j fun q => n3 (by rw [q]))
      exact ⟨κ, τ, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hm⟩
  choose κ τ low using cls
  have sep : SepP z (univ.image fun i : A => (.inl i : ι)) (univ.image fun k : X => (.inr (.inl k) : ι)) (univ.image fun j : B => (.inr (.inr j) : ι))
      (gf t ma (-1) 0) (gf t 0 0 (-1)) (gf t (-1) mb 0) := by
    constructor <;> simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    · intro i k j
      refine or_ch (ra i) (rx k) (rb j) ?_
      show 0 < C.a i 0 * (C.x k 1 * E (C.b j) - E (C.x k) * C.b j 1) - C.a i 1 * (C.x k 0 * E (C.b j) - E (C.x k) * C.b j 0) + E (C.a i) * (C.x k 0 * C.b j 1 - C.x k 1 * C.b j 0)
      rw [a0, b1]
      have := mul_pos (ax i k) (Eb j); have := mul_pos (bx j k) (Ea i); have := mul_pos (ab i j) (neg_pos.mpr (Ex k))
      linarith
    · intro i; rw [show z (.inl i) = ch t (C.a i 0) (C.a i 1) (E (C.a i)) from rfl, ev_gf (ra i)]; exact div_pos (by rw [a0]; linarith [ma1 i]) (ra i)
    · intro i; rw [show z (.inr (.inl i)) = ch t (C.x i 0) (C.x i 1) (E (C.x i)) from rfl, ev_gf (rx i)]; exact div_neg_of_neg_of_pos (by linarith [ma3 i]) (rx i)
    · intro i; rw [show z (.inr (.inr i)) = ch t (C.b i 0) (C.b i 1) (E (C.b i)) from rfl, ev_gf (rb i)]; exact div_neg_of_neg_of_pos (by rw [b1]; linarith [ma2 i]) (rb i)
    · intro i; rw [show z (.inl i) = ch t (C.a i 0) (C.a i 1) (E (C.a i)) from rfl, ev_gf (ra i)]; exact div_neg_of_neg_of_pos (by linarith [Ea i]) (ra i)
    · intro i; rw [show z (.inr (.inl i)) = ch t (C.x i 0) (C.x i 1) (E (C.x i)) from rfl, ev_gf (rx i)]; exact div_pos (by linarith [Ex i]) (rx i)
    · intro i; rw [show z (.inr (.inr i)) = ch t (C.b i 0) (C.b i 1) (E (C.b i)) from rfl, ev_gf (rb i)]; exact div_neg_of_neg_of_pos (by linarith [Eb i]) (rb i)
    · intro i; rw [show z (.inl i) = ch t (C.a i 0) (C.a i 1) (E (C.a i)) from rfl, ev_gf (ra i)]; exact div_neg_of_neg_of_pos (by rw [a0]; linarith [mb2 i]) (ra i)
    · intro i; rw [show z (.inr (.inl i)) = ch t (C.x i 0) (C.x i 1) (E (C.x i)) from rfl, ev_gf (rx i)]; exact div_neg_of_neg_of_pos (by linarith [mb3 i]) (rx i)
    · intro i; rw [show z (.inr (.inr i)) = ch t (C.b i 0) (C.b i 1) (E (C.b i)) from rfl, ev_gf (rb i)]; exact div_pos (by rw [b1]; linarith [mb1 i]) (rb i)
  have one : ∀ q : Fin 5, ((F.filter fun m => κ m = q).card : ℝ) ≤ β := fun q => by
    have ns : ∀ m ∈ F, ∀ m' ∈ F, (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∨ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∨ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2) → m = m' := fun m hm m' hm' h => by
      by_contra ne
      have := hF.2 m hm m' hm' ne
      tauto
    let S : FamU ι :=
      { z := z, A := _, X := _, B := _, fA := _, fX := _, fB := _, T := sep, s := sC h1 h2 q, d := dC h2 q
        F := (F.filter fun m => κ m = q).image nm
        τ := fun f => τ (Function.invFun nm f)
        mem := fun f hf => by
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
          obtain ⟨m1, m2⟩ := mem_filter.mp hm
          refine ⟨mem_image_of_mem _ (mem_univ _), mem_image.mpr ⟨_, mem_univ _, rfl⟩, mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_⟩
          rw [Function.leftInverse_invFun nmi m, ← m2]
          exact Low.sub (low m m1) (subset_univ _)
        sax := fun f hf f' hf' e e' => by
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
          obtain ⟨m', hm', rfl⟩ := mem_image.mp hf'
          rw [ns m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1 (Or.inr (Or.inl ⟨Sum.inl.inj e, Sum.inl.inj (Sum.inr.inj e')⟩))]
        sxb := fun f hf f' hf' e e' => by
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
          obtain ⟨m', hm', rfl⟩ := mem_image.mp hf'
          rw [ns m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1 (Or.inr (Or.inr ⟨Sum.inr.inj (Sum.inr.inj e'), Sum.inl.inj (Sum.inr.inj e)⟩))]
        sab := fun f hf f' hf' e e' => by
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
          obtain ⟨m', hm', rfl⟩ := mem_image.mp hf'
          rw [ns m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1 (Or.inl ⟨Sum.inl.inj e, Sum.inr.inj (Sum.inr.inj e')⟩)] }
    have := P ι S (card_image_le.trans hn.1) (card_image_le.trans hn.2.2) (card_image_le.trans hn.2.1)
    have e : S.F.card = (F.filter fun m => κ m = q).card := card_image_of_injective _ nmi
    rwa [e] at this
  have tot : F.card = ∑ q : Fin 5, (F.filter fun m => κ m = q).card := card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)
  rw [tot]; push_cast
  refine (sum_le_sum fun q _ => one q).trans ?_
  simp

/-- **Theorem B of P1128**: both sides bent, any ratios, an uphill direction: a family has `o(n²)` members -/
theorem theoremB (ε : ℝ) (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X), AtMost n A B X → C.Both →
    (∃ E : E5 →ₗ[ℝ] ℝ, (∀ i, 0 < E (C.a i)) ∧ (∀ j, 0 < E (C.b j)) ∧ ∀ k, E (C.x k) < 0) → ∀ F : Finset (A × B × X), C.Family F → (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨n0, h⟩ := planeB (ε / 5) (by positivity)
  refine ⟨n0, fun n hn A B X _ _ _ C cn hC ⟨E, e1, e2, e3⟩ F hF => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨m, _⟩
  · simp; positivity
  haveI : Nonempty A := ⟨m.1⟩
  haveI : Nonempty B := ⟨m.2.1⟩
  haveI : Nonempty X := ⟨m.2.2⟩
  have := up_plane (β := ε / 5 * (n : ℝ) ^ 2) (by positivity) (fun ι _ _ S => h n hn ι S) C cn hC e1 e2 e3 F hF
  linarith

/-- the same with one function `f` -/
theorem upBoth_small : ∃ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) ∧ UPBoth f := by
  let S : ℕ → Set ℝ := fun n => {r | ∃ (A B X : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype X) (C : Vec A B X), AtMost n A B X ∧ C.Both ∧
    (∃ E : E5 →ₗ[ℝ] ℝ, (∀ i, 0 < E (C.a i)) ∧ (∀ j, 0 < E (C.b j)) ∧ ∀ k, E (C.x k) < 0) ∧ ∃ F : Finset (A × B × X), C.Family F ∧ r = F.card}
  refine ⟨fun n => sSup (S n), fun ε hε => ?_, fun n A B X _ _ _ C h1 h2 h3 F h4 => ?_⟩
  · obtain ⟨n0, h⟩ := theoremB ε hε
    refine ⟨n0, fun n hn => Real.sSup_le ?_ (by positivity)⟩
    rintro r ⟨A, B, X, _, _, _, C, h1, h2, h3, F, h4, rfl⟩
    exact h n hn A B X C h1 h2 h3 F h4
  · refine le_csSup ⟨(n : ℝ) * (n * n), ?_⟩ ⟨A, B, X, _, _, _, C, h1, h2, h3, F, h4, rfl⟩
    rintro r ⟨A, B, X, _, _, _, C, ⟨q1, q2, q3⟩, _, _, F, _, rfl⟩
    have : F.card ≤ n * (n * n) := (card_le_univ F).trans (by rw [Fintype.card_prod, Fintype.card_prod]; exact Nat.mul_le_mul q1 (Nat.mul_le_mul q2 q3))
    exact_mod_cast this
end Shapes.Bend
#print axioms Shapes.Bend.upBoth_small
