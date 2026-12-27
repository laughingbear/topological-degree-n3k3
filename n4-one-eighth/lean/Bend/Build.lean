import Bend.Types
import Bend.Law
import Bend.Seven

/-!
# The system of P1080 built from shapes and families
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Bend

variable {A B X : Type}

/-- `a` and `b` exchanged in a sum form -/
lemma SF.swap [DecidableEq A] [DecidableEq B] [DecidableEq X] {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)} (h : SF a b x l F) :
    SF b a x l (F.image fun m => (m.2.1, m.1, m.2.2)) where
  fam := fun _ h1 _ h2 ne => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h1
    obtain ⟨m', hm', rfl⟩ := mem_image.mp h2
    have := h.fam m hm m' hm' fun e => ne (by rw [e])
    exact ⟨fun h => this.1 ⟨h.2, h.1⟩, this.2.2, this.2.1⟩
  mem := fun _ h1 => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h1
    obtain ⟨u, κ, hu⟩ := h.mem m hm
    exact ⟨u, -κ, by have := hu.b0; show u (b m.2.1) + -κ = 0; linarith, by have := hu.a0; show u (a m.1) - -κ = 0; linarith, hu.x0,
      fun i hi => by have := hu.bp i hi; linarith, fun i hi => by have := hu.ap i hi; linarith, hu.xp⟩
  lx := h.lx
  ls := fun i j => by rw [add_comm]; exact h.ls j i

/-- the bound of `SF.pencil` is `o(n²)` -/
lemma pencil_small (ε : ℝ) (e0 : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, ∃ M : ℕ, 0 < M ∧ 12000 * (n : ℝ) * (Real.sqrt (n / M + 1) * Real.sqrt n) + M * n ≤ ε * n ^ 2 := by
  set δ := ε / 2 with hδ
  have d0 : 0 < δ := half_pos e0
  set C := 12000 * Real.sqrt (2 / δ + 1) with hC
  have C0 : 0 ≤ C := by positivity
  obtain ⟨n0, hn0⟩ := exists_nat_ge (max (2 / δ) ((C / δ) ^ 2))
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have hn : (n0 : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have n1 : 2 / δ ≤ n := (le_max_left _ _).trans (hn0.trans (by linarith))
  have n2 : (C / δ) ^ 2 ≤ n := (le_max_right _ _).trans (hn0.trans (by linarith))
  have np : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) n1
  have n3 : 2 ≤ δ * n := by rw [div_le_iff₀ d0] at n1; linarith
  have f1 := Nat.floor_le (by positivity : 0 ≤ δ * n)
  have f2 := Nat.lt_floor_add_one (δ * n)
  set M := ⌊δ * n⌋₊
  have M1 : δ * n / 2 ≤ M := by linarith
  have M0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) M1
  refine ⟨M, by exact_mod_cast M0, ?_⟩
  have q1 : (n : ℝ) / M ≤ 2 / δ := by rw [div_le_div_iff₀ M0 d0]; linarith
  have q2 : Real.sqrt (n / M + 1) ≤ Real.sqrt (2 / δ + 1) := Real.sqrt_le_sqrt (by linarith)
  have q3 : C / δ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le n2
  have q4 : C ≤ δ * Real.sqrt n := by rw [div_le_iff₀ d0] at q3; linarith
  have sn := Real.sqrt_nonneg (n : ℝ)
  have s2 := Real.mul_self_sqrt np.le
  have q5 : 12000 * (n : ℝ) * (Real.sqrt (n / M + 1) * Real.sqrt n) ≤ n * (C * Real.sqrt n) := by
    have : Real.sqrt (n / M + 1) * Real.sqrt n ≤ Real.sqrt (2 / δ + 1) * Real.sqrt n := mul_le_mul_of_nonneg_right q2 sn
    calc _ ≤ 12000 * (n : ℝ) * (Real.sqrt (2 / δ + 1) * Real.sqrt n) := by gcongr
      _ = _ := by rw [hC]; ring
  have q6 : C * Real.sqrt n ≤ δ * n := by
    calc _ ≤ δ * Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right q4 sn
      _ = δ * n := by rw [mul_assoc, s2]
  have q7 : (n : ℝ) * (C * Real.sqrt n) ≤ n * (δ * n) := mul_le_mul_of_nonneg_left q6 np.le
  have q8 : (M : ℝ) * n ≤ δ * n * n := mul_le_mul_of_nonneg_right f1 np.le
  have : ε = 2 * δ := by rw [hδ]; ring
  rw [this]; nlinarith

/-- the linear form with given coefficients -/
noncomputable def lf (f : Fin 4 → ℝ) : E4 →ₗ[ℝ] ℝ := ∑ j, f j • cr j
lemma lf_apply (f : Fin 4 → ℝ) (z : E4) : lf f z = ∑ j, f j * z j := by simp [lf, cr_apply]

lemma lin4 (u : E4 →ₗ[ℝ] ℝ) (z : E4) : u z = ∑ j, u (EuclideanSpace.single j 1) * z j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr z]
  simp [map_sum, mul_comm]

/-- **three different hubs are not on a line** -/
lemma gen3 (S : Shape A B X) {F : Finset (A × B × X)} (hF : ∀ m ∈ F, S.Member m) {m1 m2 m3 : A × B × X} (h1 : m1 ∈ F) (h2 : m2 ∈ F) (h3 : m3 ∈ F)
    (h12 : m1.2.2 ≠ m2.2.2) (h13 : m1.2.2 ≠ m3.2.2) (h23 : m2.2.2 ≠ m3.2.2) :
    LinearIndependent ℝ ![(fun j => S.xhat m1.2.2 j : Fin 4 → ℝ), fun j => S.xhat m2.2.2 j, fun j => S.xhat m3.2.2 j] := by
  have key : ∀ m ∈ F, ∃ u : P3 →ₗ[ℝ] ℝ, ∃ k : ℝ, u (S.wx m.2.2) + k = 0 ∧ ∀ i, i ≠ m.2.2 → 0 < u (S.wx i) + k := fun m hm => by
    obtain ⟨y, k, -, -, h3, -, -, h6⟩ := hF m hm
    exact ⟨y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ ℝ ℝ))), k, h3, h6⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have ev : ∀ j : Fin 4, g 0 * S.xhat m1.2.2 j + g 1 * S.xhat m2.2.2 j + g 2 * S.xhat m3.2.2 j = 0 := fun j => by
    have := congrFun hg j
    simpa using this
  have e0 := ev 0; have e1 := ev 1; have e2 := ev 2; have e3 := ev 3
  simp [Shape.xhat, lift] at e0 e1 e2 e3
  have val : ∀ (u : P3 →ₗ[ℝ] ℝ) (k : ℝ), g 0 * (u (S.wx m1.2.2) + k) + g 1 * (u (S.wx m2.2.2) + k) + g 2 * (u (S.wx m3.2.2) + k) = 0 := fun u k => by
    have e4 : g 0 • S.wx m1.2.2 + g 1 • S.wx m2.2.2 + g 2 • S.wx m3.2.2 = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> assumption
    have := congrArg u e4
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
    have e5 : (g 0 + g 1 + g 2) * k = 0 := by rw [e3, zero_mul]
    linarith
  obtain ⟨u1, k1, a1, b1⟩ := key m1 h1
  obtain ⟨u2, k2, a2, b2⟩ := key m2 h2
  obtain ⟨u3, k3, a3, b3⟩ := key m3 h3
  have v1 := val u1 k1; have v2 := val u2 k2; have v3 := val u3 k3
  rw [a1] at v1; rw [a2] at v2; rw [a3] at v3
  have p12 := b1 _ h12.symm; have p13 := b1 _ h13.symm; have p21 := b2 _ h12; have p23 := b2 _ h23.symm; have p31 := b3 _ h13; have p32 := b3 _ h23
  set α := g 0; set β := g 1; set γ := g 2
  have opp : ∀ {x y p q : ℝ}, 0 < p → 0 < q → x * p + y * q = 0 → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := fun {x y p q} hp hq h => by
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · by_contra hc; have := mul_pos hx hp; have := mul_nonneg (not_lt.mp hc) hq.le; linarith
    · by_contra hc; have := mul_neg_of_neg_of_pos hx hp; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hq.le; linarith
    · rw [hx, zero_mul, zero_add] at h; exact (mul_eq_zero.mp h).resolve_right hq.ne'
  have o1 := opp p12 p13 (by linarith : β * _ + γ * _ = 0)
  have o2 := opp p21 p23 (by linarith : α * _ + γ * _ = 0)
  have o3 := opp p31 p32 (by linarith : α * _ + β * _ = 0)
  have α0 : α = 0 := by
    rcases lt_trichotomy α 0 with h | h | h
    · have c1 := o2.2.1 h; have c2 := o3.2.1 h; have := o1.1 c2; linarith
    · exact h
    · have c1 := o2.1 h; have c2 := o3.1 h; have := o1.2.1 c2; linarith
  intro i
  fin_cases i
  · exact α0
  · exact o3.2.2 α0
  · exact o2.2.2 α0

/-- few members when planes that depend on `b` separate, along a sequence -/
lemma pen_seq {A B X : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (N0 : ∀ k, 0 < N k)
    (cA : ∀ k, Fintype.card (A k) ≤ N k) (cB : ∀ k, Fintype.card (B k) ≤ N k) (cX : ∀ k, Fintype.card (X k) ≤ N k)
    {a : ∀ k, A k → E4} {b : ∀ k, B k → E4} {x : ∀ k, X k → E4} {l : ℕ → E4 →ₗ[ℝ] ℝ} (G : ∀ k, Finset (A k × B k × X k)) (h : ∀ k, SF (a k) (b k) (x k) (l k) (G k))
    (f g : ℕ → E4 →ₗ[ℝ] ℝ) (τ : ∀ k, B k → ℝ)
    (hs : ∀ k, ∀ m ∈ G k, 0 < g k (x k m.2.2) ∧ 0 < g k (a k m.1 + b k m.2.1) ∧
      ((f k (x k m.2.2) / g k (x k m.2.2) < τ k m.2.1 ∧ τ k m.2.1 < f k (a k m.1 + b k m.2.1) / g k (a k m.1 + b k m.2.1)) ∨
      (f k (a k m.1 + b k m.2.1) / g k (a k m.1 + b k m.2.1) < τ k m.2.1 ∧ τ k m.2.1 < f k (x k m.2.2) / g k (x k m.2.2)))) :
    Tendsto (fun k => (#(G k) : ℝ) / (N k * N k)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro e e0
  obtain ⟨n0, h0⟩ := pencil_small (e / 2) (half_pos e0)
  obtain ⟨k0, hk⟩ := (tendsto_atTop.mp hN n0).exists_forall_of_atTop
  refine ⟨k0, fun k hk' => ?_⟩
  obtain ⟨M, M0, hM⟩ := h0 (N k) (hk k hk')
  have := ((h k).pencil (f k) (g k) (fun m hm => (hs k m hm).1) (fun m hm => (hs k m hm).2.1) (τ k) (fun m hm => (hs k m hm).2.2) (cA k) (cB k) (cX k) M0).trans hM
  have p : (0 : ℝ) < N k := by exact_mod_cast N0 k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos p p]

end Shapes.Bend

namespace Shapes.Loeb
open Shapes.Bend

/-- the data: families along a sequence of numbers -/
structure Dat where
  Z : Size
  A : ℕ → Type
  B : ℕ → Type
  X : ℕ → Type
  [fA : ∀ n, Fintype (A n)]
  [fB : ∀ n, Fintype (B n)]
  [fX : ∀ n, Fintype (X n)]
  cA : ∀ n, Fintype.card (A n) ≤ Z.N n
  cB : ∀ n, Fintype.card (B n) ≤ Z.N n
  cX : ∀ n, Fintype.card (X n) ≤ Z.N n
  S : ∀ n, Shape (A n) (B n) (X n)
  F : ∀ n, Finset (A n × B n × X n)
  mem : ∀ n, ∀ m ∈ F n, (S n).Member m
  fam : ∀ n, NoShare (F n)
  ne : ∀ n, (F n).Nonempty

namespace Dat
variable (Q : Dat)
attribute [instance] fA fB fX

lemma form (n : ℕ) : ∃ l : E4 →ₗ[ℝ] ℝ, SF (fun i => (Q.S n).ahat i) (fun j => (Q.S n).bhat j) (fun k => (Q.S n).xhat k) l (Q.F n) := by
  obtain ⟨l, h⟩ := (Q.S n).sf' (Q.mem n) (Q.fam n) (AffineEquiv.refl ℝ E4)
  refine ⟨l, ?_⟩
  simpa [Shape.xhat] using h

/-- the system -/
noncomputable def sys : Sys := by
  classical
  exact
  { Z := Q.Z, A := Q.A, B := Q.B, X := Q.X, M := fun n => {m // m ∈ Q.F n}
    nA := fun n => ⟨(Q.ne n).choose.1⟩, nB := fun n => ⟨(Q.ne n).choose.2.1⟩, nX := fun n => ⟨(Q.ne n).choose.2.2⟩, nM := fun n => ⟨⟨_, (Q.ne n).choose_spec⟩⟩
    cA := Q.cA, cB := Q.cB, cX := Q.cX, a := fun n m => m.1.1, b := fun n m => m.1.2.1, x := fun n m => m.1.2.2
    ab := fun n m m' h1 h2 => by by_contra h; exact (Q.fam n m.1 m.2 m'.1 m'.2 fun e => h (Subtype.ext e)).1 ⟨h1, h2⟩
    ax := fun n m m' h1 h2 => by by_contra h; exact (Q.fam n m.1 m.2 m'.1 m'.2 fun e => h (Subtype.ext e)).2.1 ⟨h1, h2⟩
    bx := fun n m m' h1 h2 => by by_contra h; exact (Q.fam n m.1 m.2 m'.1 m'.2 fun e => h (Subtype.ext e)).2.2 ⟨h1, h2⟩
    pa := fun n i j => (Q.S n).ahat i j, pb := fun n i j => (Q.S n).bhat i j, px := fun n i j => (Q.S n).xhat i j
    pa3 := fun n i => by simpa [Shape.ahat, lift] using (Q.S n).above i
    pb3 := fun n i => by have := (Q.S n).below i; simpa [Shape.bhat, lift] using this
    px3 := fun n i => by simp [Shape.xhat, lift]
    penb := fun f g τ S h => by
      have hl := fun n => (Q.form n).choose_spec
      have := pen_seq Q.Z.lim Q.Z.pos Q.cA Q.cB Q.cX (fun n => (S n).map (Function.Embedding.subtype _)) (fun n => (hl n).mono fun m hm => by
        obtain ⟨m', _, rfl⟩ := mem_map.mp hm; exact m'.2) (fun n => lf (f n)) (fun n => lf (g n)) τ (fun n m hm => by
          obtain ⟨m', hm', rfl⟩ := mem_map.mp hm
          have := h n m' hm'
          simp only [lf_apply, PiLp.add_apply]
          exact this)
      simp only [card_map] at this
      exact this.mono_left U_le
    pena := fun f g τ S h => by
      have hl := fun n => (Q.form n).choose_spec
      have := pen_seq Q.Z.lim Q.Z.pos Q.cB Q.cA Q.cX (fun n => ((S n).map (Function.Embedding.subtype _)).image fun m => (m.2.1, m.1, m.2.2)) (fun n => ((hl n).mono fun m hm => by
        obtain ⟨m', _, rfl⟩ := mem_map.mp hm; exact m'.2).swap) (fun n => lf (f n)) (fun n => lf (g n)) τ (fun n m hm => by
          obtain ⟨m1, hm1, rfl⟩ := mem_image.mp hm
          obtain ⟨m', hm', rfl⟩ := mem_map.mp hm1
          have := h n m' hm'
          simp only [lf_apply, PiLp.add_apply]
          simp only [add_comm ((Q.S n).bhat _ _)]
          exact this)
      have ci : ∀ n, #(((S n).map (Function.Embedding.subtype _)).image fun m : Q.A n × Q.B n × Q.X n => (m.2.1, m.1, m.2.2)) = #(S n) := fun n => by
        rw [card_image_of_injective _ fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2), card_map]
      simp only [ci] at this
      exact this.mono_left U_le
    gen := fun n i j k h1 h2 h3 => gen3 (Q.S n) (Q.mem n) i.2 j.2 k.2 h1 h2 h3 }
end Dat
end Shapes.Loeb
