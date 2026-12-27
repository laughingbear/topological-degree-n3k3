import Bend.StatementU

/-!
# P1064 (Theorem 10, Corollaries 10.1, 10.2) and P1065 (Lemma P, Theorem 11, Corollaries 11.1 to 11.4): the exact statements
-/
open Finset Filter Topology
namespace Shapes.Bend

variable {A B X : Type}

/-- the points `x^ = (w, 1)` of the hubs -/
noncomputable def Shape.xhat (S : Shape A B X) (k : X) : E4 := lift (S.wx k) 1

/-- the angle between a vector and a linear subspace -/
noncomputable def ang (x : E4) (V : Submodule ℝ E4) : ℝ := Real.arcsin (Metric.infDist x (V : Set E4) / ‖x‖)

/-- a 2-dimensional linear subspace -/
def IsPlane0 (V : Submodule ℝ E4) : Prop := Module.finrank ℝ V = 2

/-- **Theorem 10 of P1064.** `T` is the affine picture: `a^ ↦ T a^`, `b^ ↦ g b^ - c`, `x^ ↦ g x^` with `T z = g z + c` -/
def Theorem10 : Prop := ∀ c : ℝ, 0 < c → c < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ r s0 : ℝ, 0 < r → r < 1 → 0 < s0 → s0 < 1 → ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (S : Shape A B X) (T : E4 ≃ᵃ[ℝ] E4) (F : Finset (A × B × X)),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F → c * (n : ℝ) ^ 2 ≤ F.card →
  (∀ m ∈ F, ‖T (S.ahat m.1)‖ ≤ 1 ∧ s0 ≤ ‖T.linear (S.ahat m.1 + S.bhat m.2.1)‖) →
  ∃ W : AffineSubspace ℝ E4, IsPlane W ∧ ∃ G ⊆ F, δ * (n : ℝ) ^ 2 ≤ G.card ∧ ∀ m ∈ G,
    Metric.infDist (T (S.ahat m.1)) W ≤ r ∧ Metric.infDist (-(T.linear (S.bhat m.2.1) - T 0)) W ≤ r ∧ ang (T.linear (S.xhat m.2.2)) W.direction ≤ r

/-- **Lemma P of P1065** (a bounded picture always exists), `K0 = 9^4` -/
def LemmaP : Prop := ∀ (c : ℝ) (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (S : Shape A B X) (g : E4 ≃ₗ[ℝ] E4) (F : Finset (A × B × X)),
  0 < c → c < 1 → 16 * 9 ^ 4 / c ≤ n → Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F → c * (n : ℝ) ^ 2 ≤ F.card →
  ∃ (z : E4) (q : ℝ), 0 < q ∧ ∃ G ⊆ F, c ^ 2 * (n : ℝ) ^ 2 / (64 * 9 ^ 4) ≤ G.card ∧
    ((∀ m ∈ G, ‖g (S.ahat m.1) - z‖ ≤ q ∧ q ≤ ‖g (S.ahat m.1 + S.bhat m.2.1)‖) ∨ ∀ m ∈ G, ‖g (S.bhat m.2.1) - z‖ ≤ q ∧ q ≤ ‖g (S.ahat m.1 + S.bhat m.2.1)‖)

/-- **Theorem 11 of P1065** (no condition on the `a` and `b`), with the sentence on the hubs -/
def Theorem11 : Prop := ∀ c : ℝ, 0 < c → c < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] [DecidableEq X] (S : Shape A B X) (g : E4 ≃ₗ[ℝ] E4) (F : Finset (A × B × X)),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F → c * (n : ℝ) ^ 2 ≤ F.card →
  ∃ V : Submodule ℝ E4, IsPlane0 V ∧ ∃ G ⊆ F, δ * (n : ℝ) ^ 2 ≤ G.card ∧ (∀ m ∈ G, ang (g (S.xhat m.2.2)) V ≤ r) ∧ δ * n ≤ (G.image fun m => m.2.2).card

/-- number of points within the angle `r` of `V` -/
noncomputable def nearV {Y : Type} [Fintype Y] (p : Y → E4) (V : Submodule ℝ E4) (r : ℝ) : ℕ := by classical exact (univ.filter fun k => ang (p k) V ≤ r).card

/-- the hubs do not pile up near a line in the projective pictures `g_n` (a line of the hyperplane = a 2-dimensional linear subspace) -/
def NoPile (Y : ℕ → Type) [∀ n, Fintype (Y n)] (p : ∀ n, Y n → E4) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ V : Submodule ℝ E4, IsPlane0 V → (nearV (p n) V r : ℝ) ≤ ε * n

def Sizes (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] : Prop :=
  ∀ n, Fintype.card (A n) ≤ n ∧ Fintype.card (B n) ≤ n ∧ Fintype.card (X n) ≤ n

/-- **Corollary 11.1** -/
def Corollary111 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)) (g : ℕ → E4 ≃ₗ[ℝ] E4),
  Sizes A B X → NoPile X (fun n k => g n ((S n).xhat k)) → FewMembers A B X S

/-- length of `w` in `ℝ^3` -/
noncomputable def len (w : P3) : ℝ := ‖(!₂[w.1, w.2.1, w.2.2] : EuclideanSpace ℝ (Fin 3))‖

/-- the hubs are `d`-regular from above: every ball of radius `q` (`n^(-1/d) ≤ q ≤ 1`) around a hub holds at most `K q^d n` hubs -/
def RegularHubs (A B X : ℕ → Type) (S : ∀ n, Shape (A n) (B n) (X n)) (d K : ℝ) : Prop :=
  ∀ (n : ℕ) (i : X n) (q : ℝ), (n : ℝ) ^ (-1 / d) ≤ q → q ≤ 1 → ∀ U : Finset (X n), (∀ j ∈ U, len ((S n).wx j - (S n).wx i) ≤ q) → (U.card : ℝ) ≤ K * q ^ d * n

/-- **Corollary 11.2, first case** -/
def Corollary112a : Prop := ∀ d K : ℝ, 1 < d → 0 < K → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)),
  Sizes A B X → (∀ n k, len ((S n).wx k) ≤ 1) → RegularHubs A B X S d K → FewMembers A B X S

/-- **Corollary 11.2, second case**: the measures `(1/n)·(number of hubs)` converge weakly to a finite measure that gives `0` to every line -/
def Corollary112b : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n))
  (μ : MeasureTheory.Measure P3) [MeasureTheory.IsFiniteMeasure μ], Sizes A B X → (∀ n k, len ((S n).wx k) ≤ 1) →
  (∀ f : P3 → ℝ, Continuous f → (∃ C, ∀ w, |f w| ≤ C) → Tendsto (fun n : ℕ => 1 / (n : ℝ) * ∑ k, f ((S n).wx k)) atTop (𝓝 (∫ w, f w ∂μ))) →
  (∀ p v : P3, v ≠ 0 → μ {w | ∃ t : ℝ, w = p + t • v} = 0) → FewMembers A B X S

/-- **Corollary 11.3** (what a counterexample must look like) -/
def Corollary113 : Prop := ∀ c1 : ℝ, 0 < c1 → c1 < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] [DecidableEq X] (S : Shape A B X) (F : Finset (A × B × X)),
  Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F →
  ∀ (G : Finset (A × B × X)) (g : E4 ≃ₗ[ℝ] E4), G ⊆ F → c1 * (n : ℝ) ^ 2 ≤ G.card →
  ∃ V : Submodule ℝ E4, IsPlane0 V ∧ ∃ Y ⊆ G.image fun m => m.2.2, δ * n ≤ Y.card ∧ ∀ k ∈ Y, ang (g (S.xhat k)) V ≤ r

/-- **Corollary 11.4** (boundedly many classes of hubs, each with its own pictures) -/
def Corollary114 : Prop := ∀ (k : ℕ) (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n))
  (cl : ∀ n, X n → Fin k) (g : ℕ → Fin k → E4 ≃ₗ[ℝ] E4), Sizes A B X →
  (∀ i, NoPile (fun n => {y : X n // cl n y = i}) fun n y => g n i ((S n).xhat y.1)) → FewMembers A B X S

/-- the `a` stay in a bounded region away from the hyperplane -/
def BoundedA (A B X : ℕ → Type) (S : ∀ n, Shape (A n) (B n) (X n)) (R : ℝ) : Prop := ∀ n i, len ((S n).wa i) ≤ R ∧ 1 / R ≤ (S n).ta i ∧ (S n).ta i ≤ R

/-- **Corollary 10.1 of P1064** -/
def Corollary101 : Prop := ∀ R : ℝ, 1 ≤ R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)),
  Sizes A B X → BoundedA A B X S R → NoPile X (fun n k => (S n).xhat k) → FewMembers A B X S

/-- **Corollary 10.2 of P1064** -/
def Corollary102 : Prop := ∀ R d K : ℝ, 1 ≤ R → 1 < d → 0 < K → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)),
  Sizes A B X → BoundedA A B X S R → (∀ n k, len ((S n).wx k) ≤ R) → RegularHubs A B X S d K → FewMembers A B X S
end Shapes.Bend
