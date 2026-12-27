import Bend.StatementH

/-!
# P1080 (separated scales): the exact statements of Theorems 12, 13 and 14
-/
open Finset Filter Topology MeasureTheory
namespace Shapes.Bend

/-- `μ` is a sum of point masses: it lives on a countable set -/
def PointMasses (μ : Measure ℝ) : Prop := ∃ Q : Set ℝ, Q.Countable ∧ μ Qᶜ = 0

/-- along the subsequence `φ` the measures `(1/n) ∑_y (point mass at (r_n(y) - c_n)/D_n)` converge to `μ` on every bounded window
(tested with all continuous functions that are `0` outside a bounded set) -/
def LimitLaw (Y : ℕ → Type) [∀ n, Fintype (Y n)] (r : ∀ n, Y n → ℝ) (c D : ℕ → ℝ) (φ : ℕ → ℕ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → Tendsto (fun k => 1 / (φ k : ℝ) * ∑ y, f ((r (φ k) y - c (φ k)) / D (φ k))) atTop (𝓝 (∫ t, f t ∂μ))

/-- **atomic**: in all windows `(r_n - c_n)/D_n` every limit along a subsequence is a sum of point masses -/
def Atomic (Y : ℕ → Type) [∀ n, Fintype (Y n)] (r : ∀ n, Y n → ℝ) : Prop := ∀ c D : ℕ → ℝ, (∀ n, 0 < D n) → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ], LimitLaw Y r c D φ μ → PointMasses μ

/-- the ratio of two forms at the hubs -/
noncomputable def Shape.ratio {A B X : Type} (S : Shape A B X) (u w : E4 →ₗ[ℝ] ℝ) (k : X) : ℝ := u (S.xhat k) / w (S.xhat k)

/-- `w_n ≠ 0` on the hubs and `u_n/w_n` is different at different hubs -/
def Admissible (A B X : ℕ → Type) (S : ∀ n, Shape (A n) (B n) (X n)) (u w : ℕ → E4 →ₗ[ℝ] ℝ) : Prop :=
  ∀ n, (∀ k, w n ((S n).xhat k) ≠ 0) ∧ Function.Injective ((S n).ratio (u n) (w n))

/-- **Theorem 12**: the hubs have separated scales in one ratio of two forms; nothing is asked of the `a` and `b` -/
def Theorem12 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)), Sizes A B X →
  (∃ u w : ℕ → E4 →ₗ[ℝ] ℝ, Admissible A B X S u w ∧ Atomic X fun n => (S n).ratio (u n) (w n)) → FewMembers A B X S

/-- **Theorem 13**: the `a` have separated scales in every affine picture; nothing is asked of the `b` and of the hubs -/
def Theorem13 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)), Sizes A B X →
  (∀ f : ℕ → E4 →ᵃ[ℝ] ℝ, Atomic A fun n i => f n ((S n).ahat i)) → FewMembers A B X S

/-- the same for the `b` -/
def Theorem13b : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)), Sizes A B X →
  (∀ f : ℕ → E4 →ᵃ[ℝ] ℝ, Atomic B fun n j => f n ((S n).bhat j)) → FewMembers A B X S

/-- the hubs used by a family -/
def Used {A B X : Type} (F : Finset (A × B × X)) : Type := {k : X // ∃ m ∈ F, m.2.2 = k}
noncomputable instance {A B X : Type} [Fintype X] (F : Finset (A × B × X)) : Fintype (Used F) := by classical exact Subtype.fintype _

/-- **Theorem 14** (no condition): if for infinitely many `n` there are families `F_n` with at least `c n²` members, then for all admissible pairs of forms there is a
window `(c_n, D_n)` in which some limit of the hubs is not a sum of point masses; and the same for the hubs used by the families, in the same window.
(`F` is any sequence of families, so this covers every subfamily of order `n²`.) -/
def Theorem14 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)), Sizes A B X →
  ∀ (F : ∀ n, Finset (A n × B n × X n)) (c0 : ℝ), 0 < c0 → (∀ n, (∀ m ∈ F n, (S n).Member m) ∧ NoShare (F n)) → {n : ℕ | c0 * (n : ℝ) ^ 2 ≤ (F n).card}.Infinite →
  ∀ u w : ℕ → E4 →ₗ[ℝ] ℝ, Admissible A B X S u w → ∃ (c D : ℕ → ℝ) (φ : ℕ → ℕ), (∀ n, 0 < D n) ∧ StrictMono φ ∧ (∀ k, c0 * (φ k : ℝ) ^ 2 ≤ (F (φ k)).card) ∧
    (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ LimitLaw X (fun n => (S n).ratio (u n) (w n)) c D φ μ ∧ ¬ PointMasses μ) ∧
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ LimitLaw (fun n => Used (F n)) (fun n k => (S n).ratio (u n) (w n) k.1) c D φ μ ∧ ¬ PointMasses μ
end Shapes.Bend
