import Bend.Statement

/-!
# P1063, case (U): the exact statements of Theorem 7 and Theorem 8
-/
open Finset
namespace Shapes.Bend

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- the point `(w, 1)/t` of `ℝ^4` (with the usual length) -/
noncomputable def lift (w : P3) (t : ℝ) : E4 := (1 / t) • !₂[w.1, w.2.1, w.2.2, 1]

variable {A B X : Type}

/-- the points `a^` -/
noncomputable def Shape.ahat (S : Shape A B X) (i : A) : E4 := lift (S.wa i) (S.ta i)
/-- the points `b^` -/
noncomputable def Shape.bhat (S : Shape A B X) (j : B) : E4 := lift (S.wb j) (-S.tb j)

/-- number of points farther than `R` from the origin -/
noncomputable def outside [Fintype A] (p : A → E4) (R : ℝ) : ℕ := by classical exact (univ.filter fun i => R < ‖p i‖).card

/-- number of points closer than `r` to the set `P` -/
noncomputable def close [Fintype A] (p : A → E4) (P : Set E4) (r : ℝ) : ℕ := by classical exact (univ.filter fun i => Metric.infDist (p i) P < r).card

/-- `P` is a 2-plane of `ℝ^4` (not through the origin in general) -/
def IsPlane (P : AffineSubspace ℝ E4) : Prop := Module.finrank ℝ P.direction = 2

/-- conditions (i) and (ii) of Theorem 7 for a sequence of point sets: most points stay bounded, and no 2-plane has a positive share of them near it -/
def NotAlmostFlat (A : ℕ → Type) [∀ n, Fintype (A n)] (p : ∀ n, A n → E4) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (n0 : ℕ), ∀ n ≥ n0, (outside (p n) R : ℝ) ≤ ε * n) ∧
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ P : AffineSubspace ℝ E4, IsPlane P → (close (p n) P r : ℝ) ≤ ε * n

/-- every family has `o(n²)` members -/
def FewMembers (A B X : ℕ → Type) (S : ∀ n, Shape (A n) (B n) (X n)) : Prop := ∀ δ : ℝ, 0 < δ → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ F : Finset (A n × B n × X n),
  (∀ m ∈ F, (S n).Member m) → NoShare F → (F.card : ℝ) ≤ δ * (n : ℝ) ^ 2

/-- **Theorem 7 of P1063**: if in some affine pictures `T_n` the points `a^` are not almost flat, every family has `o(n²)` members; nothing is asked of the
`b` and of the hubs -/
def Theorem7 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n))
  (T : ℕ → E4 ≃ᵃ[ℝ] E4), (∀ n, Fintype.card (A n) ≤ n ∧ Fintype.card (B n) ≤ n ∧ Fintype.card (X n) ≤ n) →
  NotAlmostFlat A (fun n i => T n ((S n).ahat i)) → FewMembers A B X S

/-- the same with `a` and `b` exchanged -/
def Theorem7b : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n))
  (T : ℕ → E4 ≃ᵃ[ℝ] E4), (∀ n, Fintype.card (A n) ≤ n ∧ Fintype.card (B n) ≤ n ∧ Fintype.card (X n) ≤ n) →
  NotAlmostFlat B (fun n j => T n ((S n).bhat j)) → FewMembers A B X S

/-- **Theorem 8 of P1063** (no condition): a family with at least `c n²` members has a positive share `A'` of the corners `a` that stays almost flat in every
affine picture `T`, for every part `A''` that is not too small and that the picture puts into the unit ball -/
def Theorem8 : Prop := ∀ c δ : ℝ, 0 < c → c < 1 → 0 < δ → δ < 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X]
  (S : Shape A B X) (F : Finset (A × B × X)), Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F →
  c * (n : ℝ) ^ 2 ≤ F.card → ∃ A' : Finset A, κ * n ≤ A'.card ∧ ∀ (T : E4 ≃ᵃ[ℝ] E4) (A'' : Finset A), A'' ⊆ A' → δ * A'.card ≤ A''.card →
    (∀ i ∈ A'', ‖T (S.ahat i)‖ ≤ 1) → ∃ P : AffineSubspace ℝ E4, IsPlane P ∧ ∃ A3 : Finset A, A3 ⊆ A'' ∧ (∀ i ∈ A3, Metric.infDist (T (S.ahat i)) P < δ) ∧
      (1 - δ) * A''.card ≤ A3.card

/-- **Corollary 7.1, first part**: the corners `a` with `|w| ≤ R`, `1/R ≤ t ≤ R`, and at most `K r^d n` of them in every ball of radius `r` around one of them
(`n^(-1/d) ≤ r ≤ 1`), `d > 2` (length of `w` and `(w, t)`: Euclidean) -/
def Corollary71 : Prop := ∀ d K R : ℝ, 2 < d → 0 < K → 1 ≤ R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)]
  (S : ∀ n, Shape (A n) (B n) (X n)), (∀ n, Fintype.card (A n) ≤ n ∧ Fintype.card (B n) ≤ n ∧ Fintype.card (X n) ≤ n) →
  (∀ n i, ‖(!₂[((S n).wa i).1, ((S n).wa i).2.1, ((S n).wa i).2.2] : EuclideanSpace ℝ (Fin 3))‖ ≤ R ∧ 1 / R ≤ (S n).ta i ∧ (S n).ta i ≤ R) →
  (∀ (n : ℕ) i (r : ℝ), (n : ℝ) ^ (-1 / d) ≤ r → r ≤ 1 → ∀ U : Finset (A n),
    (∀ j ∈ U, dist (!₂[((S n).wa j).1, ((S n).wa j).2.1, ((S n).wa j).2.2, (S n).ta j] : E4) !₂[((S n).wa i).1, ((S n).wa i).2.1, ((S n).wa i).2.2, (S n).ta i] ≤ r) →
    (U.card : ℝ) ≤ K * r ^ d * n) → FewMembers A B X S
end Shapes.Bend
