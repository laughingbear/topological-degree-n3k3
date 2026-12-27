import Bend.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# P1066: the exact statements of Theorems 16 to 20 and Corollaries 18.1, 19.1

Corners are vectors of `ℝ^5` (usual length). Nothing about a polytope is asked, only what the page uses: the definition of a member by a linear form.
-/
open Finset
namespace Shapes.Bend

abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- three groups of vectors of `ℝ^5` -/
structure Vec (A B X : Type) where
  a : A → E5
  b : B → E5
  x : X → E5

variable {A B X : Type}

/-- **member**: a linear form on `ℝ^5` that is `0` at the three corners and `> 0` at every other corner. (The page asks in addition that the three corners are
independent. For the corners of a polytope, written `(point, 1)`, this is automatic, so there the two definitions agree. For other vectors there may be more members here
than on the page; this makes Theorems 16 to 19 and the corollaries stronger, and in Theorem 20 the hypothesis (UP) then speaks of these members too.) -/
def Vec.Member (C : Vec A B X) (m : A × B × X) : Prop := ∃ y : E5 →ₗ[ℝ] ℝ,
  y (C.a m.1) = 0 ∧ y (C.b m.2.1) = 0 ∧ y (C.x m.2.2) = 0 ∧
  (∀ i, i ≠ m.1 → 0 < y (C.a i)) ∧ (∀ j, j ≠ m.2.1 → 0 < y (C.b j)) ∧ ∀ k, k ≠ m.2.2 → 0 < y (C.x k)

/-- **family**: members, no two with two common corners -/
def Vec.Family (C : Vec A B X) (F : Finset (A × B × X)) : Prop := (∀ m ∈ F, C.Member m) ∧ NoShare F

/-- a vector scaled to length 1 -/
noncomputable def unit (v : E5) : E5 := ‖v‖⁻¹ • v

/-- **picture**: apply `g`, then scale to length 1 -/
noncomputable def Vec.pic (C : Vec A B X) (g : E5 ≃ₗ[ℝ] E5) : Vec A B X := ⟨fun i => unit (g (C.a i)), fun j => unit (g (C.b j)), fun k => unit (g (C.x k))⟩

/-- corners are deleted; the ones with `p`, `q`, `r` stay -/
def Vec.del (C : Vec A B X) (p : A → Prop) (q : B → Prop) (r : X → Prop) : Vec {i // p i} {j // q j} {k // r k} := ⟨fun i => C.a i, fun j => C.b j, fun k => C.x k⟩

/-- at most `n` corners in each group -/
def AtMost (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] : Prop := Fintype.card A ≤ n ∧ Fintype.card B ≤ n ∧ Fintype.card X ≤ n

/-- distance to a linear subspace -/
noncomputable def far (v : E5) (P : Submodule ℝ E5) : ℝ := Metric.infDist v (P : Set E5)

/-- the angle lies in `[s, π - s]` -/
def Apart (s : ℝ) (u v : E5) : Prop := s ≤ InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v ≤ Real.pi - s

/-- the hubs lie in the hyperplanes with unit normals `T i` (hub `k` in the one with number `c k`), and each of them separates `A` from `B` -/
def Separating (C : Vec A B X) {r : ℕ} (T : Fin r → E5) (c : X → Fin r) : Prop := (∀ i, ‖T i‖ = 1) ∧ (∀ k, inner ℝ (T (c k)) (C.x k) = 0) ∧
  (∀ i j, 0 < inner ℝ (T i) (C.a j)) ∧ ∀ i j, inner ℝ (T i) (C.b j) < 0

/-- **Theorem 16 of P1066** (one cut `E`) -/
def Theorem16 : Prop := ∃ K : ℝ, ∀ (n r : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (T : Fin r → (E5 →ₗ[ℝ] ℝ)), AtMost n A B X →
  (∀ k, ∃ i, T i (C.x k) = 0) → (∀ i j, 0 < T i (C.a j)) → (∀ i j, T i (C.b j) < 0) → ∀ (E : E5 →ₗ[ℝ] ℝ) (F : Finset (A × B × X)), C.Family F →
  (∀ m ∈ F, (0 < E (C.a m.1) ∧ 0 < E (C.b m.2.1) ∧ E (C.x m.2.2) < 0) ∨ (E (C.a m.1) < 0 ∧ E (C.b m.2.1) < 0 ∧ 0 < E (C.x m.2.2))) →
  (F.card : ℝ) ≤ K * (r : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)

/-- condition (ii): no 3-dimensional linear subspace has a positive share of the vectors near it -/
def NotNear (V : ℕ → Type) [∀ n, Fintype (V n)] (p : ∀ n, V n → E5) : Prop := ∀ ε : ℝ, 0 < ε → ∃ r0 : ℝ, 0 < r0 ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ P : Submodule ℝ E5, Module.finrank ℝ P = 3 → ∀ U : Finset (V n), (∀ i ∈ U, far (p n i) P ≤ r0) → (U.card : ℝ) ≤ ε * n

/-- `r n = o(n)` -/
def Small (r : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, (r n : ℝ) ≤ ε * n

/-- every family has `o(n²)` members -/
def Few (A B X : ℕ → Type) (C : ∀ n, Vec (A n) (B n) (X n)) : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ F : Finset (A n × B n × X n),
  (C n).Family F → (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- condition (i): for all hyperplanes but some that hold at most `ε n` hubs, all but `ε n` of the vectors `p` have distance `≥ 1/R` from the hyperplane -/
def Away (V X : ℕ → Type) [∀ n, Fintype (V n)] (p : ∀ n, V n → E5) (r : ℕ → ℕ) (T : ∀ n, Fin (r n) → E5) (c : ∀ n, X n → Fin (r n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∃ J : Finset (Fin (r n)), (∀ U : Finset (X n), (∀ k ∈ U, c n k ∈ J) → (U.card : ℝ) ≤ ε * n) ∧
    ∀ i ∉ J, ∀ U : Finset (V n), (∀ j ∈ U, |inner ℝ (T n i) (p n j)| < 1 / R) → (U.card : ℝ) ≤ ε * n

/-- **Theorem 17 of P1066**: `o(n)` hyperplanes; in the pictures `g n` the corners `a` are not near a 3-dimensional subspace -/
def Theorem17 : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)) (g : ℕ → E5 ≃ₗ[ℝ] E5)
  (r : ℕ → ℕ) (T : ∀ n, Fin (r n) → E5) (c : ∀ n, X n → Fin (r n)), (∀ n, AtMost n (A n) (B n) (X n)) → Small r →
  (∀ n, Separating ((C n).pic (g n)) (T n) (c n)) → Away A X (fun n => ((C n).pic (g n)).a) r T c → NotNear A (fun n => ((C n).pic (g n)).a) → Few A B X C

/-- the same with `a` and `b` exchanged -/
def Theorem17b : Prop := ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)) (g : ℕ → E5 ≃ₗ[ℝ] E5)
  (r : ℕ → ℕ) (T : ∀ n, Fin (r n) → E5) (c : ∀ n, X n → Fin (r n)), (∀ n, AtMost n (A n) (B n) (X n)) → Small r →
  (∀ n, Separating ((C n).pic (g n)) (T n) (c n)) → Away B X (fun n => ((C n).pic (g n)).b) r T c → NotNear B (fun n => ((C n).pic (g n)).b) → Few A B X C

/-- a share `d` of `n²` members with all three corners (in the picture) within `r0` of one 3-dimensional linear subspace -/
def Share (C : Vec A B X) (F : Finset (A × B × X)) (n : ℕ) (d r0 : ℝ) : Prop := ∃ P : Submodule ℝ E5, Module.finrank ℝ P = 3 ∧ ∃ G ⊆ F, d * (n : ℝ) ^ 2 ≤ G.card ∧
  ∀ m ∈ G, far (C.a m.1) P ≤ r0 ∧ far (C.b m.2.1) P ≤ r0 ∧ far (C.x m.2.2) P ≤ r0

/-- **Theorem 18** for the numbers `c` and `del` -/
def Eighteen (c del : ℝ) : Prop := ∀ s0 r0 : ℝ, 0 < s0 → s0 < 1 → 0 < r0 → r0 < 1 → ∃ kap : ℝ, 0 < kap ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (g : E5 ≃ₗ[ℝ] E5) (r : ℕ) (T : Fin r → E5) (k : X → Fin r) (F : Finset (A × B × X)),
  AtMost n A B X → (r : ℝ) ≤ kap * n → Separating (C.pic g) T k → C.Family F → c * (n : ℝ) ^ 2 ≤ F.card →
  (∀ m ∈ F, s0 ≤ inner ℝ (T (k m.2.2)) ((C.pic g).a m.1) ∧ Apart s0 ((C.pic g).a m.1) ((C.pic g).b m.2.1)) → Share (C.pic g) F n del r0

/-- the three angles of every member lie in `[s0, π - s0]` -/
def Wide (C : Vec A B X) (F : Finset (A × B × X)) (s0 : ℝ) : Prop := ∀ m ∈ F, Apart s0 (C.a m.1) (C.b m.2.1) ∧ Apart s0 (C.a m.1) (C.x m.2.2) ∧ Apart s0 (C.b m.2.1) (C.x m.2.2)

/-- setting (B), one side bent: `a = (1, a2, p)`, `b = (0, 1, q)`, `x = (1, t, w)`, `t > a2` for all pairs -/
def Vec.OneSide (C : Vec A B X) : Prop := (∀ i, C.a i 0 = 1) ∧ (∀ j, C.b j 0 = 0 ∧ C.b j 1 = 1) ∧ (∀ k, C.x k 0 = 1) ∧ ∀ i k, C.a i 1 < C.x k 1

/-- **Theorem 19** for the numbers `c` and `del` -/
def Nineteen (c del : ℝ) : Prop := ∀ s0 r0 : ℝ, 0 < s0 → s0 < 1 → 0 < r0 → r0 < 1 → ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (g : E5 ≃ₗ[ℝ] E5) (F : Finset (A × B × X)),
  AtMost n A B X → C.OneSide → C.Family F → c * (n : ℝ) ^ 2 ≤ F.card → Wide (C.pic g) F s0 → Share (C.pic g) F n del r0

/-- a class of configurations; it may depend on `n` -/
abbrev Class := ℕ → ∀ A B X : Type, Vec A B X → Prop

/-- closed under deletion of corners -/
def Class.Closed (Q : Class) : Prop := ∀ (n : ℕ) (A B X : Type) (C : Vec A B X), Q n A B X C → ∀ (p : A → Prop) (q : B → Prop) (r : X → Prop), Q n _ _ _ (C.del p q r)

/-- **(UP)**: if a hyperplane separates `X` strictly from `A ∪ B`, a family has at most `f n` members -/
def Class.UP (Q : Class) (f : ℕ → ℝ) : Prop := ∀ (n : ℕ) (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X), Q n A B X C → AtMost n A B X →
  (∃ E : E5 →ₗ[ℝ] ℝ, (∀ i, 0 < E (C.a i)) ∧ (∀ j, 0 < E (C.b j)) ∧ ∀ k, E (C.x k) < 0) → ∀ F : Finset (A × B × X), C.Family F → (F.card : ℝ) ≤ f n

/-- **Theorem 20** for the numbers `c` and `del`: `n0` depends on `s0`, `r0` and `f` (and `c`), not on the class -/
def Twenty (c del : ℝ) : Prop := ∀ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) →
  ∀ s0 r0 : ℝ, 0 < s0 → s0 < 1 → 0 < r0 → r0 < 1 → ∃ n0 : ℕ, ∀ Q : Class, Q.Closed → Q.UP f → ∀ n ≥ n0,
  ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (g : E5 ≃ₗ[ℝ] E5) (F : Finset (A × B × X)),
  AtMost n A B X → Q n A B X C → C.Family F → c * (n : ℝ) ^ 2 ≤ F.card → Wide (C.pic g) F s0 → Share (C.pic g) F n del r0

/-- **Theorems 18, 19 and 20 of P1066**, all three with the same `del`, which depends on `c` only -/
def Theorem18to20 : Prop := ∀ c : ℝ, 0 < c → c < 1 → ∃ del : ℝ, 0 < del ∧ Eighteen c del ∧ Nineteen c del ∧ Twenty c del

/-- one of the three groups (scaled to length 1) is not near a 3-dimensional subspace -/
def OneNotNear (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)) : Prop :=
  NotNear A (fun n i => unit ((C n).a i)) ∨ NotNear B (fun n i => unit ((C n).b i)) ∨ NotNear X (fun n i => unit ((C n).x i))

/-- all coordinates at most `R` in size -/
def Vec.Bdd (C : Vec A B X) (R : ℝ) : Prop := (∀ i l, |C.a i l| ≤ R) ∧ (∀ j l, |C.b j l| ≤ R) ∧ ∀ k l, |C.x k l| ≤ R

/-- **Corollary 18.1 of P1066**: `a = (1, a2, p)`, `b = (b1, 1, q)`, `x = (c1, c2, w)`; at most `r n = o(n)` different ratios `c2 : c1` (two hubs with one number
`ρ` have the same ratio) -/
def Corollary181 : Prop := ∀ R : ℝ, 0 < R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)),
  (∀ n, AtMost n (A n) (B n) (X n)) → (∀ n, (C n).Bdd R) → (∀ n i, (C n).a i 0 = 1) → (∀ n j, (C n).b j 1 = 1) →
  (∀ n i j, 1 / R ≤ 1 - (C n).a i 1 * (C n).b j 0) → (∀ n k, 1 / R ^ 2 ≤ (C n).x k 0 ^ 2 + (C n).x k 1 ^ 2) →
  (∀ n i k, 1 / R ≤ (C n).x k 1 - (C n).a i 1 * (C n).x k 0) → (∀ n j k, 1 / R ≤ (C n).x k 0 - (C n).b j 0 * (C n).x k 1) →
  ∀ (r : ℕ → ℕ) (ρ : ∀ n, X n → Fin (r n)), Small r → (∀ n k k', ρ n k = ρ n k' → (C n).x k 0 * (C n).x k' 1 = (C n).x k' 0 * (C n).x k 1) →
  OneNotNear A B X C → Few A B X C

/-- **Corollary 19.1 of P1066**: `a = (1, a2, p)`, `b = (0, 1, q)`, `x = (1, t, w)`, any number of ratios -/
def Corollary191 : Prop := ∀ R : ℝ, 0 < R → ∀ (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (C : ∀ n, Vec (A n) (B n) (X n)),
  (∀ n, AtMost n (A n) (B n) (X n)) → (∀ n, (C n).Bdd R) → (∀ n, (C n).OneSide) → (∀ n i k, 1 / R ≤ (C n).x k 1 - (C n).a i 1) →
  OneNotNear A B X C → Few A B X C
end Shapes.Bend
