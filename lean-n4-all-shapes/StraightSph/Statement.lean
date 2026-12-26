import TwoPolygons.Signs
import Mathlib

/-!
# P822: exact statements (straight 3-spheres)
A STRAIGHT 3-SPHERE is a finite set `K` of tetrahedra; the corners are vectors of 4-space, and a tetrahedron stands for the
cone with flat sides over its four corners.  The cones fill every direction and two of them meet exactly in the cone over their
common corners.  This file holds definitions and statements only.
-/
open Finset TwoPolygons

namespace Straight

/-- the closed cone over a finite set of vectors -/
def cone (S : Finset V4) : Set V4 := {v | ∃ c : V4 → ℝ, (∀ x, 0 ≤ c x) ∧ v = ∑ x ∈ S, c x • x}

/-- **Straight 3-sphere** (complete simplicial fan in 4-space). -/
structure StraightSphere (K : Finset (Finset V4)) : Prop where
  card4 : ∀ T ∈ K, T.card = 4
  /-- the four corners of a tetrahedron are linearly independent -/
  indep : ∀ T ∈ K, LinearIndepOn ℝ id (T : Set V4)
  /-- every vector lies in the cone over some tetrahedron -/
  cover : ∀ v : V4, ∃ T ∈ K, v ∈ cone T
  /-- two cones meet exactly in the cone over the common corners -/
  face : ∀ T ∈ K, ∀ T' ∈ K, cone T ∩ cone T' = cone (T ∩ T')

/-- the corners of `K` -/
def corners {α : Type*} [DecidableEq α] (K : Finset (Finset α)) : Finset α := K.biUnion id

/-- `M` is a set of triangles of `K`, no two with a common edge -/
def EdgeDisjTris (K M : Finset (Finset V4)) : Prop :=
  (∀ t ∈ M, t.card = 3 ∧ ∃ T ∈ K, t ⊆ T) ∧ ∀ t ∈ M, ∀ t' ∈ M, t ≠ t' → (t ∩ t').card ≤ 1

/-- **Theorem 1 of P822**: for every `m ≥ 3` there is a straight 3-sphere with `3m` corners that has `⌊m²/2⌋` triangles, no two
with a common edge. -/
def Theorem1 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ K M : Finset (Finset V4),
  StraightSphere K ∧ (corners K).card = 3 * m ∧ EdgeDisjTris K M ∧ M.card = m ^ 2 / 2

/-- The bracket of Theorem 1 ("for other V add corners inside tetrahedra"): every number `n ≥ 9` of corners. -/
def Theorem1all : Prop := ∀ n : ℕ, 9 ≤ n → ∃ K M : Finset (Finset V4),
  StraightSphere K ∧ (corners K).card = n ∧ EdgeDisjTris K M ∧ M.card = (n / 3) ^ 2 / 2

/-- a complex with corners named `0, ..., n-1` is the list of tetrahedra of a straight 3-sphere with exactly `n` corners -/
def IsStraightType (n : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∃ x : Fin n → V4, Function.Injective x ∧ StraightSphere (A.image fun T => T.image x) ∧ corners A = univ

/-- the same complex up to names of the corners -/
def SameType {n : ℕ} (A B : Finset (Finset (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), B = A.image fun T => T.image σ

/-- **Theorem 2 of P822**: at least `2^((3/64 - o(1)) n²)` combinatorially different straight 3-spheres with `n` corners. -/
def Theorem2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ F : Finset (Finset (Finset (Fin n))),
  (∀ A ∈ F, IsStraightType n A) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) ∧
    (2 : ℝ) ^ ((3 / 64 - ε) * (n : ℝ) ^ 2) ≤ (F.card : ℝ)

end Straight
