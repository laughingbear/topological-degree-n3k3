import LeanShapes.Sixth

/-!
# P707, step 1: the exact statements
Convex shapes in 4-space with tetrahedral surface and ALL edges present (every two corners joined by an edge).
Claim of P707: the degree of a vertex map is at most `(1/6 - 2.2e-14) V²`.

This file holds definitions and statements only; nothing is proved here and nothing is assumed here.
`AllEdgesBound` is the claim.  `LocalBound` is the statement about ONE edge that is taken from the computer part of
P707 (sections 6, 9, 10); it is an assumption until it is proved.

Words.  `X` = the corners, written as vectors `(p,1)` of 5-space; `C` = the vertex map (a vector of 4-space for each
corner).  All numbers `wt` are ten times the weights of P707, section 4.
-/
open Finset TwoPolygons

namespace Shapes.P707

/-- every two corners are joined by an edge of the surface -/
def AllEdges (X : Finset V5) : Prop := ∀ a ∈ X, ∀ b ∈ X, a ≠ b → EdgeOf X {a, b}

/-- **The claim of P707** (for `V ≥ 6` corners, any vertex map and counting point in general position). -/
def AllEdgesBound : Prop := ∀ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4),
  6 ≤ X.card → AllEdges X → General X C z →
    (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 6 - 22 / 10 ^ 15) * (X.card : ℝ) ^ 2

/-- any four different corners have independent image vectors -/
def Gen4 (X : Finset V5) (C : V5 → V4) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → D (C a) (C b) (C c) (C d) ≠ 0

/-! ## Signs -/

/-- FACT `(T, B)`: `T` is a set of four corners and `B` is the set of ALL corners beyond the hyperplane through `T`
(all others lie on the other side).  `B = ∅`: `T` is a surface tetrahedron. -/
def Beyond (X T B : Finset V5) : Prop :=
  T ⊆ X ∧ T.card = 4 ∧ B ⊆ X \ T ∧
    ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ T, y x = 0) ∧ (∀ x ∈ B, y x < 0) ∧ ∀ x ∈ X, x ∉ T → x ∉ B → 0 < y x

/-- The tetrahedron `T`, seen as a face of the simplex `T + x`, is POSITIVE: orientation of `T` with `x` on the inner
side, times the sign of the determinant of the four image vectors, is `+`. -/
def Pos (C : V5 → V4) (T : Finset V5) (x : V5) : Prop :=
  ∃ a b c d, T = {a, b, c, d} ∧ 0 < D5 ![a, b, c, d, x] * D (C a) (C b) (C c) (C d)

open Classical in
/-- the corners `i` of the simplex `S` whose opposite face is positive (`λ_i = +`) -/
noncomputable def posSet (C : V5 → V4) (S : Finset V5) : Finset V5 := S.filter fun i => Pos C (S.erase i) i

/-- pattern (5): all five signs are positive -/
def Pat5 (C : V5 → V4) (S : Finset V5) : Prop := posSet C S = S

/-- pattern (1): exactly one sign is positive, at the corner `x` -/
def Pat1 (C : V5 → V4) (S : Finset V5) (x : V5) : Prop := posSet C S = {x}

/-- The fact `(T, B)` is RIGHT (rules (i), (ii), (iii) of P707, section 2). -/
def Right (X : Finset V5) (C : V5 → V4) (T B : Finset V5) : Prop :=
  (B = ∅ → ∀ x ∈ X \ T, Pos C T x) ∧
  (∀ v, B = {v} → Pat5 C (insert v T) ∨ ∃ x ∈ T, Pat1 C (insert v T) x) ∧
  (2 ≤ B.card → ∀ v ∈ B, Odd (posSet C (insert v T)).card)

/-! ## The star of an edge `pq` -/

open Classical in
/-- number of surface tetrahedra at the edge `pq` -/
noncomputable def edgeDeg (X : Finset V5) (p q : V5) : ℕ :=
  ((X.powersetCard 4).filter fun T => IsFacet X T ∧ p ∈ T ∧ q ∈ T).card

open Classical in
/-- the FAN at `(p,q)`: hole tetrahedra at `p` (only `p` is beyond) that contain `q` -/
noncomputable def fan (X : Finset V5) (p q : V5) : Finset (Finset V5) :=
  (X.powersetCard 4).filter fun T => Beyond X T {p} ∧ q ∈ T

open Classical in
/-- the tetrahedra BETWEEN the two fans: exactly `p` and `q` are beyond -/
noncomputable def ball (X : Finset V5) (p q : V5) : Finset (Finset V5) :=
  (X.powersetCard 4).filter fun T => Beyond X T {p, q}

/-- The pair `(p,T)` is CLEAN: pattern (5), or pattern (1) with its three negative faces not in the surface of the
hole. -/
def Clean (X : Finset V5) (C : V5 → V4) (p : V5) (T : Finset V5) : Prop :=
  Pat5 C (insert p T) ∨ ∃ x ∈ T, Pat1 C (insert p T) x ∧ ∀ y ∈ T, y ≠ x → ¬ IsFacet X (insert p (T.erase y))

open Classical in
/-- number of inner sides of the fan triangle `T - q` of the fan at `(p,q)` -/
noncomputable def innerSides (X : Finset V5) (p q : V5) (T : Finset V5) : ℕ :=
  ((T.erase q).filter fun y => ¬ IsFacet X (insert p (T.erase y))).card

open Classical in
/-- Ten times the WEIGHT of the fan triangle `T - q` of the fan at `(p,q)` (P707, section 4).
Pattern (5): mark 0, unmarked ear 32; middle 0 or 25; three inner sides 3 or 23 (first value: hidden face in the
surface).  Pattern (1) positive at `q` (kind X): -21 or 2.  Pattern (1) positive at a corner of the triangle: 19 with
two inner sides, 16 with three.  Not clean: 0. -/
noncomputable def wt (X : Finset V5) (C : V5 → V4) (p q : V5) (T : Finset V5) : ℤ :=
  if Clean X C p T then
    if Pat5 C (insert p T) then
      if IsFacet X (insert p (T.erase q)) then
        (if innerSides X p q T = 3 then 3 else 0)
      else
        (if innerSides X p q T = 1 then 32 else if innerSides X p q T = 2 then 25
          else if innerSides X p q T = 3 then 23 else 0)
    else if Pat1 C (insert p T) q then
      (if IsFacet X (insert p (T.erase q)) then -21 else 2)
    else (if innerSides X p q T = 2 then 19 else 16)
  else 0

/-- ten times the number `F` of P707, section 4, for the edge `pq` -/
noncomputable def F10 (X : Finset V5) (C : V5 → V4) (p q : V5) : ℤ :=
  -100 + ∑ T ∈ fan X p q, wt X C p q T + ∑ T ∈ fan X q p, wt X C q p T

/-! ## The computer part, as a statement about parts of the ball between the two fans -/

/-- a set of tetrahedra is CONNECTED (neighbours have a triangle in common) -/
def Conn (U : Finset (Finset V5)) : Prop :=
  ∀ U' ⊆ U, U'.Nonempty → (∀ A ∈ U', ∀ B ∈ U, (A ∩ B).card = 3 → B ∈ U') → U' = U

/-- The fact `(T, B)` MAY BE USED for the part `A` of the ball (conditions P1' and P2'): all its corners are `p`, `q` or
corners of `A`; it contains `p` or `q`; and a surface tetrahedron `p q c c'` is used only if a fan triangle on the
side `c c'` belongs to `A`. -/
def Usable (X : Finset V5) (p q : V5) (A : Finset (Finset V5)) (T B : Finset V5) : Prop :=
  Beyond X T B ∧ T ∪ B ⊆ insert p (insert q (A.biUnion id)) ∧ (p ∈ T ∪ B ∨ q ∈ T ∪ B) ∧
  (B = ∅ → p ∈ T → q ∈ T → ∃ S ∈ A, ∃ a ∈ S, (T.erase p).erase q ⊆ S.erase a ∧
    (insert q (S.erase a) ∈ fan X p q ∨ insert p (S.erase a) ∈ fan X q p))

/-- `A` is a BAD PART: connected, at most seven tetrahedra, and some usable fact is not right. -/
def BadPart (X : Finset V5) (C : V5 → V4) (p q : V5) (A : Finset (Finset V5)) : Prop :=
  A ⊆ ball X p q ∧ A.Nonempty ∧ Conn A ∧ A.card ≤ 7 ∧ ∃ T B, Usable X p q A T B ∧ ¬ Right X C T B

open Classical in
/-- ten times the sum of the weights of the fan triangles on the tetrahedra of `U` -/
noncomputable def partWt (X : Finset V5) (C : V5 → V4) (p q : V5) (U : Finset (Finset V5)) : ℤ :=
  ∑ S ∈ U, ∑ a ∈ S, ((if insert q (S.erase a) ∈ fan X p q then wt X C p q (insert q (S.erase a)) else 0)
    + (if insert p (S.erase a) ∈ fan X q p then wt X C q p (insert p (S.erase a)) else 0))

open Classical in
/-- number of OPEN ENDS of `U`: triangles on which a tetrahedron of `U` is glued to one of the ball outside `U` -/
noncomputable def openEnds (X : Finset V5) (p q : V5) (U : Finset (Finset V5)) : ℕ :=
  ∑ S ∈ U, (S.filter fun a => ∃ S' ∈ ball X p q, S' ∉ U ∧ S.erase a ⊆ S').card

/-- **ASSUMPTION `LocalBound`: what the computer part of P707 is used for.**
Let `U` be a connected, not empty set of tetrahedra of the ball between the two fans of the edge `pq` such that every
fan triangle on `U` is clean and `U` contains no bad part.  Then the weights of its fan triangles add up to at least
`10.1 - 20 o`, where `o` is the number of open ends (here everything times ten).
`U` = the whole ball gives `F ≥ 1/10` (H1), parts give (H2').
It is stated for real shapes, so it also contains the hand-written step from a real star to the tables: the circular
order of the ring, the sign model of section 6 (P), the matching of patterns, and the lemma of section 10. -/
def LocalBound : Prop := ∀ (X : Finset V5) (C : V5 → V4) (p q : V5) (U : Finset (Finset V5)),
  Config X → 20 ≤ X.card → AllEdges X → Gen4 X C → p ∈ X → q ∈ X → p ≠ q →
  U ⊆ ball X p q → U.Nonempty → Conn U →
  (∀ S ∈ U, ∀ a ∈ S, (insert q (S.erase a) ∈ fan X p q → Clean X C p (insert q (S.erase a))) ∧
    (insert p (S.erase a) ∈ fan X q p → Clean X C q (insert p (S.erase a)))) →
  (∀ A ⊆ U, ¬ BadPart X C p q A) →
  101 - 200 * (openEnds X p q U : ℤ) ≤ partWt X C p q U

/-- What step 2 has to prove. -/
def Step2 : Prop := LocalBound → AllEdgesBound

end Shapes.P707
