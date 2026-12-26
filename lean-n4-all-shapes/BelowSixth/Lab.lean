import BelowSixth.Frame

/-!
# P707, sections 5, 6, 10: the label of a tetrahedron of the ball (definitions)
A tetrahedron is written in a frame `a b c d` (circular order, `ac` side of the fan at `q`, `bd` of the fan at `p`).
Sides: 0 = `ab`, 1 = `bc`, 2 = `cd`, 3 = `da`.  Faces: 0 = `abc`, 1 = `cda` (`q`-faces), 2 = `dab`, 3 = `bcd` (`p`-faces).
The labels are those of the program star.cpp.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

/-- the label.  Sides: 0 ring side; 1, 2 side of the `p`-fan; 3, 4 side of the `q`-fan (1, 4: `p q x y` positive as seen from the
tetrahedron, 2, 3: negative).  `ac`: `p q a c` is positive seen from `b`; `bd`: `p q b d` is positive seen from `a`.
Faces: 0 entry; 1 fan triangle with hidden face inside; 2 with hidden face in the surface; 3, 4 glued, the diagonal of the neighbour is the
first / second side of the face in the list 0: `ab, bc`; 1: `cd, da`; 2: `da, ab`; 3: `bc, cd`.
`s`: for faces that are no fan triangles `2 A + B`, `A`: `p + face` positive seen from `q`, `B`: `q + face` positive seen from `p`. -/
structure NL where
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  ac : Bool
  bd : Bool
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
deriving DecidableEq

/-- `xy` is an inner side of the fan at `(p,q)` -/
def InS (X : Finset V5) (p q x y : V5) : Prop := ¬ IsFacet X {p, q, x, y} ∧ ∃ T ∈ hole X p, ({q, x, y} : Finset V5) ⊆ T

/-- a ring side with a negative surface tetrahedron -/
def BadR (X : Finset V5) (C : V5 → V4) (p q x y : V5) : Prop :=
  IsFacet X {p, q, x, y} ∧ ∃ z ∈ X \ {p, q, x, y}, ¬ Pos C {p, q, x, y} z

/-- the label `n` of the side `xy`, seen from the corner `z` of the tetrahedron; `tp`, `tq`: the sides that count as sides of the two fans -/
def ELab (X : Finset V5) (C : V5 → V4) (p q : V5) (tp tq : V5 → V5 → Prop) (x y z : V5) (n : ℕ) : Prop :=
  (n = 0 ∧ IsFacet X {p, q, x, y} ∧ Pos C {p, q, x, y} z) ∨ (n = 1 ∧ tp x y ∧ Pos C {p, q, x, y} z) ∨
  (n = 2 ∧ tp x y ∧ ¬ Pos C {p, q, x, y} z) ∨ (n = 3 ∧ tq x y ∧ ¬ Pos C {p, q, x, y} z) ∨ (n = 4 ∧ tq x y ∧ Pos C {p, q, x, y} z)

/-- the pairs of predicates used: `tp`, `tq` for the true ends `p0, q0`, in both roles.  A bad ring side counts as side of the fan at `p0`. -/
def TP (X : Finset V5) (C : V5 → V4) (p0 q0 : V5) (x y : V5) : Prop := InS X p0 q0 x y ∨ BadR X C p0 q0 x y
def TQ (X : Finset V5) (p0 q0 : V5) (x y : V5) : Prop := InS X q0 p0 x y

/-- the two roles: `(p,q,tp,tq)` is `(p0,q0,TP,TQ)` or the same with the ends exchanged -/
def Role (X : Finset V5) (C : V5 → V4) (p0 q0 p q : V5) (tp tq : V5 → V5 → Prop) : Prop :=
  (p = p0 ∧ q = q0 ∧ tp = TP X C p0 q0 ∧ tq = TQ X p0 q0) ∨ (p = q0 ∧ q = p0 ∧ tp = TQ X p0 q0 ∧ tq = TP X C p0 q0)

/-- sign number of a face -/
def SLab (C : V5 → V4) (p q : V5) (τ : Finset V5) (s : ℕ) : Prop :=
  s < 4 ∧ (s / 2 = 1 ↔ Pos C (insert p τ) q) ∧ (s % 2 = 1 ↔ Pos C (insert q τ) p)

/-- meaning of the face number `n` for a face `x y z` whose neighbour has the new corner `u`: `r` = the other end (the fan triangle is in the
fan at `(r,e)`), hidden face `e + face`; `fr1`, `fr2`: the frames of the neighbour for `n = 3, 4` -/
def FLab (X : Finset V5) (C : V5 → V4) (p q e r : V5) (τ : Finset V5) (w : V5) (n s : ℕ) (fr1 fr2 : V5 → Prop) : Prop :=
  (n = 0 ∧ SLab C p q τ s) ∨
  (n = 1 ∧ s = 0 ∧ insert r τ ∈ fan X e r ∧ ¬ IsFacet X (insert e τ)) ∨
  (n = 2 ∧ s = 0 ∧ insert r τ ∈ fan X e r ∧ IsFacet X (insert e τ)) ∨
  (n = 3 ∧ SLab C p q τ s ∧ ∃ u, u ≠ w ∧ insert u τ ∈ ball X p q ∧ fr1 u) ∨
  (n = 4 ∧ SLab C p q τ s ∧ ∃ u, u ≠ w ∧ insert u τ ∈ ball X p q ∧ fr2 u)

/-- `L` is the label of the tetrahedron `abcd` in this frame -/
structure Rel (X : Finset V5) (C : V5 → V4) (p q : V5) (tp tq : V5 → V5 → Prop) (a b c d : V5) (L : NL) : Prop where
  e0 : ELab X C p q tp tq a b c L.l0
  e1 : ELab X C p q tp tq b c d L.l1
  e2 : ELab X C p q tp tq c d a L.l2
  e3 : ELab X C p q tp tq d a b L.l3
  ac : L.ac = true ↔ Pos C {p, q, a, c} b
  bd : L.bd = true ↔ Pos C {p, q, b, d} a
  g0 : FLab X C p q q p {a, b, c} d L.f0 L.s0 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c b u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a b u)
  g1 : FLab X C p q q p {c, d, a} b L.f1 L.s1 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p c a d u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X q p a c d u)
  g2 : FLab X C p q p q {d, a, b} c L.f2 L.s2 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b a u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d a u)
  g3 : FLab X C p q p q {b, c, d} a L.f3 L.s3 (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q b d c u) (fun u => ∃ ω, ω * ω = 1 ∧ Fm ω X p q d b c u)

/-! ## The program's rules for labels -/

/-- `true` if the side with label `l` is negative in a border triangle of a `q`-face (`toq`), or of a `p`-face -/
def neQ (l : ℕ) : Bool := Nat.beq l 1 || Nat.beq l 3
def neP (l : ℕ) : Bool := Nat.beq l 2 || Nat.beq l 4
def b2n (b : Bool) : ℕ := cond b 1 0

/-- (diagonal, first side, second side) negative in the triangle of the face -/
def ng0 (L : NL) : Bool × Bool × Bool := (!L.ac, neQ L.l0, neQ L.l1)
def ng1 (L : NL) : Bool × Bool × Bool := (L.ac, neQ L.l2, neQ L.l3)
def ng2 (L : NL) : Bool × Bool × Bool := (!L.bd, neP L.l3, neP L.l0)
def ng3 (L : NL) : Bool × Bool × Bool := (L.bd, neP L.l1, neP L.l2)

def nn3 (t : Bool × Bool × Bool) : ℕ := Nat.add (b2n t.1) (Nat.add (b2n t.2.1) (b2n t.2.2))

/-- a fan triangle may have these labels: no side of the other fan, not exactly one negative side, and not exactly two if the hidden face is in the surface -/
def okB (sideOk1 sideOk2 : Bool) (t : Bool × Bool × Bool) (n : ℕ) : Bool :=
  sideOk1 && sideOk2 && !Nat.beq (nn3 t) 1 && !(Nat.beq (nn3 t) 2 && Nat.beq n 2)

/-- side labels allowed in a border `q`-face / `p`-face -/
def sq (l : ℕ) : Bool := Nat.beq l 0 || Nat.ble 3 l
def sp (l : ℕ) : Bool := Nat.ble l 2

/-- condition for one face: `s1 s2` = border condition of its sides, `g1 g2` = labels of the sides may be the diagonal of the neighbour -/
def okF (n : ℕ) (s1 s2 g1 g2 : Bool) (t : Bool × Bool × Bool) : Bool :=
  match n with
  | 0 => true
  | 1 => okB s1 s2 t 1
  | 2 => okB s1 s2 t 2
  | 3 => g1
  | 4 => g2
  | _ => false

/-- side of the `p`-fan / of the `q`-fan -/
def isP (l : ℕ) : Bool := Nat.beq l 1 || Nat.beq l 2
def isQ (l : ℕ) : Bool := Nat.beq l 3 || Nat.beq l 4

/-- the label is well formed (function mkProds of star.cpp, without the table of one tetrahedron) -/
def okL (L : NL) : Bool :=
  Nat.ble L.l0 4 && Nat.ble L.l1 4 && Nat.ble L.l2 4 && Nat.ble L.l3 4 &&
  Nat.ble L.s0 3 && Nat.ble L.s1 3 && Nat.ble L.s2 3 && Nat.ble L.s3 3 &&
  okF L.f0 (sq L.l0) (sq L.l1) (isP L.l0) (isP L.l1) (ng0 L) && okF L.f1 (sq L.l2) (sq L.l3) (isP L.l2) (isP L.l3) (ng1 L) &&
  okF L.f2 (sp L.l3) (sp L.l0) (isQ L.l3) (isQ L.l0) (ng2 L) && okF L.f3 (sp L.l1) (sp L.l2) (isQ L.l1) (isQ L.l2) (ng3 L)

/-- ten times the weight of a border face, as (plus, minus): `i` = number of its sides that are no ring sides, the diagonal not counted -/
def wF (n i m : ℕ) : ℤ :=
  match n, m, i with
  | 1, 0, 0 => 32 | 1, 0, 1 => 25 | 1, 0, 2 => 23
  | 2, 0, 0 => 0 | 2, 0, 1 => 0 | 2, 0, 2 => 3
  | 1, 2, 1 => 19 | 1, 2, 2 => 16
  | 1, 3, 2 => 2 | 2, 3, 2 => -21
  | _, _, _ => 0

def nz (l : ℕ) : ℕ := cond (Nat.beq l 0) 0 1

/-- weight of all border faces of the tetrahedron -/
def wN (L : NL) : ℤ :=
  wF L.f0 (nz L.l0 + nz L.l1) (nn3 (ng0 L)) + wF L.f1 (nz L.l2 + nz L.l3) (nn3 (ng1 L)) +
  wF L.f2 (nz L.l3 + nz L.l0) (nn3 (ng2 L)) + wF L.f3 (nz L.l1 + nz L.l2) (nn3 (ng3 L))

/-- entry state of a label with entry face 0 -/
def bas (L : NL) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (b2n L.ac) 2) (b2n (Nat.beq L.l0 2))) 5) L.l1) 4) L.s0

/-- labels 1, 4 and 2, 3 change places when the ends are exchanged -/
def sw (l : ℕ) : ℕ := match l with | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => l
/-- the signs `A`, `B` change places -/
def swS (s : ℕ) : ℕ := Nat.add (Nat.mul (Nat.mod s 2) 2) (Nat.div s 2)

/-- entry state of what hangs behind a glued face: `x` = label of the side that is the diagonal of the neighbour, `y` = label of the other side,
`dn` = the own diagonal is negative in the triangle -/
def cbQ (x y s : ℕ) (dn : Bool) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (b2n (Nat.beq x 1)) 2) (b2n dn)) 5) (sw y)) 4) (swS s)
def cbP (x y s : ℕ) (dn : Bool) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (b2n (Nat.beq x 4)) 2) (b2n dn)) 5) y) 4) s

def cb0 (L : NL) : ℕ := cond (Nat.beq L.f0 3) (cbQ L.l0 L.l1 L.s0 (!L.ac)) (cbQ L.l1 L.l0 L.s0 (!L.ac))
def cb1 (L : NL) : ℕ := cond (Nat.beq L.f1 3) (cbQ L.l2 L.l3 L.s1 L.ac) (cbQ L.l3 L.l2 L.s1 L.ac)
def cb2 (L : NL) : ℕ := cond (Nat.beq L.f2 3) (cbP L.l3 L.l0 L.s2 (!L.bd)) (cbP L.l0 L.l3 L.s2 (!L.bd))
def cb3 (L : NL) : ℕ := cond (Nat.beq L.f3 3) (cbP L.l1 L.l2 L.s3 L.bd) (cbP L.l2 L.l1 L.s3 L.bd)

open Classical in
/-- ten times the weight of the fan triangles on one tetrahedron -/
noncomputable def nWt (X : Finset V5) (C : V5 → V4) (p q : V5) (S : Finset V5) : ℤ :=
  ∑ a ∈ S, ((if insert q (S.erase a) ∈ fan X p q then wt X C p q (insert q (S.erase a)) else 0)
    + (if insert p (S.erase a) ∈ fan X q p then wt X C q p (insert p (S.erase a)) else 0))

/-- all fan triangles on `S` are clean -/
def CleanAt (X : Finset V5) (C : V5 → V4) (p q : V5) (S : Finset V5) : Prop :=
  ∀ a ∈ S, (insert q (S.erase a) ∈ fan X p q → Clean X C p (insert q (S.erase a))) ∧
    (insert p (S.erase a) ∈ fan X q p → Clean X C q (insert p (S.erase a)))

end Shapes.P707
