import LeanShapes.Moves

/-!
# Flags, counted tetrahedron by tetrahedron (P648, sections 1, 5, 6)
-/
open Finset

namespace Shapes

/-! ## The finite table: which of the six edges of one tetrahedron do not have degree 4 -/

/-- The state of the edge `{i, j}` of a tetrahedron with corners `0,1,2,3`, from six yes/no values. -/
def st (p01 p02 p03 p12 p13 p23 : Bool) : Fin 4 → Fin 4 → Bool := fun i j =>
  match i, j with
  | 0, 1 => p01 | 1, 0 => p01 | 0, 2 => p02 | 2, 0 => p02 | 0, 3 => p03 | 3, 0 => p03
  | 1, 2 => p12 | 2, 1 => p12 | 1, 3 => p13 | 3, 1 => p13 | 2, 3 => p23 | 3, 2 => p23
  | _, _ => false

/-- all four cross edges have degree 4 (`w i j = true` means: the edge does NOT have degree 4) -/
def gd (w : Fin 4 → Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Bool :=
  !(w (σ 0) (σ 2) || w (σ 0) (σ 3) || w (σ 1) (σ 2) || w (σ 1) (σ 3))

/-- not good, but the two cross edges at the first corner, or the two at the third corner, have degree 4 -/
def nw (w : Fin 4 → Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Bool :=
  !(gd w σ) && (!(w (σ 0) (σ 2) || w (σ 0) (σ 3)) || !(w (σ 0) (σ 2) || w (σ 1) (σ 2)))

def nG (w : Fin 4 → Fin 4 → Bool) : ℕ := (univ.filter fun σ => gd w σ = true).card
def nN (w : Fin 4 → Fin 4 → Bool) : ℕ := (univ.filter fun σ => nw w σ = true).card
def nB (w : Fin 4 → Fin 4 → Bool) : ℕ :=
  (w 0 1).toNat + (w 0 2).toNat + (w 0 3).toNat + (w 1 2).toNat + (w 1 3).toNat + (w 2 3).toNat
/-- bad tetrahedron: no good flag -/
def isBad (w : Fin 4 → Fin 4 → Bool) : ℕ := if nG w = 0 then 1 else 0
/-- two non-4 edges with a common corner -/
def adj (w : Fin 4 → Fin 4 → Bool) : Bool :=
  (w 0 1 && w 0 2) || (w 0 1 && w 0 3) || (w 0 2 && w 0 3) || (w 1 0 && w 1 2) || (w 1 0 && w 1 3) || (w 1 2 && w 1 3)
  || (w 2 0 && w 2 1) || (w 2 0 && w 2 3) || (w 2 1 && w 2 3) || (w 3 0 && w 3 1) || (w 3 0 && w 3 2) || (w 3 1 && w 3 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The whole case table of P648, checked over all 64 states of a tetrahedron. -/
lemma table : ∀ p01 p02 p03 p12 p13 p23 : Bool,
    let w := st p01 p02 p03 p12 p13 p23
    let b0 := if nB w = 0 then 1 else 0
    let b1 := if nB w = 1 then 1 else 0
    (nG w ≤ 8 + 16 * b0) ∧ (8 ≤ nG w + 8 * isBad w) ∧ (nN w ≤ 24 * isBad w + 16 * b1) ∧
      (2 * b0 + b1 + nB w ≤ 2 + 4 * isBad w) ∧ (isBad w = 1 → adj w = true) := by
  decide +kernel

end Shapes
