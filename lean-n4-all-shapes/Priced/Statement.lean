import BelowSixth.FinalStep

/-!
# P881 (window E), step 1: exact statements
Convex shapes in 4-space with tetrahedral surface and ALL edges present.  Definitions and statements only.
Unit of all prices and weights: `U = 1/70`.
`PPrice` = (P-price) and `HFin` = (H) of P881, section 7, are the two assumptions; both are stated for real shapes, for any
list of patterns.  `Section7` is the theorem of P881, section 7: it follows from these two.
-/
open Finset TwoPolygons

namespace Shapes.P707.Priced

/-- the numbers and weights of P881, section 4 -/
structure Wts where
  (c0 al be de m u a1 a2 bs bi M b2 Xb h OM : ℝ)

/-- `eps = c0/2 - al - be` -/
noncomputable def Wts.eps (W : Wts) : ℝ := W.c0 / 2 - W.al - W.be

/-- `def` as a function of the number `a` of positive signs at the corners of `T`: 2, 0, 1, 2, 0 -/
def dfn (a : ℕ) : ℝ := if a = 0 then 2 else if a = 1 then 0 else if a = 2 then 1 else if a = 3 then 2 else 0

/-- pattern (5) or (1), read off `s` = "the sign of `T` itself is positive" and `a` -/
def patn (s : Bool) (a : ℕ) : Prop := (s = true ∧ a = 4) ∨ (s = false ∧ a = 1)

open Classical in
/-- **Section 4 of P881: what the weights must obey.** `a` = positive faces at `v` (so `z = 4 - a`), `j` = inner faces,
`n` = negative surface faces; `n ≥ z - j`, `n ≤ 4 - j`, `n ≤ z`. -/
structure Budget (W : Wts) : Prop where
  j1 : 3 * W.m ≤ W.al - W.de - W.c0 / 2
  j2 : 2 * W.u + 2 * W.a1 ≤ W.al
  j3 : W.bs + 3 * W.a2 ≤ W.al + W.de
  j4 : 4 * W.bi ≤ W.al + 2 * W.de
  x3 : W.Xb + 3 * W.M ≤ W.al + 3 * W.be + W.de
  x4 : W.h + 3 * W.b2 ≤ W.al + 3 * W.be + 2 * W.de
  om : ∀ (s : Bool) (a j n : ℕ), 1 ≤ j → 4 ≤ a + n + j → n + j ≤ 4 → n + a ≤ 4 → (patn s a → 1 ≤ n) →
    4 * W.OM ≤ W.al + W.be * (4 - a) + W.de * (j - 2) - (if j = 1 then W.c0 / 2 else 0) + 70 * dfn a
      + (if ¬ Odd (a + if s then 1 else 0) then 21 else 0) - (if patn s a then 0 else 4) + n * ((151 - 4 * W.be) / 4)
  om0 : 0 ≤ W.OM
  c00 : 0 ≤ W.c0

open Classical in
/-- **Weight of the fan triangle `T - q` of the fan at `(p,q)`** (table of section 4; an edge of degree 3 has a triangle
without inner side, it gets 0). -/
noncomputable def wtP (W : Wts) (X : Finset V5) (C : V5 → V4) (p q : V5) (T : Finset V5) : ℝ :=
  if Clean X C p T then
    if Pat5 C (insert p T) then
      if IsFacet X (insert p (T.erase q)) then
        (if innerSides X p q T = 1 then W.m else if innerSides X p q T = 2 then W.a1 else if innerSides X p q T = 3 then W.bs else 0)
      else
        (if innerSides X p q T = 1 then W.u else if innerSides X p q T = 2 then W.a2 else if innerSides X p q T = 3 then W.bi else 0)
    else if Pat1 C (insert p T) q then
      (if IsFacet X (insert p (T.erase q)) then W.Xb else W.h)
    else (if innerSides X p q T = 2 then W.M else W.b2)
  else W.OM

/-! ## Section 5: the broken facts of the star `pq` -/

open Classical in
/-- F0, with the end `a` in `T` and the end `b` outside: negative surface tetrahedra, the three other corners on the ring -/
noncomputable def F0 (X : Finset V5) (C : V5 → V4) (a b : V5) : Finset (Finset V5) :=
  (tets X).filter fun T => ¬ PosT X C T ∧ a ∈ T ∧ b ∉ T ∧ T.erase a ⊆ ring' X a b

open Classical in
/-- F1, with `a` in `T` and `b` not in `T + c`: hole pairs `(c,T)`, neither pattern (5) nor (1), the four other corners on
the ring -/
noncomputable def F1 (X : Finset V5) (C : V5 → V4) (a b : V5) : Finset (Σ _ : V5, Finset V5) :=
  (X.sigma fun c => hole X c).filter fun x => ¬ Pat C x.1 x.2 ∧ a ∈ x.2 ∧ b ∉ x.2 ∧ b ≠ x.1 ∧ insert x.1 (x.2.erase a) ⊆ ring' X a b

open Classical in
/-- F3: four ring corners `T`, exactly `a`, `b` and one ring corner `c` beyond, `(T,c)` even -/
noncomputable def F3 (X : Finset V5) (C : V5 → V4) (a b : V5) : Finset (Σ _ : V5, Finset V5) :=
  (X.sigma fun _ => X.powersetCard 4).filter fun x => insert x.1 x.2 ⊆ ring' X a b ∧ x.1 ∉ x.2 ∧ Beyond X x.2 {a, b, x.1} ∧ EvenP C x.2 x.1

/-! ## Section 6: the place of a broken fact -/

/-- `S` lies in every connected part of `B` whose corners include `c` -/
def InAll (B : Finset (Finset V5)) (c : Finset V5) (P : Finset (Finset V5)) : Prop :=
  P ⊆ B ∧ ∀ O ⊆ B, O.Nonempty → Conn O → c ⊆ O.biUnion id → ∃ S ∈ P, S ∈ O

open Classical in
/-- the one tetrahedron `n(C)` of Lemma 4 -/
noncomputable def place (B : Finset (Finset V5)) (c : Finset V5) : Finset V5 := if h : ∃ S, InAll B c {S} then h.choose else ∅

open Classical in
/-- the one or two tetrahedra of Lemma 4 for three corners -/
noncomputable def places (B : Finset (Finset V5)) (c : Finset V5) : Finset (Finset V5) :=
  if h : ∃ P, P.card ≤ 2 ∧ InAll B c P then h.choose else ∅

open Classical in
/-- damage of `S` from the facts with the end `a` in `T` (F0, F1), and from F2 at `a` -/
noncomputable def half (X : Finset V5) (C : V5 → V4) (B : Finset (Finset V5)) (a b : V5) (S : Finset V5) : ℕ :=
  3 * ((F0 X C a b).filter fun T => S ∈ places B (T.erase a)).card
    + ((F1 X C a b).filter fun x => place B (insert x.1 (x.2.erase a)) = S).card + if EvenP C S a then 3 else 0

open Classical in
/-- **Damage of the tetrahedron `S` of the tree of the star `pq`** (units) -/
noncomputable def dmg (X : Finset V5) (C : V5 → V4) (p q : V5) (S : Finset V5) : ℕ :=
  half X C (ball X p q) p q S + half X C (ball X p q) q p S + ((F3 X C p q).filter fun x => place (ball X p q) (insert x.1 x.2) = S).card

/-! ## Section 7 -/

/-- a real star of degree at least 4 -/
structure Star (X : Finset V5) (C : V5 → V4) (p q : V5) : Prop where
  hX : Config X
  h8 : 8 ≤ X.card
  hall : AllEdges X
  gen : Gen4 X C
  hp : p ∈ X
  hq : q ∈ X
  hpq : p ≠ q
  deg : edgeDeg X p q ≠ 3

/-- all fan triangles at the tetrahedra of `O` are clean -/
def CleanOn (X : Finset V5) (C : V5 → V4) (p q : V5) (O : Finset (Finset V5)) : Prop :=
  ∀ S ∈ O, ∀ a ∈ S, (insert q (S.erase a) ∈ fan X p q → Clean X C p (insert q (S.erase a))) ∧
    (insert p (S.erase a) ∈ fan X q p → Clean X C q (insert p (S.erase a)))

/-- **A list of patterns with prices** (excluded single types included, with price 3): `occ X C p q O r` = "a listed pattern of
price `r` occurs in the star `pq` as the part `O`". -/
structure PatList where
  occ : Finset V5 → (V5 → V4) → V5 → V5 → Finset (Finset V5) → ℕ → Prop
  le3 : ∀ X C p q O r, occ X C p q O r → r ≤ 3

/-- the listed patterns that count: on a connected part `O` of the tree with clean border triangles only -/
def PatList.at (L : PatList) (X : Finset V5) (C : V5 → V4) (p q : V5) (O : Finset (Finset V5)) (r : ℕ) : Prop :=
  O ⊆ ball X p q ∧ O.Nonempty ∧ Conn O ∧ CleanOn X C p q O ∧ L.occ X C p q O r

/-- **ASSUMPTION (P-price)**: where a listed pattern occurs, the damage is at least its price. -/
def PPrice (L : PatList) : Prop := ∀ X C p q, Star X C p q → ∀ O r, L.at X C p q O r → r ≤ ∑ S ∈ O, dmg X C p q S

/-- **ASSUMPTION (H), for real stars**: for every way to give the tetrahedra damages 0, 1, 2, 3 such that every listed pattern
that occurs has total damage at least its price, `-c0 + weights + damages ≥ 0`.  (It contains the step from a real star to the
labelled trees of the dynamic program, with the lemma on ring sides with a negative tetrahedron.) -/
def HFin (W : Wts) (L : PatList) : Prop := ∀ X C p q, Star X C p q → ∀ dm : Finset V5 → ℕ, (∀ S, dm S ≤ 3) →
  (∀ O r, L.at X C p q O r → r ≤ ∑ S ∈ O, dm S) →
  0 ≤ - W.c0 + ∑ T ∈ fan X p q, wtP W X C p q T + ∑ T ∈ fan X q p, wtP W X C q p T + ∑ S ∈ ball X p q, (dm S : ℝ)

/-- **The claim**: `|d| ≤ (1/6 - e/840) V²` for `V ≥ 7`, all edges present, corners and map in general position. -/
def PricedBound (e : ℝ) : Prop := ∀ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4),
  7 ≤ X.card → AllEdges X → General X C z → (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 6 - e / 840) * (X.card : ℝ) ^ 2

/-- **The theorem of P881, section 7.** (`eps ≤ 70` is used for `V = 7` only; the page does not mention it.) -/
def Section7 : Prop := ∀ (W : Wts) (L : PatList), Budget W → W.eps ≤ 70 →
  45 ≤ 595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2 → PPrice L → HFin W L → PricedBound W.eps

/-- the weights of CERT1 (P881, section 8) -/
noncomputable def cert1 : Wts where
  c0 := 888803 / 1000000
  al := 46824679 / 10000000
  be := -10627513 / 2500000
  de := 26507053 / 10000000
  m := 264559 / 500000
  u := 988651 / 1000000
  a1 := 541033 / 400000
  a2 := 17129061 / 10000000
  M := -10729117 / 10000000
  Xb := -22011079 / 10000000
  h := -18114079 / 10000000
  b2 := -3192433 / 10000000
  bs := 1097227 / 500000
  bi := 12479847 / 5000000
  OM := 3618799 / 1250000

end Shapes.P707.Priced
