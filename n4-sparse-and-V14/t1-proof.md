# Half-space triples at even V: |deg| ≤ 3b − 2 (Proposition T1)

Part of the eighth addendum ([README](README.md)). Found with Claude. Checked in an independent cold review
(`referee/h3-radon/REVIEW.md`, Part T: "CONFIRMED, no gap"); this text applies its corrections. Not peer-reviewed.
Notation and inputs are those of the seventh addendum: [../n4-depth-law/README.md](../n4-depth-law/README.md) (A1, A2,
Lemma W) and [../n4-depth-law/h2-proof.md](../n4-depth-law/h2-proof.md) (pattern lemma = Lemma 2, Theorems 1–5,
Theorem H2, the affine picture = Proposition 3).

**Proposition T1.** Let V be even, C a map on C(V,4), b = ⌊(V−3)/2⌋, and U = {x, y, z} a half-space triple. Then
**|deg C| ≤ 3b − 2.**

The depth law asks for 3b − 3 here. For sparse triples (no two of x, y, z neighbours) Theorem P of the
[README](README.md) gives 3b − 2 more directly and without the half-space; T1 covers every triple. At odd V the depth law
at h = 3 is already known (odd V from even V − 1). Trivially |deg C| ≤ 3b − 1: deg C = w_z(C) + deg C^{(z)}, w_z ≤ b, and
{x, y} is a half-space pair of C^{(z)}, so |deg C^{(z)}| ≤ 2b − 1 by Theorem H2. T1 removes the value 3b − 1.

## 1. The defect table

Assume deg C ≥ 0 (mirror image otherwise) and put d := 3b − deg C. For u ∈ U and R ⊆ U ∖ u let

  **a_u(R) := b − w_u(C^{(U∖u∖R)}) ≥ 0**   (Lemma W).

In the affine picture this is the corner u with the points of R reflected through it; R = U ∖ u gives the map C itself and
R = ∅ the map in which u is the only vector on its side. For every ordering (u₁, u₂, u₃) of U, A1 step by step (and
deg C^{(U)} = 0 by A2, all of C^{(U)} lying in a closed half-space) gives

  **a_{u₁}(∅) + a_{u₂}({u₁}) + a_{u₃}({u₁, u₂}) = d.**

Write f_u := a_u(U ∖ u) and p_u := a_u(∅). Then a_v({u}) = d − p_u − f_w (w the third vertex), and

  w_uv(C) = d − p_w − f_u − f_v,   w_xyz(C) = 2d − Σp − Σf  (:= 0 if {x, y, z} is not a face, i.e. no two adjacent).

Constraints: (i) f_u ≤ d − 1 (Theorem H2 for C^{(u)}, in which U ∖ u is a half-space pair); (ii) p_u ≤ d, and p_u = d
iff S_C({v, w}) = 2b iff the pair {v, w} has (w_v, w_w, w_vw) = (b, b, 0) in C, which needs V even and v, w at even cyclic
distance ≥ 2 (Theorems 1, 2, 5 and Proposition 1 of h2-proof.md); (iii) |w_xyz| ≤ 1 (the link of a triangle is two points).

## 2. d = 1: the table

By (i), f ≡ 0; so a_v({u}) = 1 − p_u with p_u ∈ {0, 1}, w_uv = 1 − p_w, and w_xyz = 2 − Σp.
- **Σp = 0:** w_xyz = 2, impossible by (iii).
- **Σp = 3:** all three pairs are at even distance (ii), so no two vertices are adjacent and w_xyz = 0; but w_xyz = −1.
  Impossible.
- **Σp = 2,** say p_z = 0: all four values a_z(·) vanish, and x, y are at even distance from z. Negating x (or y) changes only
  the slots of z that contain it, and x, y ≠ z ± 1 (even distance), so neither apex nor test vector of the fan of z moves.
  Two extremal patterns of z that differ by negating a vertex at even distance have the same k, and that vertex is the gap
  vertex z + 2 + 2k (section 4 of h2-proof.md). So x and y are both the gap vertex of the same pattern: x = y. Impossible.
- **Σp = 1,** say p_y = 1: x and z are at even distance, w_xyz = 1, so {x, y, z} is a face and y is adjacent to x or to z;
  exchanging the names x, z if necessary, y is adjacent to x. Then
  a_x = (∅: 0, {y}: 0, {z}: 1, all: 0),  a_z = (∅: 0, {x}: 1, {y}: 0, all: 0).
  At x: the maps C^{(z)} and C^{(yz)} differ by negating the neighbour y and both have w_x = b. As in the proof of Theorem 5,
  use the fan of x whose facets avoid y (apex on the other side of x, test direction ∓C_y; it is the standard fan when
  y = x + 1); the two patterns are taken at opposite test directions on the same cones, so they have disjoint supports and
  are the patterns k = 0 and k = b. The maps C and C^{(z)} both have w_x = b and differ in the slots of z, at even
  distance: same k; a vertex lying in two slots forces 1 ≤ k ≤ b − 1, so z lies in one slot only: **z = x ± 2**. Up to
  reversing the cycle two cases remain:
  **Case A:** (x, y, z) = (x, x+1, x+2).  **Case B:** (z, x, y) = (x−2, x, x+1).

## 3. d = 1: the geometry

Affine picture: C_k = (P_k, 1) for k ∉ U and C_k = −(P_k, 1) for k ∈ U (h2-proof.md §5). Modulo C_x the vector ε_k(P_k, 1)
becomes ε_k(P_k − X), so the link of x is the fan of the vectors ±(P_k − X).

**Case A.** A := P_{x+3}, B := P_{x−1}. Slot 1 of x (fan apex B) is (Z, A), the only slot containing z. C and C^{(z)} are
both extremal with the same k, so slot 1 is '·' in both; C^{(yz)} has the complementary pattern, so its slot 1 is '+'. In
C^{(yz)} the lifts of y and z are positive and the test direction is −(Y − X); so −(Y − X) ∈ cone(B − X, Z − X, A − X), i.e.
 **X lies in the open tetrahedron (Y, B, Z, A).**
The mirror argument at z (y is its neighbour too) gives
 **Z lies in the open tetrahedron (Y, A, X, B).**
If X is inside (Y, B, Z, A), the tetrahedron (Y, A, X, B) is contained in it, and Z, a vertex of the larger one, is not an
interior point of the smaller. Contradiction.

**Case B.** M := P_{x−1} (between z and x), R := P_{z−1}. At x (fan apex M, test direction ∓C_y) the last slot (R, Z) is the
only one containing z; as in Case A it is '+' in C^{(yz)}:
 **X lies in the open tetrahedron (Y, M, R, Z).**
At z (standard fan, apex R, test direction −C_M): slot 1 is (X, Y), slot 2 is (Y, P_{y+1}). C and C^{(x)} are extremal and
differ in slot 1 only, so both are the pattern k = 0 and slot 1 is '·'. C^{(x)} and C^{(xy)} are extremal and differ in
slots 1 and 2; the slots ≥ 3 agree with k = 0 and slot 2 cannot stay '+', so C^{(xy)} has the pattern k = 1 and slot 1
is '+'. In C^{(xy)} the lifts of x and y are positive: −(M − Z) ∈ cone(R − Z, X − Z, Y − Z), i.e.
 **Z lies in the open tetrahedron (M, R, X, Y).**
Same contradiction with X ∈ (Y, M, R, Z). ∎

**Reading.** Each of the two tetrahedron conditions says which of two Radon partitions a set of five points has; five
points in general position in R³ have exactly one. Equalities at two corners put each corner inside a tetrahedron
spanned by the other's data, and the two containments exclude each other.

## 4. Checks (referee's, `referee/h3-radon/`)
- The defect identities (six orderings, the formulas for a_v({u}), w_uv, w_xyz, (i)–(iii)): exact check on 576 triples of
  random point sets, V = 7..12, every gap type; no failure (`t_checks.py`).
- The intermediate steps of section 2 on extremal examples found by search and re-verified exactly: same k and gap
  vertex when a vertex at even distance is negated (50 examples at V = 8, 8 at V = 10); patterns k = 0 and k = b when the
  neighbour is negated (7 and 1); in the case Σp = 1 only z = x ± 2 ever occurred (V = 8, 10, 12).
- The four tetrahedron conditions on one-sided examples: corner inside in every example (11, 8, 11, 23 at V = 8; 6 at
  V = 10 for "Case B at z"; none found at V = 10 for the other three) (`t_checks_sec3.py`).
- There is no example of d = 1 to run the whole argument on: by the proposition there is none.
- The bound 3b − 2 is not attained by half-space triples as far as known: (H) at h = 3 (3b − 3) holds with checked proofs at
  V = 12, 14, 16 (README section 4).
