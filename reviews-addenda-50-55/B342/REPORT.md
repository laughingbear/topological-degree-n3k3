# B342, cold reader: PROOFS-helper3.md (cuts by hyperplanes). 2026-12-25

| Statement | Verdict |
|---|---|
| Theorem C (r = 4 and r = 5) | CORRECT (one wording point) |
| Theorem D, Lemma D1, both bounds | CORRECT; the side condition on r = q can be dropped |
| Corollaries of D | (ii), (iii) CORRECT; (i), (iv) CORRECT AFTER REPAIR (planes that share a line) |
| Lemma 0 | CORRECT |
| Sec. 1 (striped sphere), Lemma 2.1 | CORRECT |
| Theorem A (1), (3) | CORRECT |
| Theorem A (2) | CORRECT AFTER REPAIR (three small text slips, none changes the result) |
| "What Theorem A kills" | Too wide as written: GAP for common lines through the inside. m = 2, 3 closed here by exact examples |

I derived every proof step again. Only read, not checked: the statement about the Nevo-Santos-Wilson shapes (sharpness), the ledger references, (LOW*), (3C), (2C).

## Theorem C
- Formula for c: the coefficient of 1_s is 1 - chi(link s) = 1, -1, 1, -1, 1 for dim s = -1, 0, 1, 2, 3. Right.
- **Weak spot, polarity of the open cone: right.** 1_int(Q) = Sum over faces F of (-1)^(r - dim F) 1_F. After D, the value at w is the sum over the faces on which w >= 0. For w in int(-Q*) only F = {0} counts, giving (-1)^r. For all other w the sum is an Euler sum and is 0. Here Q = -P*, so int(-Q*) = int P. Signs: r = 5 gives border of P only; r = 4 gives 2 inside, 1 on the border.
- The two cases are all cases: if w.x >= 0 for all corners, the corners with w.x = 0 are independent, and a small turn of w gives an open half-space.
- Wording: "covered twice" counts relatively open simplices; for tetrahedra read it at points on no triangle.
- Extra: for r = 5 the half-space condition is automatic. Without it c = 1 everywhere, but cones of dimension <= 4 cannot fill R^5. One side of each split is enough (chi of both sides is equal).

## Theorem D
- D1: a' ~ u + xa and b' ~ v + yb are allowed (positive multiples), u not parallel to a makes a, b, c independent, so the common ray is inside abc and inside a'b', and is no corner of abc. Right, also for c = c'.
- **Weak spot, I_c(a): right.** On each side of the line Ru the points of A in order of angle from u have abs I = 0, 1, 2, ..., so at most 2r have abs I < r. If abs I_c(a) >= r, the first r points met when turning from a towards u are all in I_c(a). A later a' in the same run is at most r-1 steps away. This also holds when A surrounds 0 and on a line through infinity.
- **Weak spot, c in V1 or V2: right.** m rays in a plane bound at most m sectors without common inner points; V1 and V2 share only 0, so the sum is <= abs A + abs B + abs C. "Triangle" must mean a, b, c independent (say so).
- Grid step: r + q - 1 diagonals, at most one element on each. Constant 8 sqrt(2) and error O(n): right.
- Improvement: O((abs A abs B abs C)^(1/2) + abs A + abs B + abs C) holds **always**. Let s^2 = 2 abs A abs B / abs C. If s < 1, members <= abs A abs B < abs C / 2. If s > abs A, members <= abs A abs C < 2 abs B; same for B.
- **Repair of (i), (iv):** two 2-planes through the centre can share a line (or be equal); then V1 + V2 is not R^4 and Theorem D does not apply. Either write "two planes that meet only in the centre", or add: both planes then lie in one hyperplane H through the centre. The edges ab lie in the 2-sphere (surface with H) without crossing, so they form a planar graph, and each lies in at most one member: at most 3(abs A + abs B) members. With this, (i) and (iv) hold for any two planes.
- (ii): take A and B of each layer separately (then different points have different rays). (iii): "any two" = each A-plane with each B-plane, all through one point; the Cauchy-Schwarz sum is right.

## Lemma 0
Right. The step "two faces meet in nothing, one corner or one edge, all degrees >= 3, so 3-connected" is the standard argument: a separating pair of corners would lie on two common faces, so it is their common edge, and that separates nothing.

## Theorem A
Sec. 1 (balls, ranges of i, j, k, edge rule, t_k, abs T = m^2 for m even and odd), Lemma 2.1 (all cases), (1), (3), the bending and the count V(V-1): derived again, right. In (3) the acyclic surfaces cannot be closed, so they are discs. The cycle also contains the triangles a c_k o.

Repairs in (2):
1. **Step (a), "If j = 0, then p, q <= 1 and W is empty" is false.** For 3/2 < p+q <= 2 (e.g. p = q = 1) W = {c_0}. Replace by: "W is empty or {c_0}, a point."
2. **Step (e), i <= 2m.** "Take out the b_y with i+y = 4k, y >= 2" must read 2 <= y <= 2m; b_N with i+N = 4k stays and is treated under "y = N inside one stripe". The reason for "no two remaining b's are joined" should be: for 2 <= i <= 2m, b_y b_(y+1) a_i is a triangle iff i+y = 0 mod 4; then y <= 2m and b_y is gone. (The text's "one of i+y, i+y+1" is not enough, since b_N with i+N = 0 mod 4 is still there.)
3. **Step (e), i = N, y = 1** is missing. Order round a_N b_1: a_(2m), c_k, b_2, o with 4k <= 2m+1. c_k is in W since 4k+2 <= 2m+2 <= N+j. With b_2 gone, the edge a_(2m) c_k is left. Fine.

The other named cases (y = 1 with i+1 = 4k; y = N with one or two stripes; i = N with 2 <= y <= N; the new case (d) after each a_i) are right.

**"What Theorem A kills": too wide.** The system of (2) lies in an open half-space (functional (d,0,1), d > 0 small), so the common line *misses the inside* of the shape. Hyperplanes through a line that passes through the inside (rank 3, vectors in no half-space) are not covered by the proof; only the pencil (1) is of the inside kind. Repair: write "one common line that misses the inside". I searched for the other kind: K(2) and K(3) **do** have such systems (whole-number vectors, general position, all V(V-1)+2 = 184 and 344 splits good, one split cuts all m^2 members). They are printed by rL.py and rL3.py. For general m this is open.

## Own programs (whole numbers, written from the text, no author program seen)
- **rA.py**, m = 2, 3, 4, 5 (V = 14, 19, 24, 29): K0(m), K(m) closed with circle and 2-sphere links; rules 1.3; only the triangles t_k lost; T edge-disjoint, m^2 members; all pencil splits good, every C_I; all 182, 342, 552, 812 splits of the bent system good, same for two values of e (m = 2, 3 also by homology mod 2); all 62, 111, 174, 251 sets W(p,q) acyclic in K0 and K, conditions of Lemma 2.1 hold; **steps (a) to (f) run in the author's order, every link and the final cone tested, no failure**; abc cycle one, length 28, 56, 88, 132 as stated.
- **rL.py**: all 182 + 342 cut graphs for m = 2, 3 planar and 3-connected.
- **rD.py**: crossing rule against 4x4 determinants, 125,778 cases (7,754 crossing), no difference. 150 greedy free families (A surrounding 0, two skew lines, c in V1 or V2, structured), all r, q: count of small I, no two comparable elements, r+q-1 (reached) and total bound hold. Limit: with at most 11 points per group the total bound itself is weak, so the test bites on the single steps; few members with u = 0 or v = 0 occurred together.
- **rC.py**: random shapes with 6 to 8 corners. r = 5: good <=> convex in all 695 half-space cases (162 good); 14 systems in no half-space, none good. r = 4: 85 good without half-space, cover number always 1; 480 good in a half-space, always 2 inside and 0 outside.
