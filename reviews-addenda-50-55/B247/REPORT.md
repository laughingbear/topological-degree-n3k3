# B247, cold reader: route "unequal ratios, one flat group" (2026-12-25)
Reader: Claude. No human has read this. Own programs, whole numbers only: my.py (faces and changes tested on vectors in R^5), gad.py, cert.py, bad.py, rnd.py.

## Verdicts
**1. Picture: CORRECT.** y = (y1,y2,eta), y1 = -min p.eta, y2 = -min q.eta, x is on it iff (w_x - t_x q_j).eta = min over P and Z(j). "Meets" must mean: relative interior of the normal cone meets the OPEN wedge. Test: 17,728 strict faces in R^5 agree exactly with the lower-hull picture (2,044 random shapes, both inclusions).

**2.**
- S1 CORRECT (needs t_x > 0). S2 CORRECT, "at most one side per row"; if both hubs have the same abscissa the wall is only two half circles.
- S3 CORRECT. In cell a, eliminating eta1 gives L.eta' = kappa*g(eta'), g concave: at most 2 rays (general position). In a row: a plane meets the border of a convex cone in at most 2 rays. Sharp for every tested (a,r), also a != r: (5,9),(9,5),(6,13),(12,7) give 2min(a,r).
- S5 CORRECT WITH REPAIR. "6N-12" is false for N = 2: the gadget has 2 changes in every row. Say N >= 3 (2 for N = 2), or 6N. Nested regions are harmless. The union can cover the whole sphere (then no border, 0 changes); otherwise project from an uncovered point. Simpler proof, no citation, whole sphere: a change in row j is a triangle (a,x,x') of conv(P u Z(j)); it has exactly one hub-hub edge; these edges form a planar simple graph on N points, so at most 3N-6 edges, each in 2 triangles. By the elimination in S3 the pseudo-disc argument also holds inside one P-cell. So all changes together <= 6N*min(a,r).
- S6 CORRECT. Short proof: at one direction of the row the hub-P edges of the lower hull are intervals with disjoint interiors on the abscissa axis. So (2a), (2b) and c <= next(m) are immediate; speeds never enter. In P723 equal speeds are used only for the 12N count (straight hub walls). 4,538 full pieces with free speeds: no violation; c = next(m) < a occurs 610 times (counted per sampled direction).
- Three-layer form CORRECT (scale to y1+y2 = 1; X gets level t/(1+t)).
- S4/S7 CORRECT WITH REPAIR. As written ("the two cases are not linear images") it fails for some unequal speeds, see 5. It holds if the free X lies in no hyperplane that separates A from B.

**3. Gadget CORRECT.** r = 5, 8, 13: 10, 16, 26 changes, 2 per row and 2 per cell; 2r edge-disjoint strict faces. Equal speeds 1,2,3,4,8: 0 changes.
"Equal speeds: at most 2 changes": the REPORT proves it only for P at one abscissa. PROVED in general by one line: the wall is the plane (w_x-w_x').eta = 0, and it meets the border of the convex cone D_x in at most 2 rays.

**4. Table CORRECT, two sentences WRONG.** All 65 family files tested. Pass: 63, among them all files with n = 7, 8, 9. Maxima 24/23, 26/25 (two speeds 26), 29/27 confirmed. All t equal in every equal-speed file.
- WRONG: "0 failures". eq_n4_s106 (member (0,2,0)) and free_n4_s31 (member (3,3,0)) are not faces; the files themselves say exact_ok false. Cause: hub and P-point have the same abscissa. Maxima not touched (13 at n = 4 comes from other files).
- WRONG: "free speeds never beat equal speeds": own table, n = 5: 17 against 16. Files confirmed.

**5. Gap: honest, but the open case is smaller than stated.**
Statement (own, UNREVIEWED). Let t_x = c + l.w_x for all x, with c + l.p > 0 for all p and l.q < 1 for all q (q as (0,q')). Then P723 applies: at most 4(2Naa')^(1/2) + 19N members, although the speeds may all differ.
Proof. h = y2 - c*y1 - l.eta (as a functional on vectors) is 0 on X, -(c+l.p) < 0 on A, 1-l.q > 0 on B. Use h + tau*y1 as second coordinate: a = (1, tau-(c+l.p), p), x = (1,tau,w), b ~ (0,1,q/(1-l.q)), still in one plane. This is P723 with one number tau > a2. QED
So P723 settles "X in one hyperplane separating A from B"; K such hyperplanes: 4(2KNaa')^(1/2) + 19N, o(n^2) for K = o(n). K classes of equal speed are the special case l = 0. The gadget is outside: along the line of its hubs the speed would be about -2 at P.
Test: 878 shapes with such speeds, at most 2 changes per pair and at most 6N-12 in all, against up to 4 per pair in the free runs.
Nothing here gives o(n^2) for free speeds: 6N*min(a,r) is of order n^2.

## Not checked
The search's quality; the runs behind it; the remarks in REPORT sections 5 and 6 (plausible, not tested). Random shapes are small (a, N <= 8, r <= 7).
