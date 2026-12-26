# REPORT B244: claim T1-S (one flat set, order n^(3/2))
## Verdict
1. Lemma N and Theorem T1-S: CORRECT as written. No gap, no counterexample.
2. Steps A and 0 to 3 of P721 are enough as they stand (derived again).
3. Corollaries (i), (ii), (iii) CORRECT with small repairs; (iii) has a short proof that does not need Theorem W. (iv) was only a request: a form is proved below.
4. Bent walls: CORRECT WITH REPAIR (wording of hypotheses). The case c1c2 < 0 needs the condition a2 > -s, and is the same theorem after a shear.
5. The constants can be lowered to 2(2Naa')^(1/2) + 15N (own addition, no second reader). Nothing here proves (2C); "only B flat" stays open.

## Table
| claim | verdict | reason |
|---|---|---|
| A, 0, 1, 2 (2a), (2b), 3 | CORRECT | derived again; left out 2N + 4N + 12N + N = 19N |
| Lemma N | CORRECT | below |
| Summation, T1-S | CORRECT | below |
| P and P' exchanged | CORRECT | P721 is symmetric in them |
| (i) k planes | CORRECT | sum of a'_i^(1/2) <= (k a')^(1/2); family splits; k = o(n) gives o(n^2) |
| (ii) sharp in order | CORRECT WITH REPAIR | true for sizes (n,n,n) and (m, m^2, m) or (m^2, m, m); not shown for all sizes. In the source the m^2 points are P; both P and P' are planar there, so the names may be exchanged |
| (iii) window | CORRECT WITH REPAIR | proof by deletion, below |
| (iv) | open request, now PROVED | below |
| bent, c1c2 > 0 | CORRECT WITH REPAIR | say: c1, c2 both positive; faces literal and strict; "0 = first coordinate" after a shear |
| K ratios | CORRECT | split X; 4(2K|X||A||B|)^(1/2) + 19|X| |
| bent, c1c2 < 0 | CORRECT WITH REPAIR | hypothesis a2 > -s for all x must be named (U3 gives it); all b1 = 0, all q in a plane, one a2; the scales s are free |

## Lemma N, points pressed on
- M_j is the same set on every line of the open row, because "full" means: visible right end on EVERY line of the row. So the next hub b' has a right end on the member's own line l. Hubs with non-full pieces play no part.
- Missing cells: change-over points may coincide. If x_m = x_m' (also both at minus infinity), both D-segments would contain it, contrary to disjointness. So on l always x_m < x_m'. A right end of b' has a cell of index > m' on l, so x_m' is not plus infinity. No order of b, b' has to be assumed.
- The segment of b on l is an interval that contains x_m, misses x_m', hence lies left of x_m', and contains x_(c-1): c - 1 < m'. next = a: trivial. m = 0: fine. Ties are removed by the general move in A (first coordinates of P different from each other and from those of B).
- Degenerate segments do not occur at a member's point: it is inside the cell c, where b - K has slope b1 - alpha_c < 0.
## Summation
In a row the intervals (m, next(m)] are disjoint in {1..a}: sum at most a; at most a' rows: aa'. A pair (b, row) has one member. m(b) and the index c are global numbers, the same in all rows and in both charts. The pairs (p, b) differ, so the c differ, so the reaches c - m(b) >= 1 differ: sum k_b(k_b+1)/2 <= aa'. Hub with members on both sides or in both charts: the four counts are made separately, so nothing is counted wrongly. Cauchy-Schwarz: (2Naa')^(1/2) each.
## Steps A, 0-3
A: a hub in the inside of an edge is in no member and is deleted (it would hide the edge after the push); a sum point that is a hub would hide its member, hence the N; other sums on the edge fall below after the push. 3: D_b is convex, so its right side is a graph over the heights; a row without extreme point and without change of hub on bd D_b that holds a member is crossed completely and visibly. The member's own point may be chosen freely on its arc.

## Better constant (own, no second reader)
Use, instead of two charts, the half great circles from -e1 to e1: y = (x1, cos f, sin f), f on a circle. The rows are arcs of f, at most a' in all; the order of the P-cells, m(b), (2a), (2b), Lemma N hold word for word. The f-range of D_b (no pole inside) is one interval with two ends: at most 2 partly covered rows for a hub (2N in place of 2N + 4N). If a pole is inside D_b, D_b has no end on that side. Hub walls: 12N. For one side the c of all members of b differ, over the whole circle. So **at most 2(2Naa')^(1/2) + 15N members.**

## (iii), proof by deletion
U connected and open. Let P'_U be the points whose cells meet U. Two cells that share a wall inside U have p' - q' perpendicular to the wall's great circle. All these circles pass through +-e (parallel lines in a chart: e on the equator), so p' - q' is perpendicular to e. U without the finitely many corners is connected, so all of P'_U is linked by such walls: P'_U lies in ONE plane. Delete all points of P, P', B whose cells do not meet U. Members seen in U stay members. T1-S for the rest gives 4(2N_U a_U a'_U)^(1/2) + 19N_U. U need not be convex.
## (iv)
Members seen in U_1 or ... or U_s, each U_t as in (iii): give each member to one window. At most
 sum_t [4(2N_t a_t a'_t)^(1/2) + 19N_t] <= 4(2 · sum N_t · sum a_t a'_t)^(1/2) + 19 sum N_t.
If P'_t needs k_t planes put k_t a'_t for a'_t and k_t N_t for N_t in the linear term. If each hub meets at most h windows, and sum a_t a'_t <= g aa': 4(2hg N aa')^(1/2) + 19hN. "Max" forms are weaker.

## Bent walls: the theorem I accept
Vectors in R^5 in an open half-space; face = some y vanishes on the triple and is > 0 on all others. A = {(1, a2, p)}, B = {(0, 1, q)} with all q in one plane, X = {(1, t, w)} with one t, and **t > a2 for all a** (a2 of any sign and size). Then edge-disjoint faces {a, b, x} number at most 4(2|X||A||B|)^(1/2) + 18|X| (with the half circles: 2(2|X||A||B|)^(1/2) + 14|X|).
Proof. The map y2 -> y2 + v.eta moves all q by v, so the plane may be {first coordinate 0}. y2 = -H_B, y1 = -min_a(p.eta - a2 H_B), so x gives w.eta >= K := min_a(p.eta + (t - a2)H_B), equality for the face. K is concave since t > a2, so D_x = {K >= w.eta} is convex. In row j, K = min_a (p + (t - a2)q_j).eta: slope p_1 along horizontal lines, in every row, though the cells jump sideways between rows and may be missing. Steps 1, 2, N and the sum use one line at a time: they hold.
Left out: the hub functions w.eta are LINEAR, so hub walls stay straight, are at most 3|X|, and meet the convex D_x border at most twice: 12|X|. Extreme points and outer rows as before: 6|X|. Bent A-walls play no part. Faces are strict, so the N of step A is not needed. The general move changes p, w freely and q inside its plane. QED
- b1 = 0 is used (y2 depends on B alone). B lies in a 3-dim subspace, so this is outside the general-position axiom of P672.
- **c1c2 < 0**: x = (1, -s, u), hubs a = (1, a2, p) with one a2. The shear z2 -> z2 + r z1 turns this into the theorem above with hubs (1, a2 + r), cells (1, r - s). Condition: a2 > -s. The s may all differ. K values of a2: factor K under the root.
- **Where t > a2 is used:** only for convexity of D_x, that is, for the count of left-out pairs; not in Lemma N.
- **Many ratios (own remark, no second reader):** for x = (1, t_x, w) with every t_x > a2 the hub function w.eta - t_x H_B is still linear in a row with slope w_1, D_x is still convex, so the root term needs NO factor K: at most 4(2|X||A||B|)^(1/2) + 6|X| + 2E, E = number of points of the border of the union of the D_x where the visible hub changes. Hub walls now bend, so E can be of order n^2 (P683/P680b quote such an example): this is what remains.

## Computations (exact fractions, own code)
- chk.py: 5,465 random shapes (exact M3, bent, many ratios, t - a2 of any sign), both sides, both charts: 48,972 rows, 22,839 full pieces, 2,294 rows with two or more. No violation of (2b), Lemma N, row sum <= a, total <= aa'. All 27,818 members checked as strict faces in R^5. c = next(m) with next < a occurs in 339 pieces: Lemma N is best possible.
  Limits: few hubs in a row; left-out pairs not counted by computer.
- sharp.py, families checked member by member:
| family | a, a', N | members | members/(Naa')^(1/2) |
|---|---|---|---|
| L46 | 100,100,49 / 256,256,144 / 400,400,256 | 98 / 576 / 1024 | 0.140 / 0.188 / 0.160 (proof: at least 1/4 - o(1)) |
| lens | m^2, m, m; m = 3, 5, 8, 12 | m^2 | 1.000 |
 Against 4·2^(1/2) = 5.66: gap factor 22.6 (L46) and 5.66 (lens); against 2·2^(1/2): 11.3 and 2.83. In both families P and P' are planar.

## Not checked
Theorem W / B242 (not in the folder; not needed). Whether the result is new in print. The best constant. Which windows occur in general M3. The left-out count by computer. The example with quadratic E (only read).
