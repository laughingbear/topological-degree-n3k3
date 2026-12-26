# REPORT B245 on T1-S
## Verdict
1. Lemma N and Theorem T1-S: CORRECT. I found no catch.
2. Reason it works: the next hub b' is full in the row, so it has a right end at the height of ANY member of b in that row. (2a), (2b) alone compare hubs at one height only.
3. Corollaries (i), (iii) correct; (ii) correct with a limit; (iv) is not a statement yet, stated and proved below.
4. Bent walls correct; the c1c2 < 0 case must say s + a2 >= 0 for all x (automatic in U3).
5. It says nothing on B flat, on (2C), or on c* = 1/8.
## Table
| claim | verdict | reason |
|---|---|---|
| Lemma N | CORRECT | derived again. Missing cells: if the two change-over points m, m' coincide or both lie at minus infinity, the segments of the two hubs meet, which contradicts disjointness. So point m' lies strictly right of v, hence c - 1 < m' |
| row sum <= a, total <= aa' | CORRECT | one member per hub and row, one hub per m; differences of M_j telescope |
| sum k_b^2 <= 2aa' | CORRECT | members of b have different p, m(b) is the same in all rows, so reaches are different numbers >= 1 |
| 4(2Naa')^(1/2) + 19N | CORRECT | 18N (step 3) + N (step A) are pair counts for both charts and sides together |
| (i) k planes | CORRECT | Cauchy-Schwarz over the parts; translate each plane to first coordinate 0 |
| (ii) sharp | CORRECT, limit to add | order reached at a = a' = N (grid) and at sizes m, m^2, m (lens). In both families BOTH P and P' are planar, so either can be the flat set; CLAIM's |P| = m, |P'| = m^2 is P680b with names exchanged. In the lens family the trivial bound (small set)(hubs) = m^2 is reached too. No sharpness claim for other sizes |
| (iii) window | CORRECT | Theorem W is not in my folder; own proof below |
| (iv) | GAP (no statement) | statement below |
| bent walls, c1c2 > 0, K ratios | CORRECT | own derivation below |
| c1c2 < 0 | CORRECT WITH REPAIR | hidden condition s + a2 >= 0, and the bound is 4(2|A||X||B|)^(1/2) + 19|A| (hubs are A) |
## Repairs and proofs in full
**Window.** Delete all points of P, P', B whose cells miss U. For y in U the values h_P, h_P', h_B do not change, so members seen in U stay members. U minus finitely many corners is connected, so any two remaining P'-cells are joined by a chain across walls that meet U. If these walls lie on great circles through one point e, all differences along the chain are perpendicular to e, so the remaining P' lies in one plane. Apply T1-S.
**(iv).** If every member is seen in at least one U_t, each U_t as in (iii), a family has at most 4*sqrt(2)*sum_t (N_t a_t a'_t)^(1/2) + 19 sum_t N_t <= 4*sqrt(2)*(sum_t N_t * sum_t a_t a'_t)^(1/2) + 19 sum_t N_t. Proof: assign each member to one window, use (iii), Cauchy-Schwarz. N_t may count only hubs with an assigned member.
**Bent, c1c2 > 0.** y2 = -H_B, y1 = -min_a(p_a.eta - a2 H_B), x = (1, t, w): the hub function is min_a(p_a.eta + (t - a2)H_B) - w.eta, concave because t >= a2. So the faces are the edges [p_a + (t - a2)q_b, w_x] of one ordinary polytope, conv of all these sum points and all w_x. In row j the slopes along horizontal lines are the first coordinates of p_a, in every row. Two hub functions differ by a linear function (same t), so hub walls are straight and the 18N count and step A stay true.
**c1c2 < 0.** y1 = -min_x(u_x.eta + s_x H_B); the hub function is min_x(u_x.eta + (s_x + a2)H_B) - p_a.eta. Concave if s_x + a2 >= 0; U3 gives abs(a2) <= eps*min s. Equal a2 makes hub walls straight. The scales s are free. With K values of a2: 4(2K|A||X||B|)^(1/2) + 19|A|.
**Better constant (own, no second reader).** A bounded row lies in one chart only, so the rows of the two charts add up to at most a', and the main term drops to 4(Naa')^(1/2).
## Computed (ex.py, t1.py, t2.py; own, exact fractions)
All edges tested as real edges, 0 false. "row" = largest sum of reaches in a row / a (must be <= 1); "chart" = largest sum for one chart and side / aa' (<= 1). Family = greedy, a lower bound for the largest.
| shape | a, a', N | family | bound | row | chart |
|---|---|---|---|---|---|
| grid + hubs | 36,36,9 / 64,64,25 / 100,100,49 | 55 / 183 / 407 | 782 / 2285 / 4891 | .33/.39/.40 | .13/.20/.23 |
| grid, overlapping discs | 64,64,49 | 279 | 3465 | .50 | .16 |
| lens, small set flat, m = 4,6,8 | m^2,m,m | 16/36/59 | 167/318/514 | .50/.67/.63 | .25/.42/.41 |
| lens, m^2 set flat | m,m^2,m | 16/35/60 | same | .50/.67/.63 | .13/.21/.20 |
| P' flat, P on a sphere, full or skew paraboloid (9 shapes) | up to 36,30,25 | up to 79 | up to 1405 | <= .69 | <= .26 |
| bent walls (15 shapes; 2 or many values of a2, or of s over 6 orders of magnitude) | 24,18,16 | up to 49 | 774 | <= .63 | <= .19 |
Lemma N (all cells on every full piece, not only one family): 0 violations. Members on non-full pieces: at most 0.42 of the 18N allowed pairs. Bent shapes: every edge also tested as a face {a, b, x} in R^5, for both sign cases: 0 wrong.
Control, P' NOT flat (a = 20, two P'-directions, exact): 19 hubs with right ends in one P'-cell, sum of reaches 164 > 20, 9 repeated values of m. This is one line; the picture does not depend on the height.
These sizes are far below the bound: they test the steps, not the size of the result.
## Not checked
P721's 18N count is only followed, not re-derived in every degenerate case; Theorem W's own text and P682b (Example S) not in folder; outer rows were cut at height 10^6, so edges very near the equator may be missing from the counts; grid with n >= 144 not run; no literature search.
