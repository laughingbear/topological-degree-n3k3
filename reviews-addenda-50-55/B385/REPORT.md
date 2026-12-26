# COLD READER B385: report on cp-prove/REPORT.md (sections 1 to 3) and cp-break/REPORT2.md (ORDER LEMMA, realised families)

Folder: /home/claude/blitz-D-2026-12-26/readers/B385/. Status words: PROVED (I derived it again), EXACT (my own program, fractions), FLOAT, READ ONLY.
All programs here are mine and were written before I opened any program of the authors. No web search, no other agents.

## Result in short
- Nothing under review is WRONG. All four lemmas, the Remark and the ORDER LEMMA are correct.
- One statement is true but NOT proved by the text: "the honeycomb with A = 2 has real heights for every R" (consequence of Lemma 3). Lemma 3 controls only the X-corner, not the Y- and Z-corners. I give a full proof (Repair 1) and an explicit construction that my program confirms exactly for R = 2, 3, 4, 5, 6, 8, 10 (m up to 42).
- All 13 stored realisations pass my exact check. All 11 float honeycomb files pass in floating point AND exactly after reading the floats as rationals.
- Three small corrections of wording or counts (section "Small corrections").

## Table

| # | claim | verdict | what I did |
|---|---|---|---|
| 1 | Remark: at most k direction changes per corner gives 32·sqrt(3k+1)·m^(3/2) + 2m | CORRECT, constant right | PROVED. Re-derived the corollary with k turns and the whole count (below). |
| 2a | Lemma 1 (hinge) | CORRECT | PROVED; EXACT test: 25477 changes on random data, 360 on the honeycomb data, 0 failures. |
| 2b | Lemma 2 (sign rules, return equation) | CORRECT | PROVED; EXACT test: 54362 + 1194 sign checks, 607 + 37 returns (233 in the special form of the lemma), 0 failures. |
| 2c | Lemma 3 (third corner over a chord; every order occurs) | CORRECT | PROVED; EXACT test 1152 times, 0 failures. |
| 2c' | Consequence: two corners of X exchange the lead as often as wanted | CORRECT | PROVED; EXACT test 192 times. |
| 2c'' | Consequence: "honeycomb with A = 2 has real heights for every R" | CORRECT AFTER REPAIR | The text gives no proof. Repair 1 = full proof. Construction EXACT for R = 2..6, 8, 10. |
| 2d | Lemma 4 (five-corner time rule, 20 types) | CORRECT | PROVED (same route, each step checked); EXACT test: 20000 whole-number pentagons, 0 violations, 10 sign patterns, 20 types. |
| 3 | ORDER LEMMA | CORRECT | PROVED; exact needs stated below; EXACT illustration on 9 stored families, 0 violations. |
| 4 | Stored realisations (13 files) | ALL CONFIRMED | EXACT: convexity, every member a lower face for some theta in (0,1), no two members with two common corners, sizes. Details below. |
| 4' | rule_ordered files: members in the rule's order of time | CONFIRMED for the MEMBERS; the whole walk is NOT carried out | EXACT. See below. |
| 5 | Small honeycombs have real heights, (A,R) = (2,2), (3,2), (2,3), (3,3) | CONFIRMED | FLOAT (tolerance 1e-9, smallest margin 1.8e-4) and EXACT on the rationalised data, all 11 files. |

## Claim 1 (Remark), PROVED
Unique central triangle and "one change moves one corner" hold for every flip sequence (Lemma 1 of (A') and the first lines of its Lemma 2), so they need no monotonicity.
- Each corner has at most k direction changes, so there are at most 3k times at which some corner turns: at most 3k+1 stretches of time in which all three corners are monotone (in any direction).
- Inside one stretch the proof of the corollary works as written (the moments with a in I form one stretch, and so on): at most |I|+|J|+|K|-2 central triangles. All stretches: (3k+1)·(|I|+|J|+|K|-2).
- Count, checked line by line. Members with b-a <= h or c-b <= h: at most 2mh. Class (G,H): at most m/G values of p; q runs through multiples of H among 2G+H-1 numbers; |I| = G, |J| <= min(H,2G), |K| = 2H. If G >= H: (m/G)·(4G/H)·4G = 16mG/H. If G < H (so H >= 2G): (m/G)·3·3.5H = 10.5mH/G. So 16·m·max/min per class without turns, as the prover says. Sum of 2^|u-v| over N values of u and of v is 2^(N+2) - 3N - 4 < 4·2^N < 8m/h.
- With the factor: 2mh + 128(3k+1)m²/h. Take h = 8·sqrt((3k+1)m) rounded up: each term is at most 16·sqrt(3k+1)·m^(3/2), and rounding adds at most 2m. Total 32·sqrt(3k+1)·m^(3/2) + 2m. The constant is right.
- Not checked: Lemma 2 of (A') itself (reviewed earlier, as you said).

## Claim 2, the lemmas (all PROVED again)
Notation as in the text. H_i >= 0 and = 0 on the corners of T(theta) because T is a lower face.

**Lemma 1.** The old and the new affine function are both linear in theta and agree at z_b, z_c for all theta, so their difference is mu(theta)·delta_r with mu linear in theta; mu(theta_r) = 0 because a, a', b, c are coplanar then. After theta_r corner a lies on the old plane and strictly above the new one, and delta_r(z_a) > 0, so kappa_r > 0. Both ways an X-corner can change (flip of ab with a' between a and b; flip of ac with a' beyond a) are covered: in both the four corners a, a', b, c are coplanar at theta_r. CORRECT.

**Lemma 2.** Sign of delta_r(z_v) from the two arcs cut by each hinge:
- X-change, hinge (b,c): all of X on the positive side. Raise.
- Y-change, hinge (a*,c), positive side = arc a*+1..c-1: v > a* raise, v < a* lower.
- Z-change, hinge (a*,b), positive side = arc b+1..m,1..a*-1: v < a* raise, v > a* lower.
This is the lemma (v between a* and Y means v > a*). Return equation: H_v = 0 with slope 0 during a visit; after t_out, H_v(theta) = sum of kappa_r·delta_r(z_v)·(theta - theta_r) over changes in [t_out, theta); it is > 0 between visits and = 0 at t_in. With a* < v throughout, X- and Y-changes carry +, Z-changes carry -, which is the stated equation and the stated inequality. CORRECT.
Supplement (PROVED, EXACT tested, not in the text): the slope of H_v is 0 again after t_in, so also sum of kappa_r·delta_r(z_v) over all changes in [t_out, t_in] (the last one included) = 0. In general (a* may jump over v) the equation holds with signed delta_r; the lemma's form is the case a* < v.
The paragraph "On the honeycomb" (two Z-changes must bring back all corners 2..A): READ ONLY, plausible by the sign rules; not derived in detail.

**Lemma 3.** After subtracting lambda_theta the plane through the lifted i, j, v is tau_v·delta; u is above it iff tau_u > tau_v. A different lambda shifts all tau by the same amount. The tau_v are straight lines in theta, freely choosable; the lowest of a set of lines can run through them in any order (tangents of a concave curve). CORRECT. For X = {1,2}: the triangle on the side (1,2) is (1,2,v); if v is in Y, the group Z lies in the part that contains corner 1 only, so the X-corner is 1; if v is in Z it is 2. CORRECT.
The last half sentence ("and the honeycomb with A = 2 has real heights for every R") does not follow: see Repair 1.

**Lemma 4.** F is a positive multiple of O(jkl)·x_i - O(ikl)·x_j + O(ijl)·x_k - O(ijk)·x_l (O = orientation determinant); diagonal ik is present iff F(h) < 0; so the change is at -F(s)/F(d), from ik to jl iff F(d) > 0. Heights of 5 corners modulo affine functions: a plane; L_i is spanned by the image of the unit vector e_i. +e_i gives the subdivision with diagonal (i-1,i+1) and a flat quadrilateral: the wall between the triangulations "both diagonals from i-1" and "both diagonals from i+1". -e_i gives "both diagonals from i", whose cone has the walls r_(i-1), r_(i+1). So around the circle: r_1, -r_2, r_3, -r_4, r_5, -r_1, r_2, -r_3, r_4, -r_5; the lines are in the order 1,2,3,4,5. A straight line not through 0 meets lines through 0 in angular order. 5 lines cut the plane of d into 10 sectors (10 sign patterns); for each, the path passes 0 on one of two sides: 20 types, no more. CORRECT. (Reading: all five times real, F_i(d) not 0.)

## Repair 1 (full): the honeycomb walk with A = 2 exists with real heights for every R
What is missing in the text: Lemma 3 fixes when the X-corner is 1 or 2, but the walk also prescribes b and c at every step.
Walk for A = 2: the pair (b,c) runs through a staircase e_0 = (B,1), (B-1,1), (B-1,2), (B-2,2), e_4 = (B-2,3), (B-2,4), (B-3,4), (B-3,5), e_8 = (B-4,5), ... (b never rises, c never falls), and the X-corner changes exactly while (b,c) = e_0, e_4, e_8, ...

Step 1 (view from corner 1; exact). Put z_1 = (0,0), z_2 = (eps,0), all other corners z_w = y_w·(xi_w, 1) with y_w > 0 (xi falls along Y_1..Y_B, Z_1..Z_C). Heights h_1 = 0, h_2 = eps·g(theta), g linear. Put eta_w = h_w/y_w and Q_w(theta) = (xi_w, eta_w(theta)). A plane through the lifted corner 1 is alpha·x + beta·y; corner w is above it iff eta_w > alpha·xi_w + beta; corner 2 is above it iff alpha < g. Hence: (1,b,c) is a lower face at time theta iff Q_b Q_c is an edge of the lower hull of the plane points Q_w(theta), w in Y and Z, and its slope alpha is < g(theta).
Step 2 (view from corner 2; limit). The plane through the lifted 2, b, c tends to the plane through the lifted 1, b, c as eps -> 0, and corner 1 is above it iff its slope alpha_eps > g. So: if Q_b Q_c is a strict lower-hull edge at time theta with slope > g(theta), then (2,b,c) is a lower face at time theta for all small eps > 0 (finitely many strict inequalities).
Step 3 (hull edges of points on a line with moving heights = triangles of a plane triangulation). Write eta_w = sigma_w + theta·rho_w and u = -xi. Q_b Q_c is a strict lower-hull edge at time theta with u-slope alpha iff the point set q_w = (u_w, rho_w) with heights sigma_w has a supporting affine function with gradient (alpha, -theta) that touches exactly q_b, q_c.
Step 4 (choice). Put the q_w in convex position on a concave arc, Y on the rising part, Z on the falling part (rho = -u², u < 0 for Y, u > 0 for Z). The staircase is a triangulation of this convex polygon. For a triangulation of a convex polygon the bends kappa_e > 0 at its diagonals can be prescribed freely: sigma = sum over diagonals of kappa_e·(positive part of the distance below the line of e). The gradients of supporting functions run along a path with one straight piece per staircase edge e_j, of length kappa_j, and d(alpha)/d(theta) on that piece = slope of e_j; theta rises along the staircase from e_0 downward.
Step 5 (the X-corner). Take g constant. By step 1 and 2 the X-corner is 1 where alpha_u > -g and 2 where alpha_u < -g. Choose the rho-values so that the slopes of e_0, e_4, e_8, ... alternate in sign: with y_j = rho(Y_(B-2j)), x_j = rho(Z_(1+2j)): y_0 > x_0 > x_1 > y_1 > y_2 > x_2 > x_3 > y_3 > ... (both sequences fall, as they must). Choose kappa tiny on the other edges and long on e_4, e_8, ..., so that alpha_u crosses the level -g on e_0, e_4, e_8, ... and nowhere else. Then every triangle of the walk is a lower face at a time of its own, in the walk's order. ∎
Check (EXACT, a2_construct.py): this construction with eps = 1/10, rational data, R = 2, 3, 4, 5, 6, 8, 10 (m = 10 to 42): polygon strictly convex, the exact sweep of central triangles begins with the whole honeycomb walk (7, 13, 17, 23, 27, 37, 47 triangles), then 2 further triangles. Second, independent evidence (a2_lp.py, linear program, then EXACT on the rationalised output): R = 4, 5, 6 found at the first start.
Remark: only b and c monotone plus one group of two corners is used; this is why A = 2 is easy and says nothing about A >= 3.

## Claim 3 (ORDER LEMMA), PROVED
Derivation: (i) T is a lower face at th1: its affine function L is <= the height at every corner. (ii) o lies in the closed triangle T', so o = sum of lambda_i·z_i over the corners of T' with lambda_i >= 0, sum 1. Then the value of T' at o = sum lambda_i·h_i >= sum lambda_i·L(z_i) = L(o) = value of T at o. With heights s + th1·d and linear interpolation this is S_T(o) + th1·D_T(o) <= S_T'(o) + th1·D_T'(o). Same at th2 with the roles exchanged. Adding: (th2 - th1)·(D_T(o) - D_T'(o)) >= 0.
What the quoted sentence needs, exactly: only its second half, and only this much: (a) "T is a lower face" in the weak sense (its plane is below or at every lifted corner); (b) o in the closed triangle T' (non-negative weights). NOT needed: that the lower faces form a triangulation, that the function is the largest convex one, convex position of the corners, strictness, 0 < theta < 1, or that T' is a lower face at th1.
Strict form: if o is inside both, T is not T', and T is a strict lower face at th1, then D_T(o) > D_T'(o).
The three-member product condition (S_2 - S_1)(D_1 - D_3) < (S_3 - S_1)(D_1 - D_2): PROVED (line 2 must lie below the crossing point of lines 1 and 3; D_1 > D_3).
EXACT illustration (order_check.py, common region by exact clipping): rule_real_4_3 (78 pairs), rule_real_3_3 and rule_ordered_3_3 (45 pairs each), r2_m15..r2_m20 (135, 107, 127, 120, 140, 151 overlapping pairs): life intervals always disjoint, earlier member strictly higher in d, both inequalities of the lemma hold, 0 violations.

## Claim 4 (stored realisations), EXACT (check4.py, whole numbers and fractions only)
For every file: all entries whole numbers; every triple i<j<k of z has positive orientation (strictly convex, counterclockwise, stored order); every family triangle has a non-empty open interval of theta inside (0,1) on which every other corner is strictly above its plane; no two family triangles share two corners (polygon sides included, since I compare corner sets).

| file | m | family | all checks |
|---|---|---|---|
| rule_real_2_2 | 10 | 4 | pass; family = the rule's members |
| rule_real_3_2 | 12 | 6 | pass; same |
| rule_real_3_3 | 16 | 10 | pass; same |
| rule_real_4_3 | 18 | 13 | pass; same; time order of members = the order printed in REPORT2 |
| rule_ordered_2_2 | 10 | 4 | pass; members in the rule's order |
| rule_ordered_3_2 | 12 | 6 | pass; members in the rule's order |
| rule_ordered_3_3 | 16 | 10 | pass; members in the rule's order |
| r2_m15 .. r2_m20 | 15..20 | 22, 22, 24, 24, 28, 29 | pass; sizes as in the table of REPORT2 |

Honeycomb order (rule_ordered files). I rebuilt the walk from the text of cp-break/REPORT.md (my walk has 7, 11, 13, 19, 25 triangles for (2,2), (3,2), (2,3), (3,3), (4,3); member counts A·R + ceil(R/2) - 1; it agrees with the times stored in the float files of claim 5). Verified EXACT: the members X_a Y_b Z_c with a+b+c = sigma have pairwise disjoint life intervals in (0,1) whose order is the order in which the walk visits them, row by row. NOT true, and not claimed by REPORT2: the steps between members. Exact sweep of all central triangles in (0,1):
- rule_ordered_3_3: 20 triangles; 18 of the 19 walk triangles in order; (2,6,3) is replaced by (1,5,3); one extra (1,8,3) at the start.
- rule_ordered_3_2: 12 triangles; walk triangles (3,3,3) and (2,4,3) do not occur; (2,3,2), (1,3,3), (1,6,3) occur instead.
- rule_ordered_2_2: 8 triangles; (2,5,1), (2,4,2), (2,3,3) do not occur.
So "ordered" means the members only. In the rule_real files the members are not in the rule's order (except 2_2), as REPORT2 says.
Side result (EXACT): in all seven rule files (cut between the groups X, Y, Z) the life intervals of the central triangles tile (0,1) without gap or overlap (unique central triangle).

## Claim 5 (float honeycombs), FLOAT and EXACT (check5.py, check5b.py)
Format: ang (angles on the unit circle, increasing), s, d, th (one time per listed triangle, increasing, from -1 to 1; heights s + th·d). Corners 0..A-1 = X, then Y, then Z.
- FLOAT, tolerance 1e-9: at its listed time every listed triangle has all other corners above its plane; smallest normalised height over all 11 files 1.8e-4 (honeylp_3_3_walk_2), largest 2.7e-2.
- EXACT: I read every float (cos, sin of the angles, s, d, th) as the rational number it is. The rational polygon is strictly convex; every listed triangle is a strict lower face at its listed time; the listed sequence is an in-order subsequence of the exact sweep. This holds for ALL files: 2_2 walk_1 (7), 2_3 walk_1..3 (13), 3_2 walk_1..3 (11), 3_3 walk_1..2 (19), 3_3 members_1..2 (10).
- For (2,2), (2,3), (3,2) the exact sweep over ALL real theta is exactly the honeycomb walk (7, 13, 11 triangles): confirmed for walk_1 of each.
- For (3,3) the sweep over all real theta has 22 triangles = 19 + 3. Only ONE of the three lies between walk steps (walk_1: (3,3,1) between (3,7,1) and (3,6,1); walk_2: (1,6,2) between (1,6,3) and (1,6,4)); the other two lie before the first or after the last listed time.
Note: the times run over [-1, 1], not (0,1); a change of the time scale repairs this and changes nothing.

## Small corrections
1. cp-prove REPORT, Result and Lemma 3: "A = 2 works for EVERY R by a formula (Lemma 3)". No formula or proof is in REPORT.md or NOTES.md. True; proof in Repair 1.
2. cp-prove REPORT, Result: "for (3,3) the real sweep shows 3 further central triangles in between". Exact: 3 further over all real theta, 1 of them in between.
3. cp-break REPORT2: "at least 75 of the 78 pairs of members overlap". Exact: all 78. Reason (PROVED): two different central triangles of one cut always overlap in area, since otherwise both would lie in one triangulation. So the members of the rule are always linearly ordered in time. The authors' test point search misses 3 pairs (seen when I read lemma_check.py afterwards).

## Tests in numbers (my programs, all exact unless marked)
- test_lemmas.py: Lemma 4: 20000 pentagons. Lemma 3: 1152 + 192. Lemma 1/2: random whole-number polygons m = 9, 12, 12, 14, 16 with cuts (3,6), (4,8), (2,7), (5,9), (3,11): 25477 changes (kappa > 0, continuity, slope jump = kappa·delta at every corner), 54362 sign checks, 607 returns (217 in the lemma's special form), positivity between visits, slope equation: 0 failures.
- test_honey.py: the same on the 9 walk files of claim 5, with X, then Y, then Z as the first group: 360 changes, 1194 sign checks, 37 returns: 0 failures.

## Not checked
- Lemma 1 and Lemma 2 of THEOREM (A') (earlier review); "about m/8 turns" only by a count of rows.
- cp-prove section 2, the paragraph "On the honeycomb", in detail; all of section 3's search numbers (24/400, 3/1200, 0/300, 5/400), apex.py (10 turns), walk2.py (25 triangles); sections 4 and 5 (TWO-ROW STATEMENT).
- REPORT2: search times and "not found" results (m = 18 ordered, m = 22); that the r2 families are largest for their Occ ("OPT", occ_size); files r2_m6..r2_m14; "no point common to all members"; the stacking candidate; the log-log fits.
- Repair 1 is written here in full but has had no second reader. Its facts "every triangulation of a convex polygon is regular, with free bends" and the limit step are standard and I derived them, and the construction is confirmed exactly up to R = 10 only.
- Authors' programs read only after mine and only these: lemma_check.py, five.py, honey.py, exact.py (first 60 lines). honey.py gives the same walk as mine.

## Files
geom.py (tools, honeycomb walk), check4.py, check5.py, check5b.py, test_lemmas.py, test_honey.py, order_check.py, a2_construct.py, a2_lp.py; outputs *.out; a2_R4.json, a2_R5.json, a2_R6.json (float data from a2_lp.py).
