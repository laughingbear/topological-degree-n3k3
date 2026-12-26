# B386 cold review of step5/cp-prove/REPORT2.md (the two-row rule)

Reader B386. I read CP-STATEMENT.md (Form 2) and REPORT2.md, wrote and ran my own program
(`check_b386.py`, exact fractions, logs `run1.log`, `run2.log` in this folder) BEFORE opening any program
of the author. Afterwards I read line 37 of REPORT.md (the TWO-ROW STATEMENT) and the first 30 lines of
the author's `tworow_check.py`, only to compare conventions. No web search, no other agents.
The program ran in the cloud workspace (not on the linked computer), because all files are there.

Status words: PROVED = I derived it; EXACT = my own program, fractions; READ ONLY = not checked.

## Table

| # | claim | verdict | what I did |
|---|---|---|---|
| 1a | corners of the rule are in convex position in the cyclic order X_1..X_A, Y_1..Y_(A+3), Z_1, Z_2, Z_3 | EXACT for A = 1, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 48, 64; PROVED for all A (section P0) | for every side (i, i+1) of the stated order, every other corner strictly on the same side. Orientation is clockwise. |
| 1b | (X_a, Y_(A+4-a), Z_1) lower face at theta = -12 q^a, a = 1..A; (X_A, Y_3, Z_2) at 8 q^A; (X_a, Y_(A+2-a), Z_3) at q^a, a = A-1..1 | EXACT for the same 13 values of A; PROVED for all A (sections P1 to P4) | plane through the three lifted corners, every other corner strictly ABOVE it ("lower" = Form 2: affine function smaller than the height elsewhere). No discrepancy with the text in index ranges, order or side. |
| 1c | the 2A triangles pairwise share at most one corner; times strictly increasing | EXACT for the same A; PROVED for all A (P5) | all pairs compared |
| 1d | does it matter that theta runs over negative and positive values | NO. PROVED and EXACT (A = 2, 3, 4, 8, 16) | put s' = s - d, t' = s + d, theta' = (theta + 1)/2. Then (1 - theta')s' + theta' t' = s + theta d, and all 2A times lie in (-3/16, 1/64), so theta' lies in (0, 1). The configuration is a configuration of Form 2 as written. |
| 2 | "for all A" | In the TEXT: no proof (the text says so itself: "GUESS", "not written"). My repair below is a complete proof: **PROVED FOR ALL A** (A >= 1), by me, not yet read by anyone else. It uses 6 quartic polynomials, 48 exact evaluations and 12 tail certificates, all run exactly. | sections P0 to P5 |
| 2' | the windows of section 2: (-15, -7.96875), (0.27636, 1.87900), (1.879, 17.69) | EXACT in the line picture: (-15, -255/32), (23205/83968, 21165/11264), (21165/11264, 23205/1312) | all line points at index distance up to 8 on both sides. These are statements about the line picture, not about the true polygon; my proof does not use them. |
| 3 | "a corner x_k is a corner of the lower hull of points on a line with heights moving at constant speed during ONE time interval" | PROVED (true; the set of times is an open interval, possibly empty or unbounded). Random exact test: 0 violations in 300 cases. | section S |
| 3' | "rows 1 and 3 use it up, a third row is impossible while the Z act as one far corner" | Conclusion PROVED only in the line picture and only for a >= 2; the reason given ("use it up") is not a reason and is repaired in section S. For the true polygon it implies nothing by itself. | section S |
| 4 | BOTTOM-TURN STATEMENT | Decidable after three small fixes (what "order of time" means, strictness, extra corners). Clean restatement in section B. Index ranges and counts are right. "Rows 2 and 3 of the honeycomb with R = 3" is READ ONLY. | section B |
| - | consequence: the TWO-ROW STATEMENT of report 1 (REPORT.md line 37) is false | PROVED for every A >= 1 (same proof); its pattern is word for word the pattern of the rule | compared the two texts |

Discrepancies with the text: none that changes a result. Three remarks.
1. Y_1 and Y_2 (j = A + 3, A + 2) are in no member. Deleting corners keeps lower faces, so the 2A members live on 2A + 4 corners. The count "2A + 6" is right for the rule as written.
2. The cyclic order as listed is clockwise (X and Y on the top arc from left to right, then Z_1 right, Z_2 bottom, Z_3 left).
3. For A = 1 and A = 2 the far corner Z_1 is further right than Y_1 (q^A/100 > 2·16^-(A+3)). Harmless, convexity holds.
One control of the author I could not reproduce as a full failure: with all three far corners at height 0 (my reading of "far corners with flat heights"), 11 of 12 members are still lower faces at A = 6; one fails, so the configuration as a whole fails, as the text says.

## Repair for claim 2: proof for every A >= 1

Notation. q = 1/64, e = q^A/100, L = 1000·64^A. Arc points are (x, -x²/1000) with x = -16^-a (X_a) and x = 2·16^-j (the Y with number j = A + 4 - b; j = 1..A+3). Height at time theta: H = 256^-a + theta·4^-a on X_a and 256^-j - theta·4^-j on Y_j. Far corners: Z_1 = (e, -L) height theta; Z_2 = (0, -L-1) height 0; Z_3 = (-e, -L) height 32 q^A - theta.

**P0. Convex position and order.** Z_2 is the only lowest corner. For Z_1 take f = (2/e)x - y: f(Z_1) = L + 2, f(Z_2) = L + 1, f(Z_3) = L - 2, and on the arc f <= (2/e)/8 + 1 = 25·64^A + 1 < L + 2. Mirror image for Z_3. Each arc point: its tangent to the parabola has every other arc point strictly below and the Z far below. So all corners are corners of the hull. Leftmost is X_1, rightmost is Y_(A+3) (x = 1/8); the upper chain is the arc in order of x, the lower chain is Z_3, Z_2, Z_1. Clockwise this is exactly the stated order.

**P1. An exact identity.** Fix a member (i, j, Z_p), i = X_a, j a Y, time theta. Let l(x) be the line through (x_i, H_i), (x_j, H_j) and y_ij(x) the chord of the parabola through i and j. The plane through the three lifted corners is h(x, y) = l(x) + beta·(y - y_ij(x)), beta = g(Z_p)/D(Z_p), where g(Z) = H_Z - l(x_Z) and D(Z) = y_Z - y_ij(x_Z). On the arc y_k - y_ij(x_k) = -(x_k - x_i)(x_k - x_j)/1000, hence
- arc corner k:  H_k - h = [H_k - l(x_k)] + beta·(x_k - x_i)(x_k - x_j)/1000;
- far corner Z_r:  H - h = g(Z_r) - beta·D(Z_r) = g(Z_r) - g(Z_p)·D(Z_r)/D(Z_p).
(EXACT test of both formulas against the true margins: A = 2, 3, 5, 8, 16, all members, all corners.)
Bounds. In every member -e and e lie between x_i and x_j (x_j >= 2·16^-(A+1) > e), so |y_ij| < 1 there and D(Z) <= -(L - 1) < 0 for all three Z. Also |H_Z| < 1 and |l(x_Z)| <= max(|H_i|, |H_j|) < 1. So |beta| < 2/(L - 1) < 1. (Measured: |beta| <= 4.3e-8 at A = 2, smaller for larger A.)

**P2. Arc corners, in the scale of the member.** Put x = 16^-a·xi, H = 256^-a·eta, theta = 64^-a·tau. A left corner X_a' has, with c = a' - a and w = 4^-c: xi = -w², eta = w^4 + tau·w. A right corner Y_j has, with c = j - a and w = 4^-c: xi = 2w², eta = w^4 - tau·w. The member is (left c = 0, right c = delta) with (delta, tau) = (0, -12) for row 1, (1, 8) for the turn, (2, 1) for row 3; it does not depend on a or A. With sigma the slope of the scaled line and kappa = -(scaled line at 0):

| member | sigma | kappa |
|---|---|---|
| row 1 | 8 | 3 |
| turn | -2815/288 | 223/288 |
| row 3 | -135167/66048 | 3071/66048 |

Scaled line margins: m_L(w) = w^4 + sigma·w² + tau·w + kappa (left), m_R(w) = w^4 - 2·sigma·w² - tau·w + kappa (right). Scaled products: P_L(w) = (w² - 1)(w² + xi_j), P_R(w) = (2w² + 1)(2w² - xi_j), xi_j = 2·16^-delta. By P1 the true margin of an arc corner is 256^-a·[m(w) + (beta/1000)·P(w)]. So it is enough to show

(*)  m(w) - (1/1000)·|P(w)| > 0 for w = 4^-c, for EVERY integer c except the member's own corner (c = 0 left, c = delta right).

Certificate for (*), all exact, for each of the 6 pairs (member, side): (i) direct evaluation for -4 <= c <= 4; (ii) for w >= 256: P >= 0 and all coefficients of (m - P/1000)(256 + t) in t are >= 0 with positive constant term; (iii) for 0 < w <= 1/256: P <= 0 and all coefficients of u^4·(m + P/1000)(1/u) at u = 256 + t are >= 0 with positive constant term. All 6 pass. (Smallest ratio m/|P| over the finite range: 0.0515, against the needed 0.001 and the actual |beta|/1000 < 4e-8, proved, and < 1e-10 measured for A >= 2.) Since the real corners have c in a finite range of integers, every arc corner other than i, j is strictly above the plane. This is where self-similarity enters, and it is exact: the scaled inequalities are the same for every a and A.

**P3. Far corners, rows 1 and 3.** Unscaled, l(0) = -kappa·256^-a and l(±e) = l(0) ± sigma·16^-a·e.
Row 1 (theta = -12·64^-a): g(Z_1) = -12·64^-a + 3·256^-a - 8·16^-a·e < 0; g(Z_2) = 3·256^-a > 0; g(Z_3) = 32 q^A + 12·64^-a + 3·256^-a + 8·16^-a·e > 0.
Row 3 (theta = 64^-a, a <= A - 1): 32 q^A - q^a <= -q^a/2, so g(Z_3) <= -64^-a/2 + kappa·256^-a < 0 (kappa < 1/2, sigma < 0); g(Z_2) = kappa·256^-a > 0; g(Z_1) = 64^-a + kappa·256^-a + |sigma|·16^-a·e > 0.
In both cases g(Z_p) < 0 < g(Z_r) and D(Z_r)/D(Z_p) > 0, so by P1 the margin g(Z_r) - g(Z_p)·D(Z_r)/D(Z_p) is positive.

**P4. Far corners, the turn** (a = A, theta = 8 q^A, p = 2). g(Z_2) = kappa·256^-A > 0. g(Z_1) - g(Z_2) = 8 q^A + |sigma|·16^-A·e > 0. g(Z_3) - g(Z_2) = 24·64^-A - |sigma|·16^-A·64^-A/100 > 0 (|sigma| < 10). And 0 < D(Z_r)/D(Z_2) < 1 for r = 1, 3, because |D(Z_2)| - |D(Z_r)| = 1 ± (x_i + x_j)·e/1000 > 0. Hence g(Z_r) >= g(Z_2) > g(Z_2)·D(Z_r)/D(Z_2).

**P5. Times and pairs.** -12 q^a rises with a and is negative; 0 < 8 q^A < q^(A-1) < ... < q. Inside a row the X are distinct and the Y are distinct, so two members share only the Z. Row 1 against row 3: same X needs a = a', same Y needs a = a' + 2. The turn shares X_A with one member of row 1 (and no Y, j = A + 1 is not used there) and Y_3 with one member of row 3 (and no X).

Together: for every A >= 1 the rule gives a convex polygon with 2A + 6 corners on which the 2A triangles are lower faces at the stated, strictly increasing times, no two with two common corners. With 1d this is a configuration of CP, Form 2. Verdict on claim 2: **PROVED FOR ALL A** (repair; one author, me; wants a second reader). What a second reader should recheck: the identity P1, the three (sigma, kappa), and the 6 certificates of P2.

## Section S: the stacking sentence (claim 3)

**Statement.** Points x_1 < ... < x_n on a line, heights h_k(theta) = s_k + theta·d_k. The set of theta at which point k is a (strict) corner of the lower hull is an open interval (possibly empty, a half-line or the whole line).
**Proof.** k is NOT a strict corner iff some chord lies on or below it: there are i < k < j with f_ij(theta) = h_k - (1 - lambda)h_i - lambda·h_j >= 0, lambda = (x_k - x_i)/(x_j - x_i). (The lower hull at x_k is the minimum of h_k and of all such chords.) Each f_ij is affine in theta, so each set {f_ij >= 0} is empty, everything, or a closed half-line. A finite union of closed half-lines is (-inf, b] together with [a, +inf) (either may be missing), or everything. The complement is one open interval. End. (The same proof gives it for edges, and in any dimension.) PROVED; random exact test with 7 points, 300 cases, all critical times and midpoints: 0 violations.

**What it implies.**
1. Exactly this: if the corners of X and Y lie on ONE STRAIGHT LINE (degenerate polygon), then for ANY far corners, any number of them and any heights s + theta·d, a lower face (X_a, Y_b, Z) forces (X_a, Y_b) to be an edge of the line hull (the supporting plane is affine on the line). Then X_a is in such a face only during one interval, and is in none while a bridge (X_a', Y_b') with X_a strictly inside is a face.
2. For the two-row pattern (line picture): for a >= 2 the bridge of row 1 at time -12 q^(a-1) and the bridge of row 3 at time q^(a-1) both cover X_a strictly. So the interval of X_a lies inside (-12 q^(a-1), q^(a-1)), and after q^(a-1) X_a is never a hull corner again. This, not "rows 1 and 3 use it up", is the reason: one interval may hold any number of faces; what kills the third row is that the growing row 3 has already covered X_a. X_1 is the end point and is not restricted.
3. The same argument shows: with X and Y on a straight line the BOTTOM-TURN pattern is impossible for A >= 3 (X_a with 2 <= a <= A-1 is a hull corner at its first time, strictly under the bridge (X_1, Y_(A+1)) at the turn, and a corner again later). PROVED.
**What it does not imply.** Nothing for a strictly convex polygon. By P1 the true condition is the line condition for the heights H_k + beta·x_k²/1000, where beta is the slope of the supporting plane towards the far corner; beta depends on the member and on time, and not affinely once several far corners take turns. The sentence only says: a third row needs beta·(bend of the arc) to be as large as the line margins, at least for some corners. In the rule as written |beta|/1000 < 1e-10 (measured, A = 2, 3, 5, 8, 16; proved bound 2/(1000(L - 1)) < 4e-8 for all A) against margins of 0.05 in scaled units, so the rule itself is in the line regime; "cannot be stacked" is therefore right for third rows that keep this regime and is not a theorem about polygons that add far corners with other tilts. My sampled look at the true polygon (A = 3, 4; 97 and 113 times; all lower faces by brute force) agrees: X_a, a >= 2, is in a face with a far corner on one unbroken stretch of sampled times, about -320 q^a to 12 q^a. SAMPLED, not a proof.

## Section B: the BOTTOM-TURN STATEMENT, restated (claim 4)

What is unclear in the text: (1) "lower faces in this order of time" (order of birth? of some time each?); (2) strict or not; (3) whether more corners are allowed; (4) range of theta. Points 3 and 4 do not matter: deleting a corner keeps every lower face of the rest, and theta can be moved into (0, 1) as in 1d. Points 1 and 2 must be fixed. Clean text:

**BT(A).** There are a strictly convex polygon with exactly 2A + 5 corners, named in cyclic order X_1, ..., X_A, Y_1, ..., Y_(A+2), Z_1, Z_2, Z_3, two real functions s, d on the corners, and real numbers theta_1 < theta_2 < ... < theta_2A, such that the k-th triangle of the list below is a lower face (Form 2: all other corners strictly above its plane) for the heights s + theta_k·d:
- k = 1..A-1: (X_a, Y_(A+3-a), Z_1) for a = A-1, A-2, ..., 1;
- k = A: (X_1, Y_(A+1), Z_2);
- k = A+1..2A: (X_a, Y_(A+1-a), Z_3) for a = 1, 2, ..., A.
**BOTTOM-TURN STATEMENT:** BT(A) holds for every A.

Checks (PROVED by inspection): the list has 2A triangles; all Y indices are in 1..A+2 (first row uses Y_4..Y_(A+2), last row Y_A..Y_1; Y_(A+1) only at the turn); no two triangles share two corners (first against last row: same X needs equal a, same Y needs a' = a - 2). BT(A) implies BT(A-1) (delete X_A and Y_1, rename Y_b to Y_(b-1)); so the alternative is clean: either BT(A) for all A, or BT fails for all A from some A_0 on. By S.3 any polygon for BT(A), A >= 3, must use the bend of the X, Y arc: the straight-line limit is impossible. Not checked: that this list equals "rows 2 and 3 of the honeycomb with R = 3 after renaming", the count "3A + 1 members on 2A + 10 corners" for three rows, and the builder's m = 18 example (READ ONLY).

## What I did not check
- The author's programs (only the head of tworow_check.py, after my run; same conventions as mine).
- "Two independent programs" of the author, his controls (I ran my own controls: times negated 0 of 12; row-1 partner shifted 6 of 12; far heights 0: 11 of 12; wrong cyclic order rejected).
- That the central triangles of the sweep are the honeycomb walk; all of section 4 beyond the wording of the statement; the remark on random starts and thin realisations; Lemma 2 and Lemma 3 of report 1.
- The full set Occ of the rule, or R2 of it.
- My proof for all A has had no second reader.

## Files in this folder
`check_b386.py` (parts A to H), `run1.log` (A = 2, 3, 4, 5, 6, 8, 12, 16, 24, 32 and parts B to H, 9.7 s), `run2.log` (A = 1, 48, 64), this report.
