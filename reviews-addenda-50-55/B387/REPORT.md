# B387 cold review of step5/cp-bottom-build/REPORT.md (bottom turn, three rows, four rows)

Everything ran in the cloud workspace, folder /home/claude/blitz-D-2026-12-26/readers/B387/. Nothing ran on the user's computer. No web, no other agents. Started 19:37, report written at about minute 20 to 25 of 45. The workspace process restarted once after the report was written; all files were intact, and I then compared every number in this report with the run files (corrections made: the certificate counts, the bridge numbers in R5, the share in row 6, the list of ties in R3). I read CP-STATEMENT.md, sections Result, 1, 2, 3, 4 of the author's report, the honeycomb text in cp-break/REPORT.md, and B386's P0 to P5 as a model. I opened the author's check1.py, three.py, stmt3.py and the json files only after my own program had run.

Status words: PROVED = I derived it here (one reader, me; nobody has reread it). EXACT = my own program, Python fractions. READ ONLY = read, not tested.

**Short answer.** I found no error in the three rules. All exact tests pass for every size asked and for A = 32, 48, 64. The bottom-turn rule is now PROVED for every A >= 1, and with the same method the three-row and four-row rules for every A >= 2. The limit statement of section 1 is right except at ties and needs the repair below. Section 4 is a sketch; I give the one lemma that makes its "convex K" step rigorous and name the two that are missing. Nothing quadratic is hidden: even the set of ALL triangles that ever occur is linear in the number of corners.

## Table

| # | Claim | Verdict | What I did |
|---|---|---|---|
| 1a | Corners strictly convex in the stated cyclic order | CORRECT. EXACT for A = 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 48, 64, all three rules (all triples of corners, one orientation). PROVED for all A (P0) | own program b387_rules.py |
| 1b | Times strictly increasing in the stated order | CORRECT (EXACT same sizes; PROVED all A, P5). Remark: the times are not in (0, 1) (bottom: up to 195.05; three and four rows: negative times). Harmless, see R1 | same |
| 1c | Each member is a lower face at its time | CORRECT. EXACT same sizes, 0 failures. PROVED all A: bottom rule A >= 1; three and four rows A >= 2 | same; proof in R4 |
| 1d | No two members share two corners | CORRECT (EXACT; PROVED all A, P5) | same |
| 1e | Counts 2A, 3A + 1, 4A; corners 2A + 5, 2A + 10, 2A + 11 | CORRECT (EXACT). Remark: in the three-row and four-row rules the corner R_(A+5) lies in no member | same |
| 1f | Text of section 2 unambiguous | CORRECT AFTER REPAIR: four places need a sentence (R1). With my reading the configurations equal the author's json files exactly (corners, order, s, d, members, their order, times; all 26 files) | b387_honey.py |
| 1g | Sizes | Three-row and four-row rules FAIL at A = 1 (the author does not claim A = 1): 8·64^-1 > 3/100, and (L_1, R_2, Z_2) is not a lower face. Say "A >= 2". Four rows at A = 2 and 5, not run by the author: PASS | b387_rules.py 1 |
| 2 | Three-row members = honeycomb R = 3 in the order of its walk, with X_a = L_a, Y_b = R_(A+6-b) | CORRECT. Walk built from the text of cp-break; equal lists in equal order for A = 2, 3, 4, 5, 6, 8, 12, 16, 24, 32 (EXACT), and by hand for all A (R2). One ambiguity in the honeycomb text (R2) | b387_honey.py |
| 3 | Limit statement of section 1 | CORRECT AFTER REPAIR. As written ("iff f_c is the largest tilt") it is wrong at ties and silent on how large D must be. Exact finite-D form PROVED (R3) and EXACT on 24597 triples (i, j, Z_c, theta): 24597 agree | b387_proof.py |
| 4 | "For all A" (author: GUESS) | Bottom-turn rule: PROVED for every A >= 1 (R4, P0 to P5). Three rows and four rows: PROVED for every A >= 2 by the same method (R4, T and F), written with less detail; every hand bound was also tested EXACT for A <= 32 | b387_proof.py, b387_proof3.py, b387_bounds.py |
| 5 | Section 4, "K convex, so no second top turn" | SKETCH, not a proof, not wrong as far as I can test. Shown: K is convex. Not shown: the two links from K to the bridge. Lemma U (PROVED) makes the convexity step exact; two lemmas are missing (R5) | hand; b387_explore_K.py |
| 6 | All families linear, nothing quadratic hidden | CORRECT. Counts confirmed. Stronger (EXACT): the number of ALL triangles that are lower faces at some real theta is 18A + 3 (bottom, A = 2..16), 26A + 44 (three, A = 2..16), 30A + 61 (four, A = 2..16). Remark: the rule's family is not the largest family of its own configuration (it has between half and two thirds of it) | b387_occ.py |
| - | Self-similar windows of section 3: (0.2764, 1.879) and (0.1795, 3.248) | CORRECT, EXACT at finite D for A = 4, 8 (same numbers for every a) | b387_windows.py |

## R1. Places where the text of section 2 needs a sentence (the reading that works)
1. **Four rows.** "One more far corner in front (C = 6)": the new corner is Z_1; the five old ones become Z_2..Z_6 with their old tilts; ALL six x-positions and depths are recomputed from the common formula with C = 6; D = 10^12·64^A and j = 1..A+5 stay. This reading equals four_A.json exactly. The text does not say it.
2. **Times.** CP Form 2 asks 0 < theta < 1 with heights (1 - theta)·s + theta·t. The rules use s + theta·d with times up to 195.05 (bottom) and negative times (three, four). Repair: take theta_0 below all times and theta_1 above (for example -1 and 200) and put s' = s + theta_0·d, t' = s + theta_1·d; then (1 - u)·s' + u·t' = s + (theta_0 + u·(theta_1 - theta_0))·d, so every member is in Occ of Form 2.
3. **Idle corner.** Three and four rows: R_(A+5) (= Y_1) is in no member. The corner counts 2A + 10 and 2A + 11 include it. (In the honeycomb Y_1 is in no member either.)
4. **Range of A.** Three and four rows need A >= 2.
Nothing else was ambiguous: a = 1..A for the L in all rules; R from the largest index down; depth means y = -D_k.

## R2. Honeycomb, by hand (PROVED) and one ambiguity in cp-break
R = 3: C = 5, B = A + 5, s = A + 7. Start (1, A+5, 1), sum s. Row c = 1: +a, -b alternately; the triples with sum s are (a, A+6-a, 1), a = 1..A. Then +c, -b, +c: member (A, 5, 2). Row 3, backwards -a, +b: members (a, A+4-a, 3), a = A-1..1. Then +c, -b, +c: member (1, A+2, 4). Row 5: members (a, A+2-a, 5), a = 1..A. With Y_b = R_(A+6-b) these are (L_a, R_a, Z_1); (L_A, R_(A+1), Z_2); (L_a, R_(a+2), Z_3), a = A-1..1; (L_1, R_4, Z_4); (L_a, R_(a+4), Z_5): the three-row list in its order. 3A + 1 members.
Ambiguity: cp-break says rows c = 1, 5, 9, .. take "steps +a, -b, +a, -b". Row 1 starts at sum s, so its first step is +a; row 5 is entered at sum s + 1, so its first step must be -b. I took "the step that keeps the sum in {s, s+1}". With this reading the member count A·R + ceil(R/2) - 1 holds for 2 <= A <= 11, 1 <= R <= 8 (EXACT).
Not checked: that the central triangles of the real sweep follow the whole walk (the author says the same).

## R3. The limit statement, exact form and proof (PROVED; EXACT test)
Notation. Arc corner k: point (x_k, -w_k), height h_k = s_k + theta·d_k. Far corner e: point (xi_e, -D_e), height -D_e·f_e(theta). For two arc corners i, j and a function v on arc corners let l_v be the straight line through (x_i, v_i), (x_j, v_j). Put

  q_e = (D_e·f_e + l_h(xi_e)) / (D_e - l_w(xi_e))   (the effective tilt of Z_e for the edge ij at time theta).

**Identity E.** The plane through the lifted corners i, j, Z_p is g(x, y) = l_h(x) + q_p·(l_w(x) + y). Hence
- arc corner k: height minus plane = [h_k + q_p·w_k] - [l_h(x_k) + q_p·l_w(x_k)], the margin of k over the line through i, j in the line picture with heights h + q_p·w;
- far corner e: height minus plane = (q_p - q_e)·(D_e - l_w(xi_e)).
Proof: g is affine; at i and j, l_w = w so g = h; at Z_p, g = l_h(xi_p) - q_p·(D_p - l_w(xi_p)) = -D_p·f_p. The two margins are substitutions.

**Exact form.** If every far corner lies strictly below the line through corners i and j (D_e > l_w(xi_e)), then (i, j, Z_p) is a lower face at theta if and only if q_p > q_e for every e other than p AND every other arc corner is strictly above the line through i, j for the heights h + q_p·w.

**Limit form (the repair of section 1).** q_e - f_e = (l_h(xi_e) + f_e·l_w(xi_e)) / (D_e - l_w(xi_e)), which tends to 0 when D grows and arc, tilts, theta, xi stay fixed. So: (a) if f_p is STRICTLY the largest tilt and ij is an edge of the lower hull for heights h + f_p·w in the strict sense, then (i, j, Z_p) is a lower face for all large D; (b) if some tilt is strictly larger, or some arc corner is strictly below the line, it is not, for all large D; (c) at a tie (two largest tilts equal, or an arc corner on the line) the limit decides nothing: the sign of q_p - q_e decides, and it depends on the edge. The D needed depends on theta, on the edge and on the arc; it is not uniform near ties.
The tie case is real: at D = 10^12, bottom rule A = 3, theta = 64 (f_1 = f_2 = 0), (L_1, R_3, Z_2) IS a lower face. Three rows A = 3, theta = 0 (f_1 = f_2): 10 triangles are lower faces, 7 with Z_1 and 3 with Z_2. These are all the disagreements of the statement as written (bottom A = 3: 1 of 1596; bottom A = 5: 1 of 5346; three rows A = 3: 10 of 7425; four rows A = 3: 10 of 10230; every one at a tie, listed in run_dis.txt); the exact form has none.
Also: the statement covers triangles with one far corner only, and in the rules D is fixed (bottom: 10^12) while A grows; that this is enough for every A is part of the proof below, not of the limit statement.

## R4. Proof for all A
W = 16^5. L_a: x = -16^-a, w = s = 256^-a, d = 4^-a. R_j: x = 2·16^-j, w = W·256^-j, s = 256^-j, d = -4^-j.

**P0. Convex position and order (all three rules, every A).** The arc corners lie on the graph of phi(x) = -x² (x <= 0), -(W/4)·x² (x >= 0), which is strictly concave with a continuous derivative; the tangent at an arc corner has every other arc corner strictly below it, and it stays above -10^4 on |x| <= 3·10^-6, far above the Z. The Z lie on the strictly convex parabola y = -(D+1) + (10^6·x/C)²; its tangents have slope at most 10^6 in size, so at an arc corner (|x| <= 1/8) they are below -D + 125000 < -4096 <= y. So every corner is a corner of the hull; upper chain = arc in order of x (L_1..L_A, then R from the largest index down), lower chain = Z in order of x (Z_1 has the largest x). That is the stated cyclic order.

**P1. Scale of the member.** Member (L_a, R_(a+delta), Z_p) at time theta; tau = 64^a·theta, q = q_p, v = 4^-delta, eta_i = 1 + q + tau, eta_j = (1 + W·q)·v^4 - tau·v, sigma = (eta_j - eta_i)/(2v² + 1), kappa = -(eta_i + sigma). By identity E, for u = 4^-c:
- 256^a × margin of L_(a+c) = M_L(u) = (1 + q)·u^4 + sigma·u² + tau·u + kappa;
- 256^a × margin of R_(a+c) = M_R(u) = (1 + W·q)·u^4 - 2·sigma·u² - tau·u + kappa.
M_L, M_R are linear in the vector (1 + q, tau, 1 + W·q), so for fixed u they are affine in (tau, q), and after division by tau or by q affine in the normalised pair. Positive at the corners of a box means positive on the box. (EXACT test of both formulas against the true margins: bottom A = 2, 3, 5, 8, 16, 24; three and four A = 2, 3, 5, 8, 16, 24, 32; all members, all corners.)

**P2. Certificate.** For a quartic p and an own index c0: p(4^-c) > 0 for EVERY integer c other than c0, shown by (i) evaluation for |c| <= K; (ii) all coefficients of p(4^K + t) >= 0 with positive constant term; (iii) the same for u^4·p(1/u) at u = 4^K + t. K = 3, 4 or 5 in all cases. The real corners have c in a finite range of integers, so this covers them for every a and A.

**P3. Bottom-turn rule (C = 3, D = 10^12, xi = 10^-6, 0, -10^-6; D_e between D + 8/9 and D + 1).**

| row | member, time | box certified (P2, all corners of the box, left and right) | hand bounds | far corners |
|---|---|---|---|---|
| 1 | (L_a, R_(a+2), Z_1), theta = 64^-a, a <= A-1; delta = 2, tau = 1 | q in [-10^-13, 10^-13] | h_i = 2·256^-a, abs(h_j) < 256^-a/16, slope of l_h at most 2.0625·16^-a, so abs(l_h) < 0.016; w_j = 16·256^-a, abs(l_w) < 0.07; q_1 = l_h/(D_1 - l_w), abs(q_1) < 1.6·10^-14 | f_2 = 12(64^-a - 64) < -767 and f_3 < -191·64²; numerators negative, denominators in (0, 10^12 + 2): q_2, q_3 < -700 < q_1 |
| turn | (L_1, R_4, Z_2), theta = 128; delta = 3, tau = 8192 | q = q_2 exactly; a rational number that does not depend on A: 768 - 2.95·10^-13 | none needed | q_1 = -4.85·10^-13 < q_2 (exact numbers); q_3 = (-64^(A+2)·D_3 + l_h)/(D_3 - l_w) with l_h(xi_3) = -0.4836, l_w(xi_3) = 0.000246, so q_3 < 0 < q_2 for every A |
| 3 | (L_a, R_(a+4), Z_3), theta_a = 192/(1 - 64^(a-A-1)), a = 1..A; delta = 4. Note f_3(theta_a) = 64^a·theta_a = tau | divided by tau: nu = 1/tau in [0, 1/12288], r = q/tau in [1 - 10^-12, 1 + 10^-12] | theta < 195.1; abs(l_h) <= 98 + 2·10^-4·4^a; abs(l_w) < 0.008; q_3 - tau = (l_h + tau·l_w)/(D_3 - l_w), so abs(q_3/tau - 1) < 2·10^-14; tau >= 192·64^a | q_2 < 1574 + 3·10^-16·4^a and q_1 < 1 + 10^-15·4^a, both below 192·64^a·(1 - 10^-12) <= q_3 |

All certificates pass (K = 3; right side of row 3: K = 5; right side of the turn: K = 4). Measured: abs(q_1) <= 1.8·10^-16, abs(q_3/tau - 1) <= 1.4·10^-17, the same for every A run.

**P5. Times and pairs (bottom).** 64^-a rises as a falls and is at most 1/64 < 128 < 192/(1 - 64^-A) < ... < 192·64/63. The three rows have different Z, so two members share two corners only if they have the same L and the same R; the index differences (R minus L) are 2, 3, 4 in the three rows, and inside a row the L are distinct. So no two members share two corners. Counts: (A-1) + 1 + A = 2A members; A + (A+2) + 3 = 2A + 5 corners, all used.

Together with P0: **for every A >= 1 the bottom-turn rule is a strictly convex polygon with 2A + 5 corners and 2A triangles that are lower faces at strictly increasing times, no two with two common corners.** PROVED (one reader).

**T. Three rows (A >= 2; C = 5, D = 10^12·64^A, abs(xi) <= 2·10^-6).** Same method. General chord bound: abs(l_v(xi)) <= (abs(v_i) + abs(v_j))·(2 + xibar·16^a), because x_j - x_i >= 16^-a. In all rows abs(l_w) < 8193, so D_e - l_w > 0.99·10^12·64^A.

| row | member, time | delta, tau | box certified | abs(l_h), abs(l_w) at most | why q_p is in the box | competitors |
|---|---|---|---|---|---|---|
| 1 | (L_a, R_a, Z_1), -12·64^-a | 0, -12 | q in [0, 2·10^-10] | 0.19; 8193 | f_1 = 12·10^-9·64^-a; abs(q_1 - f_1) < 2.1·10^-13·64^-A | f_2 = 0, f_3, f_4, f_5 < 0: every q_e < 2·10^-13·64^-A < 1.19·10^-8·64^-A <= q_1 |
| turn 1 | (L_A, R_(A+1), Z_2), 8·64^-A | 1, 8 | q in [-10^-12, 10^-12] | 22·256^-A + 2.2·10^-5·16^-A; 0.13 | abs(q_2) < 4·10^-16·64^-A | f_1 = -8·10^-9·64^-A, f_3 = -24·10^-9·64^-A, corrections < 10^-15·64^-A; f_4 < -0.05; f_5 < 0 |
| 3 | (L_a, R_(a+2), Z_3), 64^-a, a <= A-1 | 2, 1 | q in [-10^-12, 10^-10] | 0.017; 0.14 | 32·10^-9·64^-A <= f_3 <= 1.6·10^-11; correction < 2·10^-14·64^-A | f_2 = 0 and f_1 < 0 with the same correction; f_4 <= -0.013; f_5 < 0 |
| turn 2 | (L_1, R_4, Z_4), 3/100 | 3, 1.92 | q in [0.03 - 10^-9, 0.03 + 10^-9], corners c >= 0 only (a = 1) | 0.024; 0.009 | f_4 = 0.03; correction < 10^-15 | f_1, f_2, f_3 <= 3·10^-11; f_5 < 0 |
| 5 | (L_a, R_(a+4), Z_5), 1/25 + 64^(a-A-2) | 4; f_5 = 64^(a-1) | divided by q: mu = 1/q in [0, 1 + 10^-9], t = tau/q in [2.56(1 - 10^-9), (2.56 + 1/64)(1 + 10^-9)] | 0.1124·4^-a + 1.13·10^-7·4^a; 0.008 | abs(q_5 - f_5) < 10^-13; tau/f_5 = 64·theta in (2.56, 2.56 + 1/64] | q_4 < 0.062; q_1, q_2, q_3 < 10^-9; q_5 > 0.99 |

Times: -12·64^-a rises with a; then 8·64^-A < 64^-(A-1) < ... < 1/64 < 3/100 < 1/25 + 64^(a-A-2), rising with a. (For A = 1 the third step fails: 1/8 > 3/100.) Pairs: the index differences are 0, 1, 2, 3, 4 in the five rows, so the same L and the same R never occur in two rows. All 24 certificates pass (12 box corners, left and right side each). **Three rows hold for every A >= 2.** PROVED (one reader; the bounds table is the part to recheck).

**F. Four rows (A >= 2; C = 6, abs(xi) <= 2.5·10^-6).** Front row: (L_b, R_(b-1), Z_1), b = a + 1 = 2..A, theta = -1/4 - 64^(a-A)/2500000, delta = -1 from L_b, f = 64^b/(1.6·10^8). Box, divided by q: mu in [0, 39063], t in [-40000100, -39999900]; 8 certificates pass (K = 3). Bounds: abs(l_h) <= 2.64·4^-b + 3.3·10^-6·4^b, abs(l_w) <= 8243, abs(q/f - 1) < 10^-9; competitors: old f_1 = 2.5·10^-10, the others <= 0, so every q_e < 10^-9 < 2.56·10^-5 <= q. For the five old rows the front corner has tilt at most -0.0625·64^A at their times, so its effective tilt is below -1; the bounds of T hold with 2·10^-6 replaced by 2.5·10^-6 (the two entries that change: 2.8·10^-5 in turn 1, 1.42·10^-7 in row 5). Times: all front times are below -1/4 < -12/64 and rise as a falls. Pairs: index difference -1 is new. **Four rows hold for every A >= 2.** PROVED, but this is the part I wrote fastest: the old rows were not rederived line by line with C = 6, only their bounds were retested (EXACT, A <= 32).

## R5. Section 4, what is and is not shown
Shown (PROVED): for each fixed edge ij the far corner that wins is the one with the largest effective tilt q_e, each q_e is affine in theta, so the winning tilt is a convex, piecewise straight function of theta. In the limit this is the author's K.
Not shown by the author: (1) that the bridge depends on (theta, K) through one number; (2) that a negative K gives no rows; (3) any definition of "row" and "turn" for which "at most four" is a statement. So it is a sketch, as the author says. I found nothing false in it.
What I can add:
- **Exact scaling law (PROVED, two lines).** Shifting every index of the arc by one multiplies x by 1/16 and the heights s + theta·d + K·w by 1/256 if theta is replaced by 64·theta, K unchanged. So for an arc without ends, bridge(theta/64, K) = bridge(theta, K) shifted one step inwards.
- **Lemma U (PROVED).** K convex and piecewise straight, c > 0, 1 + c·K > 0. Then g(theta) = abs(theta)/(1 + c·K(theta)) rises and then falls on theta > 0, and also on theta < 0; it has no interior minimum on either side. Proof: on a piece K = alpha + beta·theta, g' has the sign of 1 + c·alpha for theta > 0 and the opposite sign for theta < 0. At a corner of K at theta_0 the intercept changes by -(beta' - beta)·theta_0 with beta' > beta: the intercepts fall as theta rises on theta > 0 and rise on theta < 0. So the sign of g' changes at most once on each side, from + to -.
- If the size of the bridge is g up to a bounded factor, Lemma U gives exactly the author's conclusion: one bottom turn on each side of theta = 0, the only top turn at theta = 0, at most four long rows. All four rows of the rules fit: intercepts 0 and -0.06 (growing), -64^(A+1)/25 (shrinking) on theta > 0; 0 (shrinking) and -64^A/4 (growing) on theta < 0.
- **Missing lemma 1:** bridge index = -log_64 abs(theta) + log_64(1 + c·K) + O(1) for K >= 0, with c = 1 for theta > 0 and c of the order 64^4 = 16·W for theta < 0. Evidence only (EXACT table, A = 12, theta = ±64^-t, K = 0, 1/W, 1/64, 1, 64, 64^3, 64^6): the left end of the bridge is L_a with a = t, t, t, t, t + 1, t + 3, t + 6 for theta > 0 (t >= 1) and a = t + 1, t + 1, t + 3, t + 4, t + 5, t + 7, t + 10 for theta < 0, until the inner end of the arc is reached.
- **Missing lemma 2:** K < -1/W gives no rows. Evidence only (same table): for K = -2/W, -64/W, -1/2, -2, -64, -64^3, -64^6 the bridge is stuck at (L_1, R_1) or (L_2, R_1).
With these two lemmas the sketch would be a proof for the limit picture of THIS arc and rows longer than a constant. It says nothing about other arcs, far corners in several directions, or finite D near ties.

## R6. Linear counts
Members per corner: (m - 5)/m, (3m - 28)/(2m), (2m - 22)/m. For each configuration I computed every triangle that is a lower face on some interval of real theta (EXACT; each margin is affine in theta):

| rule | A | corners | rule's family | all occurring triangles | largest family inside them |
|---|---|---|---|---|---|
| bottom | 2, 3, 4, 5, 6, 8, 12, 16 | 2A + 5 | 2A | 39, 57, 75, 93, 111, 147, 219, 291 = 18A + 3 | 9, 13, 16, 20, 24, 32, 48, 64 (= 4A from A = 4) |
| three | 2, 3, 4, 5, 6, 8, 12, 16 | 2A + 10 | 3A + 1 | 96, 122, 148, 174, 200, 252, 356, 460 = 26A + 44 | 19, 24, 29, 33, 38, 48, 67, 86 |
| four | 2, 3, 4, 5, 6, 8, 12, 16 | 2A + 11 | 4A | 121, 151, 181, 211, 241, 301, 421, 541 = 30A + 61 | 23, 29, 35, 41, 46, 57, 80, 102 |

So no family in these configurations can be larger than 30A + 61. The last column is from an integer-programming solver (scipy HiGHS, status optimal), not exact arithmetic; it counts triangles of every kind and all real theta. For larger A the formulas are a GUESS.

## Tests in numbers
- b387_rules.py: 3 rules × 12 sizes (A = 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 48, 64) = 36 runs, all PASS; largest: four rows A = 64, 139 corners, 256 members. A = 1: bottom PASS, three and four FAIL (see 1g).
- Author's 26 json files equal my build from the text: 26 of 26.
- Honeycomb: 10 sizes equal; count formula 80 of 80 (A, R) pairs.
- Limit statement: exact form 24597 of 24597; statement as written 22 disagreements, all at ties.
- Certificates: bottom 14 (and 2 more for the turn with the real range of corners only), three 24, four 8 more; none failed. Identity P1: 3968 (bottom) and 13867 + 18544 (three, four) margins equal.
- Hand bounds: hold in all 21 runs (3 rules × A = 2, 3, 5, 8, 16, 24, 32); largest true value / bound = 0.98.
- Windows: row 1 alive for theta·64^a in (0.2764, 1.8790); row 3 for f_3/(64^a·theta) in (0.1795, 3.2477); turn alive for theta in (64.86, 192).

## What I did not check
- The author's check2.py, controls.py, explore*.py, design.py, four.py, bottom.py (not opened or only skimmed); section 5; the stored example rule_real_4_3.json.
- "With Y_b = R_(A+5-b) the bottom rule is the BOTTOM-TURN STATEMENT's list" (stmt.py): not checked, I did not read the statement itself.
- "One more step for every factor 64 in c" (explore2.py); the interval (0.0043, 0.0295) for the kick agrees with my window (0.2764/64, 1.879/64) but I did not test other kick times.
- That the sweep's central triangles are the whole honeycomb walk.
- My proofs were written once and not reread by anyone. The second reader should recheck: identity E, the bounds tables of P3 and T, and the old rows of F with C = 6.

## Files (all in /home/claude/blitz-D-2026-12-26/readers/B387/)
- b387_rules.py (own builder and checker), run1.txt, run2.txt, run_A1.txt, own_results_*.json
- b387_honey.py, run_honey.txt (honeycomb walk; comparison with the author's json)
- b387_proof.py, run_proof.txt (identity E, bottom certificates, limit statement); b387_dis.py, run_dis.txt (the ties)
- b387_proof3.py, run_proof3.txt (three and four rows: boxes); b387_bounds.py, run_bounds.txt (hand bounds)
- b387_occ.py, run_occ.txt, run_occ2.txt (all occurring triangles, largest family); b387_windows.py, run_windows.txt
- b387_explore_K.py, run_explore_K.txt (bridge table for R5)
- REPORT.md (this file)
