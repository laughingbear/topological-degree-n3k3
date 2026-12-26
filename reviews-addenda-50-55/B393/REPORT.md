# B393 cold reading of the two row proofs (B386 two-row rule; B387 bottom-turn, three-row, four-row rules)

**Proof 1 (two-row rule, every A >= 1): CORRECT.** I found no error. Every step P0 to P5 was rederived by hand and every number of the certificate was recomputed with my own exact program. Nothing is left.
**Proof 2 (bottom-turn rule every A >= 1; three-row and four-row rules every A >= 2): CORRECT.** I found no error. Identity E, the exact form, P0, P1, P2, every row of P3, P5, table T and paragraph F were rederived or recomputed. The part the author left out in F (the five old rows with six far corners) is written out below (F-old) and holds. Four small wording remarks (W1 to W4), none of which changes a result.

Everything ran in the cloud workspace, folder /home/claude/blitz-D-2026-12-26/job17/B393/. Nothing ran on the user's computer. No web search, no other agents. Clock: about 12 minutes of the 50 were used when this report was written. I wrote and ran all my programs before opening any file of the authors other than the four texts named in the task. I opened no program of the authors at all. After my own runs I read the authors' stored configurations (26 json data files) to compare them with my build.

Status words: PROVED = derived by me here. EXACT = my own program, Python fractions. READ ONLY = read, not tested.

## Table

| item | verdict | what I did |
|---|---|---|
| A.P0 convex position and order (two-row) | CORRECT. PROVED; EXACT for 16 sizes | Rederived: Z_2 unique lowest; f = (2/e)x - y is L + 2 at Z_1 and at most 25·64^A + 1 elsewhere; mirror for Z_3; tangents for the arc. All corners are hull corners, upper chain = arc by x, lower chain = Z_3, Z_2, Z_1. Direct test of every side against every other corner: A = 1 to 13, 21, 40, 64, one orientation (clockwise). |
| A.P1 identity | CORRECT. PROVED; EXACT | Derived: h = l + beta·(y - y_ij) is affine, equals H at i and j, and beta = g(Z_p)/D(Z_p) fixes Z_p; on the arc y_k - y_ij(x_k) = -(x_k - x_i)(x_k - x_j)/1000. Both formulas equal the true margin (plane by cross product) on all 26 578 margins, A = 1, 2, 3, 5, 8, 13, 21, 40, 64. |
| A.P2 scaling and (sigma, kappa) | CORRECT. PROVED; EXACT | Recomputed by hand and by program: (8, 3), (-2815/288, 223/288), (-135167/66048, 3071/66048). Scaled form 256^a·margin = m(w) + (beta/1000)·P(w) equal on 25 950 arc margins, same nine A. |
| A.(*) certificate | CORRECT. EXACT | Six quartics as in the text. 48 evaluations (c = -4..4 without the own corner) of m - abs(P)/1000: all positive. 12 tail certificates (w >= 256 with m - P/1000, w <= 1/256 with m + P/1000): all shifted coefficients >= 0, constant term > 0. Sign of P on the two tails also certified. Coverage: c <= -4 by the first tail, c >= 4 by the second, -4..4 by evaluation, so every integer c other than the own corner (c = 0 left, c = delta right) is covered. |
| A. bound on beta | CORRECT. PROVED; EXACT | -e and e lie between x_i and x_j in every member (x_j >= 16^-A/8 > 64^-A/100), so abs(l(x_Z)) < 1, abs(H_Z) < 1, D <= -(L - 1): abs(beta) < 2/(L - 1) <= 3.2·10^-5 < 1, which is all that (*) needs. Measured abs(beta)·(L - 1)/2 = 0.0879 for every A run. Smallest m/abs(P): 0.051515 (row 1, right, c = -1), against 0.001 needed. |
| A.P3, P4 far corners | CORRECT. PROVED; EXACT | Every inequality rederived, including a = A - 1 (32q^A - q^a = -q^a/2 exactly, still strictly negative with the other terms), A = 1 (row 3 empty, turn at a = 1) and A = 2. Sign pattern g(Z_p) < 0 < g(Z_r), ratio of D positive (rows 1, 3) and g(Z_r) > g(Z_2) > 0, ratio in (0, 1) (turn): held for every member, nine A. |
| A.P5 times and pairs | CORRECT. PROVED; EXACT | Rederived; tested directly. |
| B. identity E, exact form | CORRECT. PROVED; EXACT | Derived both margins by substitution; the far-corner margin is (q_p - q_e)(D_e - l_w(xi_e)). Equal to the true margin on 155 737 margins (3 rules, A = 2 to 8, 10, 13, 16, 21, 32, 40, 64; bottom also A = 1). D_e > l_w(xi_e) held in every case. |
| B.P0 | CORRECT. PROVED; EXACT | phi is strictly concave with continuous derivative; Z on a strictly convex parabola with tangent slopes below 10^6; arc corners have y >= -4096. Tested as in A.P0. |
| B.P1 margins M_L, M_R | CORRECT. PROVED; EXACT | Derived from E with u = 4^-c. M_L = 256^a·margin and M_R = 256^a·margin checked on every arc margin of every run. |
| B. "positive at the corners of a box" | CORRECT. PROVED; EXACT | M is linear in (1 + q, tau, 1 + W·q). Divided by tau this vector is (nu + r, 1, nu + W·r); divided by q it is (mu + 1, t, mu + W). Both are affine in the pair, no mixed term. The division needs tau > 0 (bottom row 3) or q > 0 (three-row row 5, front row): true. Exact test: 1200 cases, 0 violations. |
| B.P2 certificates | CORRECT. EXACT | My own certificate routine (smallest K that works): bottom 14 of 14, three rows 24 of 24, front row 8 of 8. Cross-check by brute force for -60 <= c <= 60 at every box corner: 0 non-positive values. |
| B.P3 row 1 | CORRECT. PROVED; EXACT | Box, tau = 1, hand bounds 0.016 and 0.07 rederived (0.01587 and 0.0621), abs(q_1) < 1.6·10^-14, q_2, q_3 < -700. Note: from a = 4 on the far corners lie outside the interval (x_i, x_j), so l_h, l_w are extrapolated; the author's bounds go through the slope and cover this. |
| B.P3 turn | CORRECT. EXACT | q_2 - 768 = -2.9526·10^-13, the same rational number for A = 1, 2, 3, 8, 40 (and by the formula for every A); q_1 = -4.8466·10^-13; l_h(xi_3) = -0.48362, l_w(xi_3) = 0.000246; q_3 < 0 for every A. |
| B.P3 row 3 | CORRECT. PROVED; EXACT | f_3(theta_a) = 64^a·theta_a rederived. abs(l_h) <= 390.9·4^-a + 1.9583·10^-4·4^a <= 98 + 2·10^-4·4^a (my derivation); abs(l_w) < 0.00782; abs(q_3/tau - 1) < 2·10^-14; competitors as stated. |
| B.P5 | CORRECT. PROVED; EXACT | Rederived; one wording remark (W1). |
| B.T three rows | CORRECT. PROVED; EXACT | Boxes, deltas, taus, times, pairs checked. The general chord bound proved (below). One hand bound per row recomputed, in fact all of column 5 and the l_w column. A >= 2 is used in three places (times, f_4 < -0.05 at turn 1, f_5 < 0 at turn 1). |
| B.F four rows | CORRECT. PROVED; EXACT | Front row: tilt, box, bounds 2.64 and 3.3·10^-6 and 8243 rederived (2.625, 3.28·10^-6, 8194.6). Old rows with C = 6: rederived line by line (F-old below). One wording remark (W2). |
| C. direct test of the four claims | PASS | Four rules, A = 1 to 13, 21, 40, 64. Two-row and bottom: pass for every A. Three and four rows: pass for A >= 2, fail at A = 1, as the author says. |
| C. intermediate claims in numbers | all hold | See "Tests in numbers". |

## What is proved, for which A

- Two-row rule: for every A >= 1, a strictly convex polygon with 2A + 6 corners in the stated order, 2A triangles, each a lower face at its time, times strictly increasing, no two triangles with two common corners.
- Bottom-turn rule: the same for every A >= 1 (2A + 5 corners, 2A triangles).
- Three-row rule: for every A >= 2 (2A + 10 corners, 3A + 1 triangles). False at A = 1.
- Four-row rule: for every A >= 2 (2A + 11 corners, 4A triangles). False at A = 1.

Each proof is a hand argument plus a finite exact computation (quartics at box corners). Both parts have now been done by two parties.

## Wording remarks (no repair of substance was needed)

- W1 (Proof 2, P5): "2A + 5 corners, all used" is false at A = 1: R_3 and Z_1 are in no member (row 1 is empty). True for A >= 2. Likewise in the two-row rule at A = 1, Z_3 is in no member. Harmless.
- W2 (Proof 2, F): "every q_e < 10^-9 < 2.56·10^-5 <= q". What the bounds give is q >= 2.56·10^-5·(1 - 10^-9). Write "2.5·10^-5 < q". Harmless.
- W3 (Proof 2, T, turn 2): "corners c >= 0 only" is not needed. The certificate passes for every integer c.
- W4 (Proof 2, T): the column "abs(l_h) at most" is the maximum at a = 1 for rows 1 and 3 and is far from sharp (measured 0.0117 against 0.19); only turn 1, row 5 and bottom row 3 come near their bounds (0.89, 0.72, 0.98).

## Derivations I add, in full

**Chord bound (used in T and F).** l_v(xi) = v_i + (v_j - v_i)(xi - x_i)/(x_j - x_i). With x_j - x_i >= 16^-a and abs(xi - x_i) <= xibar + 16^-a the factor is at most 1 + xibar·16^a, so abs(l_v(xi)) <= abs(v_i) + (abs(v_i) + abs(v_j))(1 + xibar·16^a) <= (abs(v_i) + abs(v_j))(2 + xibar·16^a). It holds whether xi is inside or outside (x_i, x_j). EXACT test: 8362 cases, none above the bound.

**F-old: the five old rows with six far corners (the step the author did not rederive).** C = 6, xibar = 2.5·10^-6, D_e >= D + 1 - (5/12)^2, D = 10^12·64^A, so D_e - l_w > 0.99·10^12·64^A once abs(l_w) < 8193.
1. Front corner as a competitor. At every old time theta >= -12/64, so its tilt is at most -64^A/16 <= -256. Its effective tilt is (D_1·tilt + l_h)/(D_1 - l_w) with abs(l_h) < 1 + 1.42·10^-7·4^A and abs(l_w) < 8193: below -200. Every old member has q_p >= -10^-12. So the front corner never wins.
2. Row 1. abs(h_i) + abs(h_j) = 24·256^-a, so abs(l_h) <= 48·256^-a + 6·10^-5·16^-a <= 0.1876 < 0.19. abs(l_w) <= (W + 1)·256^-a·(2 + 2.5·10^-6·16^a) <= 8192.2 < 8193. abs(q - f) <= (0.19 + 2·10^-10·8193)/(0.99·10^12·64^A) < 1.93·10^-13·64^-A. Box [0, 2·10^-10] and all competitor comparisons of T hold unchanged.
3. Turn 1. abs(h_i) + abs(h_j) < 11·256^-A, so abs(l_h) <= 22·256^-A + 2.75·10^-5·16^-A (the author's 2.8·10^-5). abs(l_w) <= 8194·256^-A + 0.0103·16^-A <= 0.1251 for A >= 2. abs(q) < 3.4·10^-16·64^-A. f_5 = 512 - 64^(A+1)/25 < 0 needs A >= 2.
4. Row 3. abs(l_h) <= 2.0625·256^-a·(2 + 2.5·10^-6·16^a) < 0.0162; abs(l_w) <= 17·256^-a·(2 + ...) < 0.1329; correction < 1.72·10^-14·64^-A.
5. Turn 2. abs(l_h) <= 0.011523·2.00004 < 0.0231; abs(l_w) < 0.0083; correction < 10^-17.
6. Row 5. abs(h_i) + abs(h_j) <= 0.05603·4^-a, so abs(l_h) <= 0.1121·4^-a + 1.401·10^-7·4^a (the author's 1.42·10^-7); abs(l_w) < 0.00782; abs(q_5 - f_5) < 10^-13.
So every old row keeps its box of T and its winner. PROVED; EXACT for A = 2 to 8, 10, 13, 16, 21, 32, 40, 64 (0 failures).

## Tests in numbers

- Direct test (b393_rules.py): 4 rules × 16 sizes (A = 1 to 13, 21, 40, 64) = 64 runs. 62 PASS. The 2 FAIL are three rows and four rows at A = 1 (times not increasing; (L_1, R_2, turn corner) is not a lower face). Largest run: four rows, A = 64, 139 corners, 256 members, 1.6 s.
- Stored configurations of the authors equal to my build from the text (corners, order, s, d, members, order, times): 26 of 26.
- Proof 1: 48 evaluations positive, 12 tail certificates pass; smallest m/abs(P) = 0.051515; measured abs(beta) = 2.7·10^-6 (A = 1), 4.3·10^-8 (A = 2), 4.5·10^-120 (A = 64), always 0.0879 of the bound 2/(L - 1).
- Proof 2 certificates: 46 of 46 pass. K needed: 1 on the left side, delta + 1 on the right side (3, 4, 5 for delta = 2, 3, 4), 2 for the front row.
- Proof 2 hand bounds, 3 rules, A = 1 (bottom), 2 to 8, 10, 13, 16, 21, 32, 40, 64: 0 failures. Largest true/bound: bottom row 3 l_h 0.979; turn 1 l_h 0.889 (three), 0.873 (four); bottom row 1 l_w 0.886; row 5 l_h 0.715 (three), 0.711 (four); all others below 0.45. Measured abs(q_1) <= 1.8·10^-16 (bottom row 1), abs(q_3/tau - 1) <= 1.4·10^-17 (bottom row 3), abs(q/f - 1) <= 9.5·10^-14 (front row).
- Controls that must fail do fail, all four rules at A = 5: times negated, far corners with height 0, two corners exchanged in the order, one partner shifted by one index. Certificate routine rejects a quartic that is negative only at u = 4^-7. Widened boxes fail (bottom row 1 with q in [-1, 1]; three-row row 1 with tau = +12; row 5 with t in [1/5, 6]).

## What I did not check

- No program of the authors or of B386, B387 was opened; their logs were not read.
- Of B386: sections S and B, table rows 1d, 2', 3, 3', 4 (not part of the task). I did verify the one-line change of time in 1d.
- Of B387: R2 (honeycomb walk), R5 (section 4 of the builder), R6 (linear counts), the limit form and the tie cases of R3, the windows. Not part of the task.
- That the lists of the rules are the lists of the statements (TWO-ROW STATEMENT, BOTTOM-TURN STATEMENT, honeycomb R = 3): not compared.
- The tail certificates rest on my polynomial-shift routine; its only cross-check is the brute force for -60 <= c <= 60 and the control above.
- A = 64 is the largest size run; sizes between are the 16 listed.

## Files (all in /home/claude/blitz-D-2026-12-26/job17/B393/)

- b393_rules.py (own builder and direct checker), run_rules.txt, run_rules_more.txt, run_rules64.txt
- b393_proof.py (Proof 1 certificate, identity P1, beta; Proof 2 box certificates), run_proof.txt
- b393_two_scaled.py, run_two_scaled.txt (scaled form of Proof 1)
- b393_bounds.py (identity E, boxes, every hand bound), run_bounds.txt, run_bounds_more.txt, run_bounds64.txt
- b393_affine.py, run_affine.txt; b393_chord.py, run_chord.txt; b393_controls.py, run_controls.txt; b393_json.py, run_json.txt
- REPORT.md (this file)
