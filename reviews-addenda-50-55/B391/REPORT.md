**PROOF CORRECT for list 1** (every step A to F holds; one mislabelled reason in the parenthesis of step F, repaired below, no mathematical gap). List 2: the 29-step replay is correct too (all of it checked by hand). The "Consequence" is CORRECT AFTER REPAIR: it holds only "in the order of the walk" (or the reversed order), and for R >= 5 the formula for b must be changed.

# REPORT of cold reader B391 (folder readers/B391/)

Everything ran in the cloud workspace, inside this folder only; other folders were only read. No web, no other agents, no contact with anyone. About 14 of the 30 minutes used. Status words: PROVED (derived by me by hand), EXACT (my own program, fractions or whole numbers), READ ONLY (taken from another report or file without recheck).

## Table

| item | verdict | what I did |
|---|---|---|
| 1. Rule 1 | CORRECT (PROVED) | own proof, see P1; the precise form matters (three uses, all correct) |
| 2. Rule 2 | CORRECT (PROVED) | own proof, see P2; needs no general position |
| 3. Rule 3 | CORRECT (PROVED), statement needs the general-position clause written out | own proof incl. the subset claim and the four cases, see P3. Needed: no four of the FIVE lifted corners coplanar at THAT time |
| 4. Genericity remark | CORRECT (PROVED), can be sharpened | moving s alone is enough; the times need not move; moving the times alone is NOT enough, see P4 |
| 5. Steps A, B, C, D, E | CORRECT (PROVED) | every pentagon written out by hand (below), every "one change" checked with its direction of time; also replayed by my own program (force.py, EXACT) |
| 5. Step F | CORRECT AFTER REPAIR (cosmetic) | all five fans are excluded, but the reason given for the fan at p is the wrong label, see repair R1 |
| 6. List 2 | CORRECT (PROVED by hand check of the replay) | all 16 given facts and all 29 forcing steps of proof_2_0.out checked by hand, one by one; my own forcing program also reaches a contradiction for list 2 (EXACT) |
| 7. Consequence | CORRECT AFTER REPAIR | containment and time order PROVED by hand for all A >= 4, R >= 4 and EXACT for A = 4..8, R = 4..6; b = A + 6 - a is right only for R = 4, see R2; exact wording of what is excluded in R3 |
| 8. Exact test of Rules 1 to 3 | 0 violations (EXACT) | 420 random convex whole-number polygons, 6 to 9 corners, whole-number s, d, up to 6 rational times: 26 429 quadrilaterals (Rule 1), 66 420 cases (Rule 2), 134 860 pentagon-times (Rule 3). Two controls that must fail do fail |

## P1. Rule 1 (PROVED)
Four corners 1, 2, 3, 4 in cyclic order of a strictly convex polygon: the diagonals 13 and 24 cross, so there are numbers L1..L4 > 0 with L1·P1 + L3·P3 = L2·P2 + L4·P4 and L1 + L3 = L2 + L4. Put W = L1·h1 + L3·h3 - L2·h2 - L4·h4. The L's depend on the positions only and h = s + theta·d, so **W(theta) = A + theta·B is linear in theta**. The plane through the lifted corners 1, 2, 3 has at P4 the height (L1·h1 + L3·h3 - L2·h2)/L4, so corner 4 is strictly above it exactly when W < 0; the same holds for triangle 134 and corner 2. Likewise 124 and 234 are lower faces of the four exactly when W > 0. So: W < 0 means diagonal 1-3, W > 0 means diagonal 2-4, W = 0 means the four are coplanar and there is no diagonal. A linear function changes sign at most once. The three forms used in the proof all follow: (i) diagonal X at t and Y at t' > t gives Y at every later time; (ii) the same gives X at every time before t; (iii) X at two times gives X between them.

## P2. Rule 2 (PROVED)
Let abc be a lower face of all corners and k another corner. Then k is strictly above the plane of abc, so abc is a lower face of the four corners a, b, c, k. In the quadrilateral, k has two neighbours and one opposite corner; the triangle abc contains the diagonal joining the two neighbours of k. By P1 a lower face of four corners contains the lower diagonal. So the diagonal is the one that does not end at k. The condition is strict, so W is not 0 here: no general position is needed.

## P3. Rule 3 (PROVED)
**Subset claim.** If abc is a lower face of a set S of corners and a, b, c lie in a subset T, then every other corner of T is a corner of S, hence strictly above the plane of abc: abc is a lower face of T. (One line; correct.)
**General position needed, exactly:** at the time in question no four of the five lifted corners are coplanar (W is not 0 for each of the five quadrilaterals of the pentagon at that time). Nothing about other corners or other times.
**Proof.** Take the lower hull of the five lifted corners. Its faces project to convex cells that tile the pentagon; each cell has its lifted corners in one plane and all other lifted corners strictly above. No four coplanar: every cell is a triangle and is a lower face in the sense of the setting; conversely every lower face of the five is a cell. Each corner is an extreme point of the pentagon, so it is a corner of some cell. So the lower faces are a triangulation of the pentagon: 3 triangles, 2 diagonals that do not cross. Of the five diagonals of a pentagon, two that do not cross share an end v (13 crosses 24 and 25, and does not cross 14 and 35 only). So the triangulation is the fan at v: triangles (v, v+1, v+2), (v, v+2, v+3), (v, v+3, v+4).
Four cases, corner w removed, each time a fan triangle without w is a lower face of the remaining four (subset claim) and fixes their diagonal (P2):
- w = v+1: (v, v+2, v+3) and (v, v+3, v+4) remain, diagonal v to v+3.
- w = v+2: (v, v+3, v+4) remains; in the order v, v+1, v+3, v+4 its edge v to v+3 is the diagonal.
- w = v+3: (v, v+1, v+2) remains; in the order v, v+1, v+2, v+4 its edge v to v+2 is the diagonal.
- w = v+4: (v, v+1, v+2) and (v, v+2, v+3) remain, diagonal v to v+2.
All four diagonals end at v. The fifth quadrilateral (without v) is not decided by the fan.
**Special case.** A lower face of all corners whose corners lie in the pentagon is a lower face of the five (subset claim), hence one of the three cells, hence a fan triangle. Consequence used in the proof: a member with two diagonals of the pentagon as edges forces the fan at their common end; a member with one diagonal as an edge leaves the two ends of that diagonal.

## P4. Genericity (PROVED; sharper than the text)
Keep the polygon, d and the six times; move s only. The 48 conditions "member i is a lower face at t_i" are strict and continuous in s, so they hold for all s near the given one. For a four-set Q and a time t_i, "coplanar" is W = A_Q(s) + t_i·B_Q(d) = 0, and A_Q(s) = L1·s1 + L3·s3 - L2·s2 - L4·s4 is a linear form in s that is not zero (all L > 0). So the bad s lie in 330 x 6 = 1980 hyperplanes of the 11-dimensional s-space, and s near the given one outside all of them exists. The times do not move, so their order is kept; the polygon does not move, so it stays strictly convex. **Yes, one may assume it.** Two remarks: moving the times is not needed; moving the times alone would not be enough (if s and d are both affine on four corners, these are coplanar at every time, and only a change of s removes this). The proof uses the rules only at the six times, so this is all that is needed.

## Item 5. Steps A to F by hand
Order p, q, r, y1, y2, y3, y4, z1, z2, z3, z4. "S" = side of the pentagon, "D" = diagonal.

| step | pentagon in cyclic order, time | diagonals of the pentagon | what decides the fan | fan | quadrilateral and its diagonal |
|---|---|---|---|---|---|
| A | (q, r, y3, y4, z1), t2 | q-y3, q-y4, r-y4, r-z1, y3-z1 | M2 = (r, y3, z1): r-y3 S, y3-z1 D, r-z1 D | z1 | (q, r, y4, z1): r-z1 at t2 |
| A | Rule 2, M1 = (q, y4, z1), k = r, t1 | | | | (q, r, y4, z1): q-y4 at t1 |
| A | one change: q-y4 at t1, r-z1 at t2, so r-z1 at every time after t2 | | | | **r-z1 at t3**: correct |
| B | Rule 2, M4 = (q, y2, z3), k = r, t4 | | | | (q, r, y2, z3): q-y2 at t4 |
| B | (q, r, y1, y2, z3), t5 | q-y1, q-y2, r-y2, r-z3, y1-z3 | M5 = (r, y1, z3): r-y1 S, y1-z3 D, r-z3 D | z3 | (q, r, y2, z3): r-z3 at t5 |
| B | one change: q-y2 at t4, r-z3 at t5, so r-z3 after t5 | | | | **r-z3 at t6**: correct |
| C | (p, r, y2, z3, z4), t6 | p-y2, p-z3, r-z3, r-z4, y2-z4 | M6 = (p, y2, z4): p-y2 D, y2-z4 D, z4-p S | y2 | (p, r, y2, z3): p-y2 at t6 |
| C | (p, q, r, y2, z3), t6 | p-r, p-y2, q-y2, q-z3, r-z3 | (p, r, y2, z3) has p-y2: excludes r, z3. (q, r, y2, z3) has r-z3 (B): excludes q, y2 | p | (p, q, r, z3): **p-r at t6**: correct |
| D | (p, q, r, y2, z3), t4 | as above | M4 = (q, y2, z3): q-y2 D, y2-z3 S, q-z3 D | q | (p, q, r, z3): q-z3 at t4 |
| D | one change: q-z3 at t4, p-r at t6, so q-z3 at every time BEFORE t4 | | | | **q-z3 at t3**: correct (t3 < t4) |
| E | (p, r, y4, z1, z2), t3 | p-y4, p-z1, r-z1, r-z2, y4-z2 | M3 = (p, y4, z2): p-y4 D, y4-z2 D, z2-p S | y4 | (r, y4, z1, z2): y4-z2 |
| E | (q, r, y4, z1, z2), t3 | q-y4, q-z1, r-z1, r-z2, y4-z2 | (r, y4, z1, z2) has y4-z2: excludes r, z1. (q, r, y4, z1) has r-z1 (A): excludes q, y4 | z2 | (q, r, y4, z2): r-z2 |
| E | (p, q, r, y4, z2), t3 | p-r, p-y4, q-y4, q-z2, r-z2 | M3: p-y4 D, y4-z2 S, z2-p S: fan at p or y4. (q, r, y4, z2) has r-z2: excludes y4 | p | (p, q, r, z2): **p-r** |
| E | (p, q, y4, z2, z3), t3 | p-y4, p-z2, q-z2, q-z3, y4-z3 | M3: p-y4 D, y4-z2 S, p-z2 D | p | (p, q, z2, z3): **p-z2** |
| F | (p, q, r, z2, z3), t3 | p-r, p-z2, q-z2, q-z3, r-z3 | facts: (p, q, z2, z3) p-z2; (p, q, r, z3) q-z3; (p, q, r, z2) p-r | none | contradiction, see R1 |

All fans, all diagonals and all three uses of "one change" are as the text says. Times: A goes forward (t1, t2 to t3), B forward (t4, t5 to t6), D backward (t4, t6 to t3); each is a correct use of P1. The rules are used at the six times only. I looked for the single wrong step and did not find one.

## Repairs in full
**R1 (step F, wording).** The text says "p: p-r wrong". The fact p-r of step E lies in (p, q, r, z2) and AGREES with a fan at p. The fan at p is excluded by step D: (p, q, r, z3) contains p and would need p-r, but it has q-z3. Correct list: fan at p: excluded by q-z3 (D). Fan at q: excluded by p-z2 (and also by p-r). Fan at r: excluded by q-z3. Fan at z2: excluded by p-r. Fan at z3: excluded by p-z2. The contradiction stands.

**R2 (Consequence, the value of b).** From the rule (start (1, B, 1), B = A + 2R - 1, sums s = B + 2 and s + 1) the members in walk order are: row 1: (X_a, Y_(B+1-a), Z1), a = 1..A; turn (X_A, Y_(B-A), Z2); row 3: (X_a, Y_(B-1-a), Z3), a = A-1 down to 1; turn (X_1, Y_(B-3), Z4); row 5: (X_a, Y_(B-3-a), Z5), a = 1..A; turn (X_A, Y_(B-4-A), Z6); row 7: (X_a, Y_(B-5-a), Z7), a = A-1 down to 1; and so on (PROVED from the rule text; agrees with the builder's function walk() read by eye, and equals the member lists stored in hc_2_4, hc_3_4, twotop_4/5/6 files, EXACT comparison). Hence the six triangles of the claim are members exactly with **b = B - 1 - a = A + 2R - 2 - a**. For R = 4 this is A + 6 - a, as written. For R = 5, 6 the written formula b = A + 6 - a gives triangles that are NOT all members (EXACT: 0 of the lists fit); with b = A + 2R - 2 - a all fit. Positions in the member list: a+2, a+3, 2A+1-a, 2A+3+a, 2A+4+a, 4A+2-a, increasing because a <= A-3 (for A = 4: 3, 4, 8, 12, 13, 17). Renaming p, q, r = X_a, X_(a+2), X_(a+3); y1..y4 = Y_(b-5), Y_(b-4), Y_(b-1), Y_b; z1..z4 = Z1, Z3, Z5, Z7 keeps the cyclic order and gives exactly M1..M6 in this order (PROVED by hand; EXACT for A = 4..8, R = 4..6, every a from 1 to A-3: honey.py).

**R3 (Consequence, exact statement).** What is excluded, PROVED given the theorem for list 1: for every R >= 4 and A >= 4 there is no strictly convex polygon with heights s + theta·d in which the honeycomb members are lower faces at times that increase **in the order of the walk** (or decrease in it: replace theta, d by -theta, -d). More precisely, already the first 3A + 5 members in walk order cannot be realised in that order (the list for a = A-3 ends at member 3A + 5); the first 3A + 4 contain none of these lists (other placings of list 1 among them were not searched), which fits the builder's exact files for A = 4, 5, 6 (READ ONLY for their times and heights). Extra corners do not help (subset claim).
What is NOT excluded: the same triangles as lower faces in another order of time, and families of the same size. The six triangles of list 1 themselves are realised in other orders: with my own exact checker (fractions; convexity of all triples, the 48 strict conditions, order of times read off by me) the earlier files give 134 orders, with their reversals 268; my forcing program finds a contradiction for exactly the other 452 orders and for none of the 268 (EXACT; agrees with the earlier table for all 720). So the sentence "the two-top-turn statement (full R = 4 honeycomb) is FALSE for all A >= 4" is right only if that statement means "in the order of the walk"; it must not be read as "these triangles cannot all occur" or as a bound on the size of a family.
Addition (PROVED by hand, EXACT for A = 4..8, R = 4..6): list 2 also lies in the honeycomb in walk order for every A >= 4, R >= 4, once, at the turn end: (X_(A-1), Y_(B-A+2), Z1), (X_A, Y_(B-A), Z2), (X_(A-3), Y_(B-A+2), Z3), (X_(A-1), Y_(B-A-2), Z5), (X_A, Y_(B-A-4), Z6), (X_(A-3), Y_(B-A-2), Z7); it also ends at member 3A + 5.

## Item 6. List 2, how far I got: all of it
Order p, q, r, y1..y4, z1..z6. I checked by hand in proof_2_0.out: the 16 given facts (each is Rule 2 for the named member and corner; all correct), and every one of the 29 steps. For each five-corner step I wrote the pentagon in cyclic order, listed which fans each known diagonal allows (a known diagonal of the quadrilateral without w allows the fan at w and the fans at the two ends of that diagonal) and intersected:
steps 1-2 fan q; 3-4 fan z2; 5-6 fan y4; 7-8 fan z5; 9-10 fan y2; 11-12 fan p; 13-14 fan q; 15-16 fan q; 17-18 fan y2; 21-23 fan p; 24-26 fan p. Step 27, pentagon (p, q, r, y4, z4) at t3: two fans remain (p and r), and both give (p, q, r, z4) the diagonal p-r, so the step is correct without a case split. Steps 19, 20, 28 ("one change"): q-y4 at t1 and r-z2 at t2 give r-z2 at t3; q-y2 at t4 and r-z5 at t5 give r-z5 at t6; p-r at t3 and q-z4 at t4 give q-z4 at t6; all forward in time, all correct. Step 29, pentagon (p, q, r, y2, z4) at t6: p-y2 allows fans q, p, y2; q-z4 allows y2, q, z4; p-r allows z4, p, r; no fan is in all three. Contradiction: correct. So the theorem for list 2 is PROVED as far as a hand check of a machine-found replay goes; no hand proof in words was written.

## Item 8 and my other programs (all EXACT)
- rules_test.py: lower faces from the definition (all other corners strictly above, 3x3 determinants in fractions), not from W. 8 seeds, 420 polygons: 0 violations of Rules 1, 2, 3 and of the special case; no pentagon had four coplanar lifted corners. Controls: heights s + theta²·d give 101 violations of Rule 1; Rules 2 and 3 stated the wrong way round fail in all 6 048 and 11 700 cases.
- force.py: my own forcing program for Rules 1 to 3 (no solver, no case split). It replays A to F with the named pentagons only: every fan and every diagonal as in the text; in F it prints which fact excludes which fan (this is how R1 shows). Plain forcing: contradiction for list 1 in order 123456 and 654321 and for list 2; no contradiction for each of the six five-member parts of list 1.
- orders_cmp.py, realised_check.py: the 720 orders, see R3.
- honey.py, honey_cmp.py, list2_in_honey.py: the walk from the rule text; member count A·R + ceil(R/2) - 1 and "no two members share two corners" for A = 2..8, R = 1..6; containment of lists 1 and 2 as in R2, R3.

## Not checked
- The machine checks of the reviewed report (sat5.py, core.py, proofcheck.py, z3 results, the core sizes 25 and 32, the search sections 3 to 5): not rerun, as instructed. Its table of 720 orders was only compared with my own results.
- "Known fact of CP-STATEMENT" for Rule 1: I did not read CP-STATEMENT; Rule 1 is proved here directly.
- The exact text of the "two-top-turn statement": I did not find or read it; R3 says what is proved whatever its wording.
- That the honeycomb rule is a legal flip sequence (strips, no diagonal comes back) and its hand proof for all sizes: not checked; only the walk of the central triangle and the member list were used.
- The builder's exact files: only the member lists were compared; times, heights and positions were not rechecked (the 134 realised orders of list 1 in six-break/orders_exact_*.json were rechecked exactly by me).
- No hand proof in words for list 2 and none for the 452 impossible orders (machine forcing only).
- Nothing from outside the workspace was used.

## Files (all in readers/B391/)
REPORT.md; rules_test.py, rules_test.out, control_nonlinear.py, control_wrongrules.py, controls.out; force.py, force.out; orders_cmp.py, orders_cmp.out; realised_check.py, realised_check.out, realised_orders.json; honey.py, honey.out, honey_cmp.py, honey_cmp.out, list2_in_honey.py, list2_in_honey.out.
