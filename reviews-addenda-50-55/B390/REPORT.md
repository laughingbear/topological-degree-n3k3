CONFIRMED UNSAT by a second, separately written program (cold reader B390): the six-member system "R4 + R5 + (M), t1 < ... < t6" on 11 corners has no solution; with R4 alone it has one. Beyond that I have a short chain, re-derived by hand, that proves the 11-corner statement without a solver (given rule R5 and rule M).

Everything ran in the cloud workspace, in /home/claude/blitz-D-2026-12-26/readers/B390/ only. No web, no other agents. I wrote my rules and my own result into NOTES.md at 20:34 and opened step5/six-decide only at 20:51, after all own results were in NOTES.md. Status words: PROVED (derived by me), EXACT (my own program), READ ONLY.

## Table of checks

| # | check | result | numbers | status |
|---|---|---|---|---|
| 1 | SIX11, R4 + R5 + M, listed order of time | **unsat** | two forms of R5 (20-type table: 5.1 s; compact form: 2.4 s), z3 5.5.0 | EXACT |
| 1 | SIX11, R4 + M only | sat | 0.1 s | EXACT |
| 1 | general position may be assumed | yes | argument below | PROVED |
| 2(i) | R5 table against exact random examples | 0 violations | 6000 whole-number pentagons + all five-sets of 60 polygons (n = 6..12): 18120 five-sets; all 20 types seen, rarest 574 times | EXACT |
| 2(i) | rule M against a direct test with planes | 0 disagreements | 21412 (triangle, time) pairs; every time gave exactly n - 2 lower faces | EXACT |
| 2(ii) | realisable lists must be SAT | 24 of 24 sat | n = 9..12, six true lower faces at six true times, z3 with free variables | EXACT |
| 2(ii) | hc_3_4.json (20 corners, 13 members) | rules hold, system SAT | members are lower faces (planes); 1 quadruple has F(d) = 0, so 16 five-sets are degenerate; the other 15488: 0 violations; 221 member conditions: 0 violated. After moving d by 1e-9 (exact): all 15504 five-sets 0 violations, members still lower faces; these true values plugged into my z3 system: sat | EXACT |
| 2(ii) | twotop_4_first16.json (22 corners, 16 members) | rules hold, system SAT | corners are listed clockwise (I reversed the numbering); 26334 five-sets: 0 violations; member conditions: 0 violated; this is an explicit model of my system. True values plugged into my z3 system: sat | EXACT |
| 3 | minimal core, SIX11 | 9 five-sets + 14 member conditions | no single one can be dropped; needs only t1<t2<t3<t4, t4<t5, t4<t6 | EXACT |
| 3 | chain in words | 8 steps, complete | each step checked by z3 (chain.py) and by me by hand | PROVED (given R5, M) |
| 4 | SIX13, R4 + R5 + M | **unsat** | table form 35.9 s, compact form 97.5 s; R4 only: sat | EXACT |
| 5 | every member needed | yes | leaving out any one of the six: sat (6 runs) | EXACT |
| 5 | all 720 orders of the six times | **268 sat, 452 unsat** | 360 orders run (one of each reversed pair, compact form; 3 timeouts at 30 s re-run with the table form: sat), the other 360 by time reversal; reversal tested directly on 4 pairs: equal | EXACT |
| 6 | comparison with the first author | same rules, same verdicts | 20 types identical (3840 of 3840 combinations agree); member rule identical (1460 pairs); 10 of 10 inputs same sat/unsat | EXACT + READ ONLY |

## Rules as I derived them
Corners 0..n-1 counterclockwise. Four corners i<j<k<l: F > 0 means diagonal jl is the lower edge ("state +"), F < 0 means ik ("state -"). Reason: O(jkl) z_i + O(ijl) z_k = O(ikl) z_j + O(ijk) z_l with equal total weight is the crossing point of the two diagonals, and F > 0 says the lifted segment ik passes above the lifted segment jl there. Direction + means F(d) > 0: state - before the change time T, state + after it.

**(M)** Triangle T, other corner v, Q = T with v, sorted. T is a lower face of the four lifted points iff the lower diagonal is the one that does not end at v: v at place 1 or 3 of Q needs state +, v at place 2 or 4 needs state -.

**(R5)** Five corners w0<w1<w2<w3<w4; quadruple x = the five without w_x; D_x its direction, T_x its change time. The 20 types (PROVED, then EXACT):

| directions D_0..D_4 | order of the change times, forward | backward |
|---|---|---|
| +++++ or ----- | 0 1 2 3 4 | 4 3 2 1 0 |
| -++++ or +---- | 1 2 3 4 0 | 0 4 3 2 1 |
| --+++ or ++--- | 2 3 4 0 1 | 1 0 4 3 2 |
| ---++ or +++-- | 3 4 0 1 2 | 2 1 0 4 3 |
| ----+ or ++++- | 4 0 1 2 3 | 3 2 1 0 4 |

In words: the directions change sign at most once along 0..4 (a front group P, a back group S). Forward: S in rising order, then P in rising order. Backward: P in falling order, then S in falling order. A consequence used below, the **static rule**: at every time the five states have at most one sign change along 0..4.
Proof sketch (mine): the affine dependencies of five points form a plane; heights modulo affine functions are its dual; F_x is the dependency that vanishes at w_x. From the sign patterns of F_0..F_4 in three pairs of coordinates, the vectors F_4, F_3, F_2, F_1, F_0 lie in this angular order inside an open half-plane. A straight path s + theta d that misses 0 turns by half a turn in one sense, so it meets the five lines in cyclic order 0,1,2,3,4 or 4,3,2,1,0 from any starting point, and the sign vector of a point has at most one sign change. That gives 2 x 5 x 2 = 20.

**General position (PROVED).** For fixed corners and fixed t1<..<t6 the six member conditions are finitely many strict linear inequalities in (s, d), an open set. Inside it one can avoid the finitely many sets F_Q(d) = 0 (a non-zero linear form), T_Q = T_Q' (the polynomial F_Q(s)F_Q'(d) - F_Q'(s)F_Q(d), not identically 0 because F_Q, F_Q' have different supports) and T_Q = t_k (a non-zero linear form). So every quadruple may be taken to change exactly once, with all change times different from each other and from the t_k. Different change times inside a five-set also mean the path misses 0 there.

## The core
Five-sets (9): {p,q,r,y2,y4}, {p,q,r,y4,z1}, {p,q,y2,y4,z3}, {p,q,y2,z3,z4}, {p,q,y4,z1,z2}, {p,q,y4,z2,z3}, {q,r,y1,y2,z3}, {q,r,y2,y4,z3}, {q,r,y3,y4,z1}.
Member conditions (14), "corner above member": member 1: p, r. Member 2: q, y4. Member 3: q, z1, z3. Member 4: p, r, y4. Member 5: q, y2. Member 6: q, z3.
Times: only t1<t2<t3<t4, t4<t5, t4<t6. The order of t5 and t6 is not used.

## The chain (PROVED by hand from R5 and M; every step also confirmed by z3)
T(abcd) = change time of the four corners a, b, c, d. Member conditions, from (M):
m1 = (q,y4,z1) at t1: (p,q,y4,z1) is +, (q,r,y4,z1) is -. m2 = (r,y3,z1) at t2: (q,r,y3,z1) is +, (r,y3,y4,z1) is +. m3 = (p,y4,z2) at t3: (p,q,y4,z2) is -, (p,y4,z1,z2) is +, (p,y4,z2,z3) is -. m4 = (q,y2,z3) at t4: (p,q,y2,z3) is +, (q,r,y2,z3) is -, (q,y2,y4,z3) is +. m5 = (r,y1,z3) at t5: (q,r,y1,z3) is +, (r,y1,y2,z3) is +. m6 = (p,y2,z4) at t6: (p,q,y2,z4) is -, (p,y2,z3,z4) is +.

1. Five-set p,q,y2,z3,z4 at t6: the quadruple without q is +, the one without z3 is - (m6). Static rule: the one without z4, (p,q,y2,z3), is - at t6. It is + at t4 (m4). So **(p,q,y2,z3) has direction - and t4 < T(pqy2z3) < t6**.
2. Five-set p,q,y4,z1,z2 at t3: without q is +, without z1 is - (m3), so (p,q,y4,z1) is - at t3. It is + at t1 (m1). So **(p,q,y4,z1) has direction - and t1 < T(pqy4z1) < t3**.
3. Five-set q,r,y1,y2,z3 at t5: without q and without y2 are both + (m5), so the one between, (q,r,y2,z3), is + at t5. It is - at t4 (m4). So **(q,r,y2,z3) has direction + and t4 < T(qry2z3) < t5**.
4. Five-set q,r,y3,y4,z1 at t2: without q and without y4 are both + (m2), so (q,r,y4,z1) is + at t2. It is - at t1 (m1). So **(q,r,y4,z1) has direction + and t1 < T(qry4z1) < t2**.
5. Five-set p,q,r,y4,z1: quadruple 0 = (q,r,y4,z1) has direction + (step 4), quadruple 2 = (p,q,y4,z1) has direction - (step 2). So the directions are (+,?,-,-,-); quadruple 4 = (p,q,r,y4) has direction -. Forward order puts it before quadruple 0, so before t2; backward order puts it before quadruple 2, so before t3. Either way **(p,q,r,y4) has direction - and T(pqry4) < t3**.
6. Five-set p,q,y4,z2,z3 at t3: without q and without z3 are both - (m3), so (p,q,y4,z3) is - at t3. Five-set p,q,y2,y4,z3 at t4: quadruples 0 = (q,y2,y4,z3) and 3 = (p,q,y2,z3) are + (m4), so quadruple 2 = (p,q,y4,z3) is + at t4. So it has direction + and changes between t3 and t4. Quadruple 3 has direction - (step 1), so the directions are (+,+,+,-,-). Forward order would put quadruple 3 before quadruple 2, but quadruple 2 changes before t4 and quadruple 3 after t4. So the order is backward: 2, 1, 0, 4, 3. Hence **(p,q,y2,y4) has direction -, t3 < T(pqy2y4), and T(qy2y4z3) < T(pqy2y4)**.
7. Five-set p,q,r,y2,y4: quadruples 2 = (p,q,y2,y4) and 3 = (p,q,r,y4) both have direction -, and quadruple 3 changes first (before t3, step 5; quadruple 2 after t3, step 6). Neighbours with equal direction in falling order: the order is backward. The four possible rows of the table give for quadruple 0 = (q,r,y2,y4): **either (A) direction - and T(qry2y4) > T(pqy2y4), or (B) direction + and T(qry2y4) < T(pqry4) < t3**.
8. Five-set q,r,y2,y4,z3: quadruple 1 = (q,y2,y4,z3) must be + at t4 (m4); quadruple 3 = (q,r,y2,z3) has direction + and changes after t4 (step 3); quadruple 4 = (q,r,y2,y4).
 Case (B): quadruples 3 and 4 both +, quadruple 4 first: backward order. Rows +++++ and -++++: quadruple 1 has direction + and changes after quadruple 3, so after t4: it is - at t4. Rows --+++ and ---++: quadruple 1 has direction - and changes before quadruple 4, so before t4: it is - at t4. Against m4 in all four rows.
 Case (A): the row is ++++-. Quadruple 1 has direction + and is + at t4, so it changes before t4. Backward order (3,2,1,0,4) would put quadruple 3 before it, so before t4: against step 3. Forward order (4,0,1,2,3) puts quadruple 4 before quadruple 1: T(qry2y4) < T(qy2y4z3); but (A) and step 6 give T(qry2y4) > T(pqy2y4) > T(qy2y4z3). Contradiction. End.

The chain uses exactly the 9 five-sets and the 14 member conditions of the core.

## What this proves and what it does not
- Proves: for every strictly convex 11-gon with corners in the cyclic order p,q,r,y1..y4,z1..z4 and all real s, d, the six triangles cannot be lower faces at times t1<t2<t3<t4 with t5, t6 both after t4 (so in the listed order and with members 5, 6 swapped). It rests on R5 and M as stated above. The chain makes the 11-corner statement independent of z3.
- The 13-corner list: unsat by my program in two forms. No core, no chain (a core search for it did not finish in the time).
- Other orders of time: all 720 decided under R4 + R5 + M: 268 satisfiable, 452 not (lists in orders_summary.out). My chain explains 4 of the 452 (123456, 123465 and their reverses); the other 448 are z3 verdicts only. Seen in the table (EXACT, not proved): no three members in a fixed order of time are enough to forbid an order, but 16 four-member patterns never occur in a satisfiable order: 1542, 2415, 2451, 5142, 1624, 4261, 1534, 4351, 1643, 3416, 3461, 6143, 4265, 5624, 4356, 6534 (members in order of time). An order is satisfiable iff its reverse is (the system is unchanged by theta -> -theta, PROVED). "Sat" under R4 + R5 does not mean real heights exist; it only means these rules do not forbid it.
- It says nothing about other member lists, or about heights that are not of the form s + theta d.

## Comparison with the first author (after my result was written)
- R5: the first author uses "one sign eps with sgn(D_i) sgn(D_j) sgn(T_j - T_i) = eps for all i < j". Enumerated against my table: it accepts exactly the same 20 of 3840 combinations.
- M and the sign of F: identical.
- Same inputs, both programs: SIX11 unsat/unsat; SIX11 without member 3 sat/sat; eight other orders of time: same verdict each (4 unsat, 4 sat); SIX13 unsat in both (their six.out, my solve13.out).
- I read their rules.py, six.py, six.out and the REPORT.md version of 20:46 (READ ONLY; their REPORT.md was changed again at 20:52:10, not by me, and I did not read the newer version). I imported their rules.py without writing anything into their folder.
- Differences: none in rules or verdicts. Their smallest core has 11 five-sets and 14 member conditions; mine has 9 and 14. Their report says the last part of the argument "is NOT written in words" and "needs a case split"; my steps 5 to 8 write it out (two-way case split in step 7). Their steps A, B, C are my steps 4, 3, 1.

## What I did not check
- z3's verdict for SIX13 and for the orders is not backed by a chain or a certificate.
- R5: my proof of the angular order is a sketch from sign patterns plus the exact test; I did not read the first author's Lemma 4.
- The chain has had no reader other than me; no Lean check.
- The two exact files: z3 with free variables was not obtained (hc_3_4, 20 corners: did not finish in my time limit; twotop_4_first16: not run). I used the true values instead: checked against my table directly and plugged into my z3 system (sat, sat).
- The 24 random realisable lists are a weak test (random faces, some lists repeat a triangle); the two files and the 18120 five-sets are the strong ones.
- No core or chain for SIX13; no test of other lists.

## Files (all in readers/B390/)
NOTES.md; lib.py (rules, 20 types); validate.py/.out; solve.py, solve11.out, solve13.out; sat_checks.py/.out, sat_files2.py/.out, sat_files3.py, sat_files3_hc.out, sat_files3_tt.out; core.py, core11_0.out, core_SIX11_0.json; lemma.py, lemma_0.out; chain.py, chain_0.out (the machine chain); dropone.py/.out; orders.py, orders2.py, orders3.py, orders_summary.py, orders_summary.out, orders_pairs.out, reversal_test.out, orders*.json; compare.py/.out; prover.py, prover_0.out (a first attempt: 655-leaf case tree, not used); lazycore.py, lazy13.out, core13_0.out (SIX13 core attempts, unfinished).
