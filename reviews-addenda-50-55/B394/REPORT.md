**Equivalence: CONFIRMED by a second program for 5, 6, 7 corners. Hand proof in the report: SKETCH ONLY, but every step is right; it is filled in below to a complete proof. One sentence of the report is too strong and must be reworded (item 5): "no sign rule can be stronger" holds only for rules that follow from the three-term relations.**

# Cold reader B394: the full sign model against the weak rules (job17/om)

Everything ran in the cloud workspace, folder /home/claude/blitz-D-2026-12-26/job17/B394/. Nothing outside it was changed. No web search, no other agents. Nothing here comes from stored memory. My programs were written before I opened the author's; I read job17/om/theorem7.py and r45_to_om.py only afterwards, to compare.

## Table

| item | verdict | what I did |
|---|---|---|
| 1. Dictionary | CORRECT, with one condition that the report states only in a program comment: every quadruple must change inside the window | Derived from determinants (PROVED), then EXACT on 2,135 random real examples, 6 to 9 corners: 528,640 signs, 0 wrong |
| 2. Members are faces | CORRECT | PROVED (plane argument below). EXACT: 111,529 corner triangles of the real examples, 0 differences between "face by signs" and "lower face at some time inside the window" |
| 3a. Computer check | CORRECT | My own encoding with the table of 20 types of B390: no weak solution violates a relation for 5, 6, 7 corners (UNSAT). Controls behave as the report says |
| 3b. Why 7 corners suffice | CORRECT | PROVED, four kinds of 7-sets, listed below |
| 3c. Hand proof | SKETCH ONLY in the report; CORRECT; complete proof below | PROVED, with two finite five-corner facts checked by full enumeration (EXACT) |
| 4. Converse and the LINE rule | CORRECT. LINE is a real extra rule from 7 corners on | EXACT: a sign solution on 7 corners with a cycle of six comparisons, checked without a solver. None on 5 or 6 corners |
| 5. Consequence | CORRECT AFTER REPAIR (rewording below) | Reasoning |
| 6. Stored data | CORRECT | EXACT, own code: all 94 stored files that have "quads" (not only 3): 0 relations violated, all members are faces |

## 1. The dictionary (PROVED, then EXACT)

Rays p_i = (1, x_i, y_i, h0_i, h1_i), u = (0,0,0,1,0), v = (0,0,0,0,1). For a sorted quadruple Q write F_Q(h) = det of the rows (1, x, y, h). My F is minus the F of B390, so my direction is minus his; below "direction" and "state" are his (the report's) convention.

- chi(i,j,k,u,v) = orientation of the corners i, j, k = +.
- Expanding along the last row: chi(Q,v) = minus the state at theta0, chi(Q,u) = the state at theta1.
  - Change time inside the window: chi(Q,u) = chi(Q,v) = direction. This is the report's rule.
  - Change time outside the window: chi(Q,u) = -chi(Q,v) = the constant state. The report's rule is then wrong for that quadruple.
  - So the window matters for these signs. The report takes "window = the whole line", which is allowed: a weak solution has finitely many times.
- Five corners. For a triple A and two more corners a, b, the relation [A a b][A u v] = [A a u][A b v] - [A a v][A b u] gives
  chi(A,a,b) = e_a e_b D_(A+a) D_(A+b) sign(T_(A+b) - T_(A+a)), where e_x is the sign of the permutation that sorts (A,x). The window drops out: the right side equals (theta1 - theta0)(T_b - T_a) times positive factors. For sorted P and its last two corners: chi(P) = D_3 D_4 sign(T_3 - T_4), quadruple x = P without its x-th corner.
- Read backwards, this is the comparison rule used in item 4: T(A+a) < T(A+b) iff chi(A,a,b) e_a e_b chi(A+a,v) chi(A+b,v) = +.

EXACT (item1.py): random convex whole-number polygons, whole-number s and d, exact determinants. 2,135 examples (713 with all changes inside the window, 1,422 with a window that cuts the times at random places). All 528,640 signs agree with the formulas; the five-corner sign was computed from all 20 ordered pairs of quadruples, 2,543,900 values, 0 wrong. Rule M against direct geometry ("all other corners above the plane"): 1,598,627 comparisons, 0 wrong. The author's translation in r45_to_om.py is the same formula as mine (READ ONLY).

## 2. Members are faces (PROVED)

Fix a triangle A. Modulo the span of A the other elements are vectors in a plane: u = (1,0), v = (0,1), and for a corner w with Q = A+w the vector g_w = e_w D_Q (theta0 - T_Q, theta1 - T_Q) (my D). By item 1, every sign chi(A,x,y) is the sign of the 2 x 2 determinant of the two vectors. The face test "no three elements with chi(A,x,y) = chi(A,y,z) = chi(A,z,x)" says: no three of the vectors have 0 inside their triangle, which for finitely many pairwise independent plane vectors means that all lie in one open half plane. So there are lambda, mu > 0 (positive on u and v) with lambda*alpha_w + mu*beta_w > 0 for all w. With t = (lambda*theta0 + mu*theta1)/(lambda + mu), a time strictly inside the window, this reads e_w D_Q (t - T_Q) > 0, which is rule M for the corner w at time t. So: A is a face of the sign model iff A is a lower face at some time strictly inside the window. With the whole line as window nothing is lost.

EXACT: 111,529 corner triangles in the real examples and all corner triangles of the 94 stored solutions: 0 differences.

## 3. The equivalence

### 3a. Second program (EXACT, sat3.py, python-sat)

Variables: one direction per quadruple, one boolean per pair of quadruples for "changes earlier". Weak rules: a total order of all quadruples, and on every five corners the table of 20 types of B390 (every other combination of directions and order is forbidden by a clause). The author's program instead takes his comparison formula with a free sign per five corners, so the two encodings of R5 are independent. Translation as in item 1; then "some relation is violated".

| corners | relations | all times on one line | line only inside each five-set and each star of a triple | line only inside each five-set | no order rule at all |
|---|---|---|---|---|---|
| 5 | 35 | UNSAT | UNSAT | UNSAT (one five-set only) | SAT |
| 6 | 280 | UNSAT (cadical153, glucose4) | UNSAT (cadical153, minisat22) | SAT | SAT |
| 7 | 1,260 | UNSAT (cadical153 70.7 s, cadical195 65.8 s) | UNSAT (cadical153 52.7 s, glucose4 105.1 s) | SAT | SAT |

UNSAT = no weak solution violates a relation. The clauses of the second column are a part of those of the first, so its UNSAT answers carry over to the first. Without the demand "a relation is violated" the system is SAT for 5, 6, 7. Validation of my encoding: the true data of 20 random real examples each for 6 and 7 corners satisfy every clause and violate no relation.

New and sharper than the report: the proof does not need one line for all times. It needs R5 and a line inside each star (the quadruples through one fixed triple). Dropping the stars gives a violation; keeping five-sets and stars gives none.

### 3b. Why 7 corners suffice (PROVED)

A relation has a triple A and four more elements, 7 in all, so 5, 6 or 7 corners. A weak solution restricted to a subset of the corners is a weak solution, and the translation of the restriction is the restriction of the translation. The 7-sets are: 7 corners; 6 corners with u; 6 corners with v; 5 corners with u and v. By the place of u, v the relations are: A three corners (the others: 4 corners, or 3 corners and one of u, v, or 2 corners and u, v); A = two corners and u (others: 4 corners, or 3 corners and v), same with v; A = one corner, u, v (others 4 corners).

### 3c. Complete proof (PROVED; the report's three lines, filled in)

Let a weak solution be given: real T_Q, directions D_Q, R5 on every five corners. Translate with the whole line as window.

Step 0, five corners (EXACT, m5.py, full enumeration of the 3,840 pairs of directions and order). The five-corner sign comes out the same from all 20 ordered pairs of quadruples exactly for the 20 types of the R5 table. These 20 types translate into 20 different sign vectors on 5 corners + u + v, and these are exactly the 20 solutions of all 35 relations with chi(Q,u) = chi(Q,v). So R5 is the exact condition for five corners, as the report says. (All sign solutions on 5 corners + u + v: 120; they are exactly the translations of the 20 types with every position of the window.)

Step 1, A = three corners. The plane vectors of item 2 (u, v and one g_w per other corner) have chi(A,x,y) as determinant signs: for u, v by the dictionary, for two corners by the formula for chi(A,a,b), which by step 0 is the same sign whichever pair of quadruples is used. For real plane vectors det(x1,x2)det(x3,x4) - det(x1,x3)det(x2,x4) + det(x1,x4)det(x2,x3) = 0, and no determinant is 0 (R5 makes the times in a five-set different). So every relation with this A holds. This covers all relations of a set of 7 corners.

Step 2, A = one corner with u and v. All six signs are polygon signs, which are signs of real 3 x 3 determinants. The relation holds.

Step 3, 6 corners with u (same for v). Lemma: on 7 elements, the 20 relations whose triple A avoids a fixed element z imply the other 15. Reason: pass to the dual, a sign for every pair of the 7 elements; relations with z outside A become the relations on four elements including z. Turn the elements so that all pairs with z are +; the other pairs form a tournament, and a relation through z says exactly that three elements are not cyclic. A tournament without cyclic triples is a line, a line is given by real plane vectors, and real vectors satisfy all relations. EXACT as well (dual7.py): for each of the 7 choices of z, "the 20 hold and one of the 15 fails" is UNSAT. With z = u the 20 relations have A among the corners and hold by step 1. So the relations with A = two corners and u, others four corners, hold.

Step 4, 5 corners with u and v: step 0. (By hand: the relations with A = {i, j, u} and the others {a, b, c, v} involve directions only, and the 10 of them together say "the five directions change sign at most once along 0..4"; EXACT in m5.py: exactly the 10 such direction vectors pass.)

All four kinds of 7-sets are covered. Members are faces by item 2. End of proof.

Converse (PROVED with step 0). A sign solution with chi(Q,u) = chi(Q,v) for all Q gives directions and, by the comparison rule, an order for every two quadruples with three common corners. On every five corners it is one of the 20 types (step 0: 20 of 20; in general 120 of 120 with direction := -chi(Q,v) in my convention). In every star the comparisons form a line (the plane vectors of item 2 exist for every sign solution, because a rank 2 sign vector is always given by real vectors). If the comparisons have no cycle, extend them to one order and choose real times: a weak solution with the same faces. That is exactly where LINE is needed.

## 4. The LINE rule is not implied by the sign model (EXACT)

- 5 and 6 corners: no sign solution has a cycle of comparisons (cyc.py, UNSAT; 6 corners with cadical153, glucose4, minisat22; with and without "all changes inside the window"). Stated from memory of the literature, READ ONLY, not checked here: every sign vector of rank 3 on at most 8 elements comes from real vectors (Goodman and Pollack); by duality every sign solution on 6 corners + u + v is real. Real vectors with the polygon signs can be brought to the form "convex polygon with two heights" by positive scaling and a linear map (the corners modulo u, v have all orientations +, so they lie in convex position in cyclic order), hence they have real times. If that is right, on at most 6 corners the weak rules are complete: every weak solution is a real configuration on some convex polygon.
- 7 corners: a sign solution with a cycle exists. Example in cycle_m7_inside_L0.json: all 1,260 relations hold, polygon signs +, chi(Q,u) = chi(Q,v) for all 35 quadruples, R5 holds on all 21 five-sets, every star is a line, and
  (0,1,2,3) before (0,1,2,5) before (0,2,5,6) before (2,3,5,6) before (2,3,4,5) before (0,2,3,4) before (0,1,2,3).
  Checked by verify_cycle.py, which uses no solver. All six quadruples contain corner 2. Three more examples pass the same check: cycle_m7_inside_L6.json and cycle_m7_inside.json (all six quadruples through corner 0), and cycle_m7_general.json (25 of the 35 quadruples do not change inside the window; the cycle is then along the half circle of the height functions lambda*h0 + mu*h1, which is the line of time cut open at another place). Such a sign solution cannot come from real vectors.
- Shortest cycle on 7 corners: 6. Closed chains of 3, 4, 5 comparisons: UNSAT (cadical153 only: 0.6 s, 11.9 s, 85.3 s). Length 3 is impossible for any number of corners (PROVED: three quadruples that pairwise share three corners lie in one five-set or in one star, and both are lines).
- So the smallest example has 7 corners. I searched 5, 6, 7 corners; 8 and more were not run (not needed).

Consequence for the report's wording: "the full sign model says nothing more than R4 + R5 with one line of time" is right, and from 7 corners on the sign model alone says strictly less. The report's "a sign solution can in principle break it" is now a fact with an example. Whether LINE ever removes a family of triangles (not only a solution) I did not test; the report's tables say it did not on the packings tried (READ ONLY).

## 5. What the consequence does and does not say

Shown: if the weak rules allow a family, the translation is a sign solution with the same faces. Therefore any rule that holds in every sign solution of this kind (every consequence of the three-term relations, the polygon signs and the face test, on any number of corners) also holds in the translation and cannot exclude the family. The same is true if LINE is added to the sign model.

Not shown: that a weak solution comes from real heights. Real configurations obey conditions that do not follow from the three-term relations; sign vectors that satisfy all relations and come from no real vectors exist. LINE is itself such a condition: it is stated in signs only, holds for all real configurations, and fails in the 7-corner example above. So the report's sentences "no sign rule on six, seven or more corners can be stronger" and "anything that forbids 17 must use sizes, not signs" are too strong as written. If the 17 on 11 corners had no real heights for any polygon, that fact would itself be a rule about signs on 11 corners; it would just not be a consequence of the three-term relations and LINE.

Repair, in full: "Every solution of the weak rules is a solution of the full sign model with the same faces. So no rule that follows from the three-term relations (with or without the LINE rule), on any number of corners, excludes a family that the weak rules allow. A proof that 17 is impossible must use a property of real configurations that is not a consequence of these relations. On at most 6 corners no such property exists if the classical theorem quoted in item 4 is right. From 7 corners on the three-term relations alone are not complete (LINE is missing). Whether the relations together with LINE, that is the weak rules, are complete from 7 corners on is not known here."

## 6. Stored solutions (EXACT, item6.py, own code)

Stored direction 1 = direction + of B390 (the other reading makes every member condition wrong: 91 of 91, 72 of 72, 136 of 136). Asked for 3 files, I ran all 94 files in step5/r5-class that have "quads", "family" and "times" (the report says 92): 31 with 13 on 10 corners, 53 with 12 on 9, 3 with 17 on 11, one with 20 on 12, and six others (7 on 7, 8 on 8, 10 and 11 on 9, 10 and 12 on 12). For every file: 0 five-sets against R5 (my criterion of step 0), 0 relations violated (11,550 for 9 corners, 27,720 for 10, 60,060 for 11), 0 members that are not faces, 0 corner triangles where "face by signs" differs from rule M, no two members with a common edge. Lines in item6_all.out.

Remark: the stored times are not all different (for example 77 values for 210 quadruples in fam_m10_k13_s1_n0), and some member times equal a quadruple time. No two quadruples with three common corners have equal times, and those are the only comparisons the rules use, so this is harmless.

## Numbers

- Real examples: 2,135 (6 to 9 corners), 528,640 signs, 2,543,900 five-corner values, 111,529 triangles, 1,598,627 tests of rule M; 0 wrong everywhere. Direct geometry for rule M and the faces was used in every fourth example, rule M itself in the others.
- Five corners: 3,840 combinations, 20 pass; 2,048 sign vectors on 5 corners + u + v, 120 solutions, 20 with equal u and v signs.
- 7 corners: 5,692 variables, 139,820 clauses in my encoding, 1,260 relations.

## Not checked, and limits

- UNSAT answers rest on the solvers: for 7 corners two versions of CaDiCaL and glucose4 on my encoding (the author's runs with CaDiCaL, Kissat and z3 are READ ONLY). The hand proof above does not need them; it needs only the two small enumerations (m5.py, dual7.py). The "no closed chain of 4 or 5 comparisons on 7 corners" answers have one solver only.
- The theorem on at most 8 elements in rank 3 is quoted from memory and was not verified.
- I did not test whether LINE removes any family, did not look at 8 or more corners for cycles, and did not check the report's items 1 and 3 (the 17 itself, the size test), which were not my task.
- A first run of item1.py (150 examples) used rule M with the sign of B390's F on my F and reported 80,742 false alarms; that was my convention error, fixed before the runs counted above. Its dictionary part (39,158 signs, 0 wrong) is not included in the totals.
- The real-example runs were cut by a time limit of 175 s each; the totals are the last printed progress lines.

## Files (all in /home/claude/blitz-D-2026-12-26/job17/B394/)

- lib.py: determinants, dictionary (translate, five_sign), relation test, face test, rule M.
- item1.py, item1_seed2/3/4/5/6.out: items 1 and 2 on real examples.
- sat3.py; sat3_m5_m6.out, sat3_m7_line.out, sat3_m7_local.out, sat3_m7_line_cadical195.out, sat3_m7_local_glucose4.out, sat3_m7_controls.out, sat3_real.out: item 3a.
- m5.py, m5.out: five corners, full enumeration. dual7.py, dual7.out: the lemma of step 3.
- cyc.py; cyc_m5_m6.out, cyc_m7_inside.out, cyc_m7_general.out, cyc_m7_len.out, cyc_m7_inside_glucose.out; cycle_m7_inside_L0.json, cycle_m7_inside_L6.json, cycle_m7_inside.json, cycle_m7_general.json (sign solutions with a cycle); verify_cycle.py, verify_cycle.out.
- item6.py, item6.out (4 files), item6_all.out (94 files), files_with_quads.txt.

Time used: about 20 of the 40 minutes (start 21:59, report 22:19 by the workspace clock).
