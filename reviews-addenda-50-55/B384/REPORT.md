# B384, cold reader: review of step5/s3-prove/REPORT.md, sections 1, 2, 3 (2026-12-25)

Folder: /home/claude/blitz-D-2026-12-26/readers/B384/ . Status words: PROVED (I derived it again by hand), EXACT (my own program, fractions; z3 with rational arithmetic only proposes, every answer "yes" is re-checked with fractions), READ ONLY.

**Result in one line.** All four claims hold. I found no error in a result. There are three small repairs to the written proofs (one in step (c), one in step (d), one in section 3) and two notes on the files; none changes a statement.

## Table

| claim | verdict | what I did |
|---|---|---|
| 1(a) reformulation by y_1, y_2, y_3 and by d_12 + d_23 + d_31 = 0 | CORRECT. PROVED | Derived both directions again. All six ordered pairs are covered by the three cyclic pairs. No general position is needed; only that the triangles are non-degenerate. |
| 1(b) transposition theorem | CORRECT. PROVED (Motzkin's theorem itself taken as known) | Form used: "A x > 0 (at least one row), C x = 0 has no solution iff there are u >= 0, u not 0, and free w with u·A + w·C = 0". Strict rows: one per non-shared corner per pair (at least 4 per pair, so the strict block is never empty). Equations: one per shared corner per pair, and the four of "sum = 0". No non-strict rows. Written out per pair it gives exactly: phi = (non-negative on corners of t_j not in t_i) - (non-negative on corners of t_i not in t_j) + (free)·(shared corner), same phi for the three pairs, some non-shared corner positive. |
| 1(c) trivial writings | CORRECT AFTER REPAIR (small; Repair 1) | phi = 0: derived again (first coordinates give a = b; then p = q is a common point, so the shared corner; unique barycentric coordinates give all non-shared weights 0). The sentence "then the next pair gives ..." is right only for mu > 0; for mu < 0 the previous pair must be used. |
| 1(d) geometric reading | CORRECT AFTER REPAIR (wording only; Repair 2) | Derived again: phi_0 > 0, phi_0 < 0 (the cycle in the other direction), phi_0 = 0 (direction; never trivial), viewpoint on a triangle (forces a corner common to all three, so phi is trivial), converse z^ = (p^ - s·q^)/(1 - s). The remark "viewpoints on a triangle never give a cycle except a corner common to all three" is correct and was also tested (below). |
| Theorem 1 as stated | CORRECT. PROVED + EXACT | 8890 triples, 7 kinds: "heights" and "cycle" never both, never neither. See Tests. |
| By-products (two triangles never conflict; W + R·c^ = W) | CORRECT. PROVED | Same computation. |
| 2, general statement (k triangles: heights iff no balanced system of views; for k = 3 it is a cycle) | CORRECT. PROVED | Motzkin on the system in y_1..y_k; the coefficient of y_j gives the balance at j. The easy direction (a balanced system forbids heights) I proved directly by a telescoping sum, without Motzkin. For k = 3 the two balance equations give phi_12 = phi_23 = phi_31. |
| 2, the four triangles | CORRECT. EXACT, and the two "no" claims PROVED by certificates checked in fractions | Pairwise disjoint: two independent exact tests. Every three have common heights: heights found and checked in fractions. All four have none: a balanced system of views found and checked in fractions (a proof by the easy direction). No cycle of length 3 or 4 from any viewpoint: certificates (see below); the check is complete. |
| 3, Rule R1: three identities, signs | CORRECT. PROVED + EXACT | Each identity derived coordinate by coordinate; each sign derived (a > 0, b_1, b_2 > 0, g, c > 0, al > 0, x' > 0). Fractions: all R1 triples for 19 pairs (m, M), m up to 16. z3: every R1 triple is a bad triple for m = 4..8, 10. |
| 3, "by Fact 1 no common heights" at the T3 coordinates | CORRECT AFTER REPAIR (a remark is missing; Repair 3) | The A rays are at infinity, Theorem 1 is written for finite points. The direction used holds for any vectors of R^4; I proved it directly for these three members. |
| 3, Theorem 2 (at most 3m - 4) | CORRECT. PROVED + EXACT | Counting argument checked: end members, "leftmost in its row", rows k = 1 and k = m, even and odd m. Compared with my own exact maxima 7, 10, 12, 16, 18, 24 (m = 4, 5, 6, 7, 8, 10). |
| 3, numbers quoted (R1 is 2, 8, 28, 69, 156, 560 of 2, 12, 44, 123, 293, 1211 bad triples; largest R1-free set 7, 10, 13, 16, 19; column A_0 has common heights) | CORRECT. EXACT | Recomputed, all equal. Largest R1-free set also 22, 25 for m = 9, 10 (= 3m - 5). Column through A_0: common heights for m = 4..10, 12 (M = 0) and (6, 4). |

## Step by step (PROVED)

(a) Given heights h and y_j: at a corner x of t_j, y_j(x) = h(x) and y_i(x) <= h(x) with equality iff x is a corner of t_i. Conversely put h(x) = y_j(x) for x a corner of t_j; this is well defined at shared corners, and every corner belongs to some t_j, so y_i < h at all corners not in t_i. With d_ij = y_j - y_i the conditions for the ordered pairs (i, j) and (j, i) are "d_ij > 0 at corners of t_j not in t_i, < 0 at corners of t_i not in t_j, = 0 at the shared corner". From d with sum 0: y_1 = 0, y_2 = d_12, y_3 = -d_31 has y_3 - y_2 = d_23.

(b) Unknown (d_12, d_23, d_31), 12 numbers. With multiplier -phi on "sum = 0", the coefficient of d_ij in the combination is (sum of u_x·x^ over corners of t_j not in t_i) - (sum of u'_x·x^ over corners of t_i not in t_j) + w·c^ - phi = 0. The free multiplier w sits only at the shared corner of that pair; a corner common to all three is the shared corner of each pair and gets three independent free multipliers. Correct.

(c) and (d): see repairs; the rest as in the report.

General statement (section 2). System in y_1..y_k: for each ordered pair (i, j), (y_j - y_i)(x^) > 0 at corners x of t_j not in t_i, = 0 at shared corners. Motzkin: no solution iff multipliers exist; collect for each unordered pair phi_ij = (non-negative on t_j) - (non-negative on t_i) + (free)·(shared corner), phi_ji = -phi_ij; the coefficient of y_j is the sum over i of phi_ij, which must be 0. Easy direction without Motzkin: the sum over pairs i < j of (y_j - y_i)(phi_ij) equals the sum over j of y_j(sum over i of phi_ij) = 0, but each term is >= 0 and one is > 0.

Rule R1. With A_i = (0,0,1,q^(2i)), B_j = (1,-(M+j),0,q^(2j-1)), C_k = (1,M+k,q^(2k),0) and phi = C_(k_2) - a·A_(i') = (1, M+k_2, q^(2k_2) - a, -a·q^(2i')):
- second writing x·A_i + b_1·B_(j_1) - b_2·B_(j_2): coordinate 0 gives b_1 = 1 + b_2; coordinate 1 gives b_2·(j_2 - j_1) = 2M + k_2 + j_1; coordinate 2 gives x = q^(2k_2) - a; coordinate 3 gives a·(q^(2i) - q^(2i')) = q^(2j_2)(1 - b_2/q) + b_1·q^(2j_1 - 1). As in the report.
- third writing al·A_(i') + g·C_k - x'·A_i - c·C_(k_1): coordinate 0, g - c = 1; coordinate 1, g·k - c·k_1 = k_2; coordinate 3, x' = (al + a)·rho; coordinate 2, al·(1 - rho) = q^(2k_2) - a(1 - rho) - g·q^(2k) + c·q^(2k_1). As in the report.
- signs: j_2 - j_1 = k_2 - k_1 >= 2 and k_2, j_1 <= m give 1 < b_2 <= M + m = q/4, so a > 0. a(1 - rho) = q^(2k_2)(1 - b_2/q) + b_1·q^(2k_1 - 1), so al·(1 - rho) = b_2·q^(2k_2 - 1) + c·q^(2k_1) - g·q^(2k) - b_1·q^(2k_1 - 1) > (q^(2k_2 - 1) - q^(2k_1 - 1)) - q^(2k_1 - 1) - (m - 1)·q^(2k_2 - 2) > 0, because k <= k_2 - 1, k_1 <= k_2 - 2, g <= m - 1 and q > m. The report's reasons are the right ones.
- the corners carry the right signs: C_(k_2) is in Q and not in T, A_(i') in T and not in Q; B_(j_1) in P not Q, B_(j_2) in Q not P, A_i shared by P and Q (free sign allowed); A_(i'), C_k in T not P, A_i, C_(k_1) in P not T. T and P may share B_(j_1); it has coefficient 0 in the third writing, which is allowed. No corner is common to all three.

Theorem 2, counting. Members are the pairs (i, k), i even, 1 <= k <= m, 1 <= i + k <= m; column i has m - |i| members. Even m: m - 1 columns, each with at least 2 members; odd m: m columns, the two outer ones (i = -(m-1), m-1) with 1 member. So at most 2(m - 1) end members in both cases. A member of S that is no end member has members of S above and below it in its column, so by R1 nothing of S lies to its left in its row: it is THE leftmost member of S in its row, hence at most one per row. In row k = 1 a member (i, 1) has i >= 0 and its column runs from k = 1 upward; in row k = m a member has i <= 0 and its column ends at k = m: both are end members. Total at most (m - 2) + 2(m - 1) = 3m - 4. Correct.

## Tests (EXACT; programs lib.py, t1.py, t1deg.py, t1nl.py, four.py, r1.py, a0.py in my folder; written before I opened the author's programs)

**Theorem 1 (t1.py).** For each triple: integer coordinates; "any two meet in nothing or in one common corner" tested exactly; "common heights" straight from the definition (heights on the corners, three affine functions; the heights found are re-checked in fractions); "cycle" as one viewpoint (a point off all three triangles, or a direction) and three rays, both directions of the cycle; every cycle found is re-checked in fractions as a picture (the points p, q lie in their triangles by an independent test, p = z + lam·(q - z) with 0 < lam < 1, or p = q + s·v with s > 0, and z lies on no triangle).

| kind | triples | with heights | with cycle | both | neither |
|---|---|---|---|---|---|
| disjoint (coordinates up to 3, 2, 1) | 1730 | 1646 | 84 | 0 | 0 |
| one shared corner (3, 2) | 1400 | 1354 | 46 | 0 | 0 |
| two shared corners, path (3, 2) | 1400 | 1372 | 28 | 0 | 0 |
| abx, bcy, caz, random (3, 2) | 1400 | 1388 | 12 | 0 | 0 |
| abx, bcy, caz, twisted prisms (my own family) | 630 | 426 | 204 | 0 | 0 |
| corner common to all three, random (3, 2, 1) | 1700 | 1699 | 1 | 0 | 0 |
| corner common to all three, pinwheels (my own family) | 630 | 216 | 414 | 0 | 0 |
| total | 8890 | 8101 | 789 | 0 | 0 |

More tests of the fine print:
- *Viewpoints on a triangle* (same 8890 triples, both directions): a point that lies on one of the triangles and is not a corner common to all three never sees a cycle, even with the closed definition (p = z allowed). 0 cases.
- *Are the clauses "points in the planes included" and "points at infinity included" needed?* Yes (t1deg.py, 1250 more triples with coordinates -1, 0, 1; Theorem 1 held in all). Of 33 triples with a cycle, 22 have NO finite viewpoint off the three planes, and 5 of these are seen in a cycle only from directions at infinity. Example for the last kind: (-1,-1,0)(-1,1,1)(1,0,1); (-1,-1,0)(1,-1,0)(-1,0,0); (1,-1,0)(1,0,0)(1,-1,1): no common heights, cycle seen only from infinity. So the statement would be false without these clauses; the report has them.
- *The cycle condition without any rewriting* (t1nl.py): viewpoint, three pairs of points and three numbers lam as unknowns of a non-linear system, solved by z3's exact real arithmetic, against the linear form: 1680 questions (60 triples of each of the 7 kinds, 2 directions, finite and infinite): 1640 agree, 0 disagree, 40 with no answer within 8 seconds.

**Section 2 (four.py).** 12 different corners, all triangles non-degenerate. Pairwise disjoint: exact linear program (no common point) and, independently, an edge-against-triangle test in fractions: both say disjoint. Every three: common heights, found and checked in fractions. All four: z3 says no heights, and it found a balanced system of views (six vectors phi_ij, all six non-zero) that I checked in fractions: phi_ij in cone t_j - cone t_i, balance at every triangle, total weight 1. By the easy direction this PROVES that the four have no common heights.
No cycle of length 3 or 4, how checked and how complete: if affine functions y exist that are compatible along a closed chain of triangles (for consecutive t, t' of the chain: y_t < y_t' at the corners of t' and y_t' < y_t at the corners of t), then no viewpoint whatever (finite, at infinity, in a plane of a triangle, on a triangle) sees that chain as a cycle in either direction: for the vector z^ of the viewpoint, (y_front - y_back)(z^) > 0 at every step, and the sum round the chain is 0. For the four triples the common heights are such functions; for the three closed chains of all four, (1,2,3,4), (1,2,4,3), (1,3,2,4), z3 found such functions and I checked them in fractions. The 4 triples and 3 chains, each in both directions, are all cycles of length 3 and 4. So this check is complete and is a proof, not a search. In addition the direct search for a viewpoint (finite off the triangles, on a triangle, at infinity; all 8 + 6 directed cycles) found none.

**Section 3 (r1.py, a0.py).**
- Identities and signs in fractions for all R1 triples at (m, M) = (4..13, 0), (5,1), (6,4), (7,2), (8,5), (9,7), (10,3), (14,3), (15,1), (16,0); also b_2 > 1 and b_2 <= q/4. R1 triples: 2, 8, 28, 69, 156, 304, 560, 950, 1550, 2400 for m = 4..13.
- Bad triples by z3 straight from the definition (linear functions on R^4; no use of Theorem 1):

| m (M = 0) | members | bad triples | R1 triples (all bad) | largest set without bad triple | largest R1-free set | 3m - 4 |
|---|---|---|---|---|---|---|
| 4 | 8 | 2 | 2 | 7 | 7 | 8 |
| 5 | 13 | 12 | 8 | 10 | 10 | 11 |
| 6 | 18 | 44 | 28 | 12 | 13 | 14 |
| 7 | 25 | 123 | 69 | 16 | 16 | 17 |
| 8 | 32 | 293 | 156 | 18 | 19 | 20 |
| 10 | 50 | 1211 | 560 | 24 | 25 | 26 |

The same numbers for (m, M) = (5, 1) and (6, 4). The maxima 7, 10, 12, 16, 18, 24 are the known exact values; the bound 3m - 4 is above each of them by 1 or 2. Largest R1-free set for m = 9: 22.
- Counting argument on its own (m = 4..12): number of columns, columns with one member, "(m - 2) + end members" = 3m - 4, and "every member of row 1 or row m is the lowest or highest of its whole column": all as in the proof.

## Repairs in full

**Repair 1, step (c).** Replace "then the next pair gives a point of one triangle on a segment inside the other, which must be c" by:
"Let phi = mu·c^, mu not 0, c the corner shared by t_i and t_j, l the third index, pairs in the order (i,j), (j,l), (l,i). If mu > 0 use the pair (j,l): mu·c^ = a·p^ - b·q^ with p in t_l, q in t_j; first coordinates give a = mu + b > 0, so p = (mu·c + b·q)/a lies on the segment from c to q, inside t_j. So p is a common point of t_l and t_j, hence their shared corner, hence an extreme point of t_j; as c has positive weight, p = c. If mu < 0 use the pair (l,i): mu·c^ = a·p^ - b·q^ with p in t_i, q in t_l; b = a + |mu| > 0 and q = (a·p + |mu|·c)/b lies on the segment from p to c, inside t_i; as before q = c. In both cases c is a corner of t_l." (With the other pair the segment is not inside a triangle and nothing follows; "the next pair" is right only for mu > 0.) Two facts used silently should be said: a point of a non-degenerate triangle has only one set of weights; and for one pair the writings of a given phi are all trivial or all non-trivial, because the difference of a writing and a trivial writing is a writing of 0.

**Repair 2, step (d).** "If phi_0 < 0 the roles are exchanged" also exchanges the pair to use in the argument for a viewpoint on a triangle: for phi_0 > 0 and z on t_2 the pair (2,3) is used (p in t_3 on a segment [z, q] inside t_2); for phi_0 < 0 and z on t_2 it is the pair (1,2) (p in t_1 on a segment [z, q] inside t_2). The conclusion is the same.

**Repair 3, section 3, "By Fact 1 the three have no common heights".** Add: "The A rays have first coordinate 0, so in the chart of Theorem 1 they are points at infinity. Only the direction 'a non-trivial phi forbids heights' is used, and it holds for any vectors of R^4: if linear y_P, y_Q, y_T existed, then (y_Q - y_T)(phi) > 0 by the first writing, (y_P - y_Q)(phi) > 0 by the second (y_P - y_Q is 0 at A_i), (y_T - y_P)(phi) > 0 by the third, and the three add up to 0." For the words "seen in a cycle" in the literal sense, change the chart with the linear function x_0 + x_2 + x_3, which is positive on all rays A, B, C; the viewpoint is then phi itself, finite or at infinity according to the sign of 1 + q^(2k_2) - a - a·q^(2i'), and it lies on no triangle because phi is non-trivial.

**Notes on the files (no repair to the mathematics).**
- The report points to NOTES.md "in the same folder"; there is no such file in step5/s3-prove/.
- The table of tests in section 1 lists 1650 triples per random kind; the only log in the folder (step1_R3.log) has 1500 per kind with 65, 49, 38, 16, 2 cycles against 75, 53, 41, 16, 2 in the table. The table cannot be reproduced from the files as they are. My own counts are in the table above.
- The sheet says "m - 1 even values of i"; for odd m the rule "j - k even" gives m values. The report's proof treats odd m correctly (m columns, two with one member).

## The author's programs (read after writing mine)
step1_test.py, r1cert.py, four.py: no error found. They test one cyclic order with phi of free sign (covers both directions); the geometric check of a cycle is the identity a·p = b·q + phi_0·z with a, b > 0, which is equivalent to mine. My programs differ in: the cycle is searched as viewpoint plus rays with the condition "not on a triangle" inside the search; heights are re-checked in fractions; the "no" answers of section 2 have certificates; an extra non-linear run.

## What I did not check
- Motzkin's transposition theorem itself (used as a known theorem; it is the only outside input of the hard direction "no heights implies a cycle", and 8890 exact triples agree with it).
- The author's test table and the search statistics of section 2 ("2 such in 240 seconds", the other examples in four_11.log); the FLOAT confirmation.
- The bad-triple census for M > 0 beyond (5,1) and (6,4), and for m = 9 or m > 10; the largest R1-free set for m > 10.
- "The complete rule was not found; bad triples with three disjoint members and with k = k_1 or k < k_1 exist; a smaller A-index is always needed when two members share an A ray": READ ONLY.
- The warning about the real grids (pattern counts 4 and 33, the count 30 against 32): READ ONLY.
- That the T3 members meet pairwise only in common corners (taken from the sheet; not needed for R1 or Theorem 2 as proved here).
- Sections 4 and 5 of the report: not in my task.
- 40 of the 1680 non-linear questions gave no answer in 8 seconds.
