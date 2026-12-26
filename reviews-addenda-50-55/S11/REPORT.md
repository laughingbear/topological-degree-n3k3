# REPORT of helper S11: independent cold review of the additions of S8 and S4 (2026-12-24)
Reader: Claude (helper S11). I wrote none of the reviewed items. No human has read any of this. My own additions are UNREVIEWED.

## 0. Verdict in short
- **Part A (S8): everything is CORRECT as written.** Two improvements of wording and two sharper bounds without M (section 1).
- **Part B (S4): (R6), (R46), the two-corner lemma, the degree-6 claim and (I1) to (I4) are CORRECT. One ERROR:** the "small fact" (no triangle has two edges of degree 3) is stated "for any shape, V >= 6" and is **FALSE** when edges are missing. It is right when all edges are present. Nothing else uses it.
- **Part C: better bounds, also with missing edges** (my own, one reader): (10), (11), (12) in ADDENDUM.md. (12) is stronger than both (R6) and (R46). The constant 1/6 for all shapes stays.

## 1. Part A: S8/PROOF-final.md
| statement | verdict | may carry the status |
|---|---|---|
| (9) 432 d <= 72V^2-252V-19 E4 | CORRECT: 7(5)+6(6), divided by 5 | two AI readers, two exact programs |
| (7), (8), all table entries of section 6 | CORRECT, numbers computed again; each entry also equals the smallest bound found by my own exact list of all sums (w/sums.py) | same |
| last two lines of the table, min(p,q) | CORRECT: q small: (O) gives 1/8 for any M; (T) together with (1) gives 9/56, 1/8 for M = o(V^2). p small and d >= 0: d <= p. If p and q take turns, split the sequence | same |
| Corollary 3 | CORRECT: 12, 24/5, 28, 416/19, 432/19 | same |
| "These are the best sums" | CORRECT. I and q are real numbers here; say "for some real I and q". It is a statement about these rows only: p+q = F, whole numbers and relations between E3, E4, ... are not used | same |
| 7.1, closed oriented triangulated 3-manifolds | CORRECT, every step again. Used: simplicial complex (so k_e >= 3), orientation, F = E - V. K need not be connected, and the condition d >= 0 is not needed | same |
| identity sum w_v = sum w_e - (p-q) | CORRECT | same |
| 7.3, V = 5 and 6 | CORRECT: smallest right sides 1.25; 2.19 (M = 1, I = 4 checked by hand); 1.875 (M = 0) | same |
| section 6, cyclic shapes | E3 = V, Odd = 2V, q = 0, d = (V-1)(V-3)/8 computed again for odd V = 7 to 19 with C_j = (-1)^j (1, j, j^2, j^3) | general V only read |

Wishes for the text (none is an error):
1. "The other five inequalities use the hole, so they use convexity": better "our proofs of the other five use the hole". Nothing shows that they need convexity.
2. Section 8 may now say that bound (9), "best sums", 7.1 and 7.3 have been read by two AI readers.
3. (7) can be improved at no cost: 2(2)+3(5), divided by 5, is **112|d| <= 18V^2 - 66V + 4 E3 - 3 E4**, and 2(3)+3(5) gives 112|d| <= 18V^2 - 66V + 2 Odd - 3 E4. Also 18(4)+4(2), divided by 2: 416|d| <= 63V^2 - 249V + 20 E3 + 9 Odd (better than (8) when 2 E3 < Odd). If only E3 or only Odd is known, (7) and (8) stay the best. These three are mine; the arithmetic is one line and was tested.

**Tests of 7.1** (own programs w/mfd.py, w/mchk.cpp, whole numbers only): 59 triangulated 3-manifolds, 53 of them not spheres: S^2 x S^1 (4 sizes), 3-tori (15 to 45 corners; quotients of one lattice by smaller and smaller sublattices, so covers are among them), lens spaces L(2,1), L(3,1), L(4,1), L(5,1), L(5,2), L(7,2), connected sums (T^3#T^3, RP^3#RP^3, S^2xS^1#T^3, S^2xS^1#S^2xS^1), and 32 more after 10 to 400 random local changes. For each one the program checks that every triangle is in two tetrahedra, corner links are spheres, orientation is coherent; first homology mod 2, 3, 5, 7 computed as a check of the type. 74,732 maps, random, climbing, and maps of high degree; |d| up to 46; 27.8 million comparisons, 0 failures. Smallest slack: 12 for spheres with V >= 7 (join of two 7-gons), 34 for the others (w/t_mfd.txt).

## 2. Part B: S4/REPORT.md
| statement | verdict | status it may carry |
|---|---|---|
| Lemma W(a), hole of u in P-v = (N_u without v) + W | CORRECT for every shape, V >= 7 | two AI readers |
| W(b), boundary of W mod 2 | CORRECT for every shape, V >= 7 | two AI readers |
| W(c), edges of W | CORRECT with all edges. S4's reason has a small gap (an edge on the border of the larger ball need not at once lie on the border of W). Repair: some facet of conv(P-u-v) at the edge is not visible from u, so not in W; go round the edge. Holds with missing edges with one exception, see ADDENDUM Lemma 5(c) | two AI readers (M = 0) |
| no common diagonal (11.1) | CORRECT. Uses only that xy is an edge of P; no smallness of V | two AI readers (M = 0) |
| union stacked, \|W\| = k-3 (11.2) | CORRECT for V >= 7, k > 3; k = 3: W empty. S4 uses the ball "hole of u in P-v"; shorter: W is one side of S in the boundary sphere of conv(P-u-v) | two AI readers (M = 0) |
| degree 6: not both fans perfect (11.3) | CORRECT; needs the six tetrahedra at the edge to be positive as stated. Stronger form without any condition on signs: ADDENDUM Lemma 8 | two AI readers (M = 0) |
| each defective pair (v,T) counted at most 4 times | CORRECT: the edges are vu with u a corner of T | |
| at most 6q edges in negative tetrahedra | CORRECT | |
| exact count 12d <= 4F-V-5q/2-sum def | CORRECT, def = 3-z-3c = 0,2,1,0,2 for z = 0,...,4 | |
| (R6), row and bound | CORRECT for V >= 7, all edges, any sign of d (reflection exchanges p and q) | two AI readers, two exact programs |
| (R46), row and bound | CORRECT, same conditions; the q terms cancel | same |
| S4's remark "for E4 alone S8's bound (9) with 19/36 is better" | right, but the better comparison is (6) with M = 0: 5/8 | |
| (I1) to (I4), rules for c(T), "a(T) odd iff 3-1" | CORRECT for every shape and map | two AI readers, two exact programs |
| (I3): "\|K(Q)\| = 2 iff triangle and its two opposite corners" | should be "at least 2" (a triangle with an edge of degree 3 gives 3) | corrected in ADDENDUM |
| (I5) of S4 (odd orthants) | CORRECT, it is Lemma 3 written as an equation | |
| edge lemma, section 3 items 2 to 5 | CORRECT (derived again from S8's (e), (c), (d)) | |
| pattern of section 5 (degrees 3, 7, 8) | the counts agree with each other; it is not a shape | "count pattern", never "example" |
| "no triangle has two edges of degree 3" (11.5, NOTES 20, "any shape, V >= 6") | **FALSE as written.** Counterexample: glue two 4-simplices along a tetrahedron (V = 6): the corner a has four neighbours, and all four edges at a have degree 3. My program found 1,548 further cases (a triangle with two such edges). Right: it happens exactly when the common corner has four neighbours; so it is true for all edges, V >= 6, and there 3 E3 <= 2F | corrected version: two AI readers |
| searches (NOTES 9, 10, 11, 18; report 7, 11.6, 11.7) | NOT repeated. twod.py and heights.py sample directions, so "not found" is no proof; the abstract search covers only 8 and 11 corners | SEARCH; keep out of the publication or label as such |

Hidden assumptions looked for: general position enters through "facets of all smaller hulls are tetrahedra" and "no zero determinant"; both hold after a small movement that changes neither K nor d. V >= 7 is needed for conv(P-u-v) to be 4-dimensional. For missing edges neither the degree-6 claim nor "no common diagonal" holds in general: 27,840 cases (edge, map) in the random list alone lie at an exceptional pair.

**Tests** (own programs w/shapes.py, w/chk.cpp; exact whole numbers, signs of 5-tuples computed from the coordinates):
| list | shapes | maps | comparisons | failures |
|---|---|---|---|---|
| all with 10 corners, all edges | 431 | 10,344 | 14.5 million | 0 |
| all with 11 corners, all edges | 13,935 | 55,740 | 136.2 million | 0 |
| the same shapes with corners moved (mostly 1 or more missing edges), 10 corners | 826 | 9,912 | 11.1 million | only the false small fact |
| the same, 11 corners | 4,599 | 27,594 | 47.3 million | only the false small fact |
| random, 7 to 14 corners | 6,000 | 36,000 | 58.6 million | only the false small fact |
| cyclic, 6 to 19 corners | 14 | 168 | 1.3 million | 0 |

Together 25,805 shapes, 139,758 maps (half random, half after climbing), 269 million comparisons. Tested one by one: Lemma W(a) to (d) at every edge, no common diagonal, stacked union, the degree-6 claim (S4's form and mine), counts of defective pairs, rows and bounds, (I1) to (I4), signs, 2.4, Lemma 9. With all edges present: 16,445 cases of a degree-6 edge without negative tetrahedron, 293,404 cases of degree-6 edges in all (10 and 11 corners). Control: one wrong orientation sign in the shape gives failures in more than 20 kinds of test. Climbing reached only |d| = 5 on the two lists, so these tests check the bookkeeping, not how close the bounds are.

## 3. Part C: better bounds (my own, UNREVIEWED; full proofs in ADDENDUM.md)
1. **One fan always pays.** At an edge of degree 6 one of the two fans contains a tetrahedron with exactly one negative inner side, whatever the signs of the tetrahedra at the edge. So S8's estimate (i) can be used directly:
 (Fc) 12d <= 4F + 2I + J/2 - V - E4 - E6/2 + 3q/2.
2. **All edges:** (12) 192|d| <= 32V^2 - 112V - 10 E4 - 5 E6. In units 12|d| <= 2V^2 - 7V - x E4 - y E6: S4 has (x,y) = (5/12, 5/24), (12) has (5/8, 5/16). For M = 0 the best bounds from all rows are exactly the four: (2), (3), (4), (12).
3. **Missing edges:** J counts exceptional pairs; per missing edge at most 6, 3, 2, 3 of them if 0, 1, 2, 3 corners are critical (Lemma 9, by the lower bound theorem; the computer finds exactly these maxima, and 9, 5, 3, 3 for V = 8). So for all shapes, V >= 7:
 (10) 192|d| <= 32V^2 - 112V + 29M - 10 E4 - 5 E6 and (11) 1296|d| <= 216V^2 - 756V - 53 E4 - 12 E6.
 Hence E6 <= 108 delta V^2 near 1/6 without any condition on the edges. S4 had this only for shapes with all edges.
4. **Exact linear programme** (w/sums.py, fractions, all corner points): lists of all best sums for M = 0, M known, M not known. No sum gives a constant below 1/6 without a condition on E3, E4, E6 or Odd.
5. An edge of degree 6 with total weight exactly 1/2 occurs (about 0.4 percent of the cases), so the weight of a single such edge cannot be raised by this argument alone.

## 4. Status wording that is safe tonight
- S8's additions: "read and proved again by two AI readers, tested with two separate exact programs; not checked by a human, not machine-checked".
- (R6), (R46), Proposition 7, (I1) to (I4), corrected small fact: the same wording.
- (10), (11), (12), (Fc), (Fd), Lemma 9, 10.5, and the three bounds in section 1, wish 3: "found and proved by one AI reader, tested exactly; read by nobody else". A second reader should go through Lemmas 8 and 9 and 10.1, 10.4 before they are printed as theorems. If there is no time, print (R6) and (R46) and leave out (10) to (12).
- Say "we found no earlier bound", not "new" or "first". I did no literature search except for the reference of the lower bound theorem (Barnette 1973, title and pages seen in a web search; the paper itself not read).

## 5. Not checked
Sections 1 to 4 of S8's text outside the additions were read and used, not reviewed as a task. S4's searches and the abstract search were not run again. Lean: nothing. Degree (V-1)(V-3)/8 for cyclic shapes only for V <= 19.

## 6. Files (/home/claude/new-ways/second/S11)
ADDENDUM.md (text to publish, sections 9 to 11, continues S8/PROOF-final.md), REPORT.md, NOTES.md, w/: shapes.py, chk.cpp, mfd.py, mchk.cpp, sums.py, small.py, shape lists, results t_*.txt. Labels in the output of chk: "(11) 108|d|" is an earlier weaker form of (11), "(12) 1296|d|" is (11) of the ADDENDUM.
