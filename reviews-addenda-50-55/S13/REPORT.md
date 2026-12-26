# REPORT of helper S13: cold review of S11/ADDENDUM.md, S5/REPORT_A.md, S10/REPORT.md (2026-12-24)
Reader: Claude (helper S13). I wrote none of the three texts. No human has checked anything here; nothing here is machine-checked. My own additions are UNREVIEWED.

## 0. Verdict in short
- **A (S11/ADDENDUM.md): CORRECT, may be printed as theorems, after one sentence is added in the proof of Lemma 8** (a case is missing; the conclusion is unchanged). All other steps, bounds and constants are right.
- **B (S5, Theorem A): CORRECT.** Step (e) was only a computer check for n <= 28; I give a proof for all n >= 5. The number of missing pairs is exact, not only O(V). "CHECK_LINE" is filled in SPHERES.md, section 3.
- **C (S10): Propositions 1 and 2, all parts of Corollary 3, flip rule, the two consequences: CORRECT. One inequality in Corollary 1 is not proved by the text** (the middle one, "pairs in S"); leave it out. Nothing else uses it. **The cyclic statement is now PROVED for all V, odd and even**, in a few lines.
- The clean texts are SPHERES.md and IDENTITIES.md (this folder).

## 1. A: S11/ADDENDUM.md (every step derived again by hand)
| statement | verdict |
|---|---|
| Lemma 5 (a), (b), (c), all shapes, V >= 7 | CORRECT |
| Lemma 6, all shapes | CORRECT |
| Proposition 7 (M = 0) | CORRECT |
| Lemma 8, general form | Statement CORRECT. Proof has a GAP, repair below |
| Lemma 9, both rows of the table | CORRECT: D is simple of dimension V-6, c <= 3, at most (4-c)(3-c)/2 disjoint pairs of facets by the lower bound theorem; V = 8 by hand. All eight numbers are reached by examples in my lists |
| (Fc), 10.1 | CORRECT, any sign of d, any M |
| (Fd), 10.3, and the second way to (R46), (R6) | CORRECT, only for M = 0, as stated |
| 10.4: (10), (11) | CORRECT. 13c + (5/2)j <= 46.5 and 132c + 12j <= 432 also for V = 8; V = 7 needs E6 = 0, which holds |
| (12), Corollary 4 | CORRECT: 108 and 192/5 |
| 10.5 | CORRECT. It is a statement about these rows with a real q only |
| the three bounds 112, 112, 416 | CORRECT: 2(2)+3(5) over 5; 2(3)+3(5) over 5; 18(4)+4(2) over 2; M cancels in each |
| section 11, (I1) to (I5) and the remarks | CORRECT, derived again |

**Repair of Lemma 8** (case of different middle triangles). The text says that the four corners of a tetrahedron T of W always contain an opposite pair of the octahedron. This supposes that T has its corners among 1,...,6. W can have other corners when edges are missing; my program met such edges of degree 6 more than 20,000 times. New sentence: "*If T has a corner z that is not among 1,...,6, then each edge of T at z lies in no triangle of D_v(u) or D_u(v). Otherwise T has four of the corners of the octahedron, and among them there is an opposite pair.* So in both cases T has an edge xy that lies in no triangle ..." The rest stays.
Small wishes: 10.1, say that the shape and the map are fixed and that J depends on the map. Lemma 9, the reference must cover the number of edges (Barnette 1973 does; I know the theorem, I did not open the paper). For dimension 3 it is Euler's formula.

**Tests** (own programs w/shapes13.py, w/chk13.cpp; whole numbers only; every map also mirrored):
| list | shapes | with missing edges | maps, mirror images counted | comparisons | failures |
|---|---|---|---|---|---|
| all edges, 10 corners (complete list) | 431 | 0 | 10,344 | 1.9 million | 0 |
| all edges, 11 corners (complete list) | 13,935 | 0 | 27,870 | 20.2 million | 0 |
| the same with 1 to 4 corners moved | 4,834 | 4,763 | 77,344 | 14.0 million | 0 |
| random, 7 to 14 corners | 2,426 | 2,366 | 58,224 | 9.0 million | 0 |
| stacked, also stacked on 10-corner shapes | 700 | 700 | 16,800 | 2.6 million | 0 |
| cyclic, 7 to 16, with the maps of large degree | 10 | 0 | 800 | 0.2 million | 0 |

Together 22,336 shapes, 191,382 maps, 48.0 million comparisons, 0 failures. Tested one by one: Lemmas 5, 6, 8, 9, |W| = k-3, the lower bounds for sum y1 and sum x1, J <= sum of j_ab, every row, (10) to (12), (R6), (R46), the three bounds without M. A control with one wrong sign fails. Limits: J > 0 occurred in 911 maps only (J at most 4); |d| at most 7 outside the cyclic list. So the tests support the bookkeeping, not sharpness. 10.5 was checked by hand only.

**Status after this review:** "read and proved again by two AI readers, tested with two separate exact programs; not checked by a human, not machine-checked", for all of the ADDENDUM and for the three bounds.

## 2. B: S5/REPORT_A.md, Theorem A
Compared with the paper itself (arXiv 1408.3501, Lemma 4.1, section 4.3, Lemma 4.14, Theorem 4.15).
| step | verdict |
|---|---|
| (a) stripes, ball, corners on the border | CORRECT. S5's B_k is not the paper's: the paper leaves out one four-in-a-row tetrahedron at each end. S5's way (strip, then shrink two border edges) is right; SPHERES.md has a shorter one (the paper's ball plus two tetrahedra) |
| (b) cones and exchanges | CORRECT. In fact ALL inner edges come back except the 2n-1 left out on purpose, not "all but O(1) per stripe" |
| (c) polygon | CORRECT, needs n >= 3 |
| (d) gluing | CORRECT. A simplicial complex: in D the simplices with corners only among 1, 2, w_k are exactly those of the border. Two balls along the whole border: a sphere, also PL |
| (e) corner 7 and its closed path | TRUE, but in S5 only checked for n = 5 to 28. Now PROVED for all n >= 5 |
| missing pairs = (V - n0)/2 | CORRECT and exact; now proved with the list {1,2}, {1,3}, {1,4i}, {2,4i+2} |
| E3, Odd, the recursion | CORRECT. Now with explicit losses: E3 >= (V²/6)(1-25^-t) - 2V, Odd >= (V²/3)(1-25^-t) - 5V |
| "both statements are FALSE for spheres with 1 - o(1) of all edges" | CORRECT |

For fixed n0 the factor may be dropped: V² 25^-t = n0², so E3 = V²/6 + O(V) and Odd = V²/3 + O(V).
S5's table: right for the complexes in its data files (I counted sph_5_1 and sph_8_2 again: 184 odd, 6,511). My own complexes differ a little (180, 6,512), because the text leaves the choice of the disc H and of the edge yy' free. Say so under the table.
**Own build** (w/build13.py from the text; w/flips13.py): n0 = 5 to 13, 17, 20 with t = 1, n0 = 5 to 8 with t = 2, and V = 625 (t = 3). All corner links, edge links, counts, the common border and the closed path are right. Sphere proved for every one of these complexes: t = 1 by shrinking to a point; t = 2 and 3 by reduction to the boundary of a simplex (exchanges and edge contractions). Shrinking alone worked for V = 125, but got stuck for V = 150, 175, 200 in 40 tries; that says nothing against a sphere, and the second method succeeded at once. S5's V = 1000 example was not built again.
**Literature.** Order n² edges of degree 3 in 3-spheres is Nevo, Santos, Wilson; for convex shapes they have order n^(3/2). We found no 3-spheres with almost all edges and order n² edges of degree 3. MathSciNet and zbMATH not searched. Say "we found no such statement", not "new".
**Wording:** "Theorem (AI-found, two AI readers, spheres up to V = 625 checked by an independent program). There are triangulated 3-spheres with V corners, all but O(V) edges, V²/6 + O(V) edges of degree 3 and V²/3 + O(V) edges of odd degree. They are not claimed to be convex."

## 3. C: S10/REPORT.md, sections 2, 3, 5 and the end of 4
| statement | verdict |
|---|---|
| Proposition 1 | CORRECT (all ten cases, counts again) |
| Corollary 1, 2D(conv S) <= 2D(P) - (V-\|S\|) + M | CORRECT |
| Corollary 1, middle bound with "pairs in S that are not edges of P" | **NOT PROVED.** The new edges i_k may end in a corner that is removed later, so they need not lie in S. I found no counterexample: 271,308 random sub-shapes, and a search on the sets where every order makes such outside edges (4,062 climbs), slack never below 0. Use M |
| Corollary 2, 10 eta V² | CORRECT, uses only the bound with M |
| Proposition 2 | CORRECT for every triangulation without new corners |
| Corollary 3 (i) | CORRECT for placing triangulations, and for ALL triangulations without new corners: proof of f4 = E - 3V + 6 + 2e' added; S10 left this open |
| Corollary 3 (ii), (iii), (iv) | CORRECT. In (iii) S10's proof covers placing triangulations; the added formula covers all |
| flip rule | CORRECT |
| d(P)+q(P) <= d(P-v)+q(P-v)+q_v | CORRECT |
| 19 d(P_k) + 5 d(P) <= 4V_k² - 14V_k + 5R_k | CORRECT. R_k must be read as: q_v in the shape from which v is removed. "Steep near 1/6", factor 5/57: CORRECT |
| cyclic maps: product rule for all 5-sets, D = (V-3)/2, pair types | **PROVED for all V** (IDENTITIES.md, Theorem 5) |
| section 4, linear programme over chains; section 1 | NOT reviewed. The programme is a FLOAT computation, no proof; keep it out of the publication or label it so |

**The cyclic proof in two lines.** The determinant of the four vectors without i_k has the sign (-1)^(s - i_k), s the sum of the five numbers, and the face without the k-th corner has the sign (-1)^k. The product of the five signs lambda is (-1)^(5s + s + 10) = 1, so the number of positive ones is odd. With all edges present this is equivalent to D = (V-3)/2. It works for any parameters t_1 < ... < t_V. The same formula gives the degree: count the five-sets where odd and even take turns in the triangulation from corner 1, d = (V-1)(V-3)/8 for odd V, (V-2)(V-4)/8 for even V.
**Caution for the text:** D and the product rule depend on the orientation; for the mirror image D becomes F/2 - D and "odd" becomes "even".

**Tests** (w/chkC.cpp): 13,046 shapes, 48,003 maps, 240,015 pairs (map, triangulation), among them triangulations after random exchanges on six corners; 4.66 million comparisons, 0 failures; the control with a wrong sign fails.

## 4. Own additions (UNREVIEWED, one reader; full proofs in IDENTITIES.md)
1. **Corollary 4.** D >= (m-2)/2 for every map, m the largest number of edges at a corner. So in all bounds (1) to (12) |d| may be replaced by |d| + (m-2)/8. With all edges: 12|d| <= 2V² - 8.5V + 4.5, and 192|d| <= 32V² - 136V + 72 - 10 E4 - 5 E6. The row (O) with this term is an equality for the cyclic maps with odd V. Tested in all lists above, 0 failures. The constant 1/6 does not change. If there is no second reader tonight, leave it out or mark it "one reader".
2. Corollary 2 of IDENTITIES.md (f4 and 2D = V - 3 - e' + even for every triangulation).
3. Theorem 5 for all V with parts (c) to (e).
4. Steps (a) (short form), (e) and the explicit constants in SPHERES.md.

## 5. Not checked
The base text S8/PROOF-final.md was read closely and used, not reviewed as a task. S10's linear programmes. S5's program and its V = 1000 example. Barnette's paper was not opened. No Lean.

## 6. Files (/home/claude/new-ways/second/S13)
SPHERES.md, IDENTITIES.md (texts to publish), REPORT.md, NOTES.md; w/: shapes13.py, chk13.cpp (A), build13.py, flips13.py (B), chkC.cpp, findS.cpp (C), shape lists s_*.txt, results t_*.txt (A, B) and c_*.txt (C). Nothing of mine is running.
