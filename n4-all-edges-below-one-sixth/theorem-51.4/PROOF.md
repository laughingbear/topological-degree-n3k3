*This is a working page of 25 December 2026, printed as it stood, without the list of our own folders. Codes such as P692 are names of other working pages, B214 and B216 to B224 are names of readers (sessions of Claude), R71 is a row of our list of results. Since then the whole theorem has been checked in Lean ([../../lean-n4-all-shapes/](../../lean-n4-all-shapes/README.md), folder `BelowSixth/`), so the remark on Lean below is out of date. Rules (i) to (iii) of section 2 are proved in Addendum 51, section 6, step 1; the price formula there gives 40 in place of 36 in rule (ii), which does not change the constant 1.4*10^-14. R52 is the bound 12d <= 2V^2 - 7V (Addendum 50). Times and names of windows are notes of the working session.*

# P707: THEOREM (computer-assisted): for shapes with all edges present the constant is below 1/6, 2026-12-25
**Status.** **PROVED with computer help; 3 cold readers (B221, B222: the complete chain; B224: this page alone, with programs of its own), none could break it; a further reader for the sign rules (B223: all CORRECT).** Two repairs were made on the way (section 8); B224 added a third, to the text only (the vector relations in section 6). **The constant is settled:** the main window and B224 get the same value, and the other values are explained (section 7). **All authors and readers are Claude; no human has checked it.** It replaces the first form on page P706 (137 patterns, 3 of them with a parity rule that is not needed any more).

> **Theorem.** Let P be a convex shape in 4-space with tetrahedral surface and V >= 6 corners, **every two of them joined by an edge**, and let d be the degree of any vertex map of its surface to the 3-sphere. Then |d| <= (1/6 - 1.4*10^-14) V^2. (With the bound R71 on degree-3 edges, page P695: 1/6 - 2.2*10^-14.)

- The constant is not meant to be good; the method gives "strictly below 1/6".
- **Lean (window "Lean for P707", page P842, 12-25, 15:27 PT):** rules (i) to (iii), the relations, Lemma L' and the final count are machine-checked, given ONE assumption, `LocalBound` (the computer part of section 6 with its translation from real stars, and section 10). With a sharper count there the result is 1/6 - 4*10^-12, without R71. While that assumption is left, the theorem is not Lean-checked. This page keeps the value of its own count.
- **Not covered: shapes with missing edges** (gap 3, page P705). So for all shapes the bounds stay 1/8 <= c* <= 1/6.
- General position of corners and vectors may be assumed (a small movement changes neither the surface nor the degree).

## 1. Words
12 d = 2V^2 - 12 eta V^2, d > 0; we show eta >= 1.4*10^-14, and >= 2.2*10^-14 with R71. Corner v removed: the V-4 *hole tetrahedra* T at v fill the hole. A pair (v,T) has five signs (one for each face of the 4-simplex v + T). *Pattern (5)*: all positive. *Pattern (1)*: exactly one positive, at a corner x of T (the face opposite x). For an edge pq of degree k > 3 with link circle ("ring") c_1..c_k: the *fan at (p,q)* = the hole tetrahedra at p that contain q, seen as k-2 triangles in the ring; the same at (q,p).
Kinds of fan triangles, by pattern and number of inner sides: *ear* (5, one), *middle* (5, two), *B5* (5, three), *M* (1, positive corner in the triangle, two), *B2* (the same, three), *X* (1, positive corner q, three). The *hidden face* of a triangle of the fan at (p,q) is the face of T opposite q: in the surface or inner. An ear with hidden face in the surface is a *mark*: its tip c gives an edge pc of degree 3.
Counts of a star (both fans of an edge): u = ears that are not marks; a1, a2 = middles with hidden face in the surface, inner; M; Xb, h = X with hidden face in the surface, inner; b2; bs, bi = B5 with hidden face in the surface, inner.
A pair is *clean* if it has pattern (5), or pattern (1) with its three negative faces inner; a star is clean if all its fan triangles are.

## 2. The rules near 1/6 (P692 Theorems C, D; derived again by B214, B221, and by B223 from P692 alone)
(i) all but 4.8 eta V^2 surface tetrahedra are positive; (ii) all but 36 eta V^2 pairs (v,T) have pattern (5) or (1); (iii) for each L >= 2: all but 6144 * 2^L eta V^2 pairs (4-set T with exactly L corners beyond it, one of them v) have an odd number of positive signs. The parity rule (iv) of P702 is **not used**.

## 3. Six relations (P704; B217, B221)
Each hole tetrahedron is seen from its four corners. Sums over the N edges of degree > 3:
E1: u = a1. E2: a2 = 3 bs. E3: M = 3 Xb. E4: b2 = 3 h. E5: N = Xb + h/2 - bs/2 - bi/4 + R5. E6: u = 2 Xb - 4 bs - (3/2) bi + R6.
With sum' over the pairs that are not clean, z = number of negative signs among the four faces of v + T that contain v, j = inner faces of T, q = negative surface tetrahedra:
R5 = V - 2q + sum'(z/2 - [j=3]/2 - [j=4]), R6 = -2V - 8q + sum'(2z - 2[j=2] - 4[j=3] - 6[j=4]). E1 to E4 are exact for clean pairs. (Derived again by B217 and B221, rest terms included; B222 derived the leading terms and only read R5, R6.)
*Proof.* Pattern (5) with j = 1, 2, 3, 4 inner faces is seen as 3 marks and a degree-3 edge; 2 u + 2 a1; 1 bs + 3 a2; 4 bi. Clean pattern (1) with x's opposite face in the surface: 1 Xb + 3 M; inner: 1 h + 3 b2. There are V(V-4) pairs, sum z = V(V-5) + 4q (an inner face is negative from exactly one side), and 2 E3 = n_1 = n_3 + 2 n_4 + 2V. Eliminate V^2. QED

## 4. The combination F
**F = (5/2) E2 + (19/10) E3 + (8/5) E4 - 10 E5 + (16/5) E6**, that is, for one star
F = -10 + 3.2 u + 0 a1 + 2.5 a2 + 1.9 M - 2.1 Xb + 0.2 h + 1.6 b2 + 0.3 bs + 2.3 bi.
By section 3, summed over all these edges: sum F = -10 R5 + (16/5) R6 <= 283 eta V^2. (There is no positive term in V.)

## 5. The ball between the two fans (B217 section 3, B221 section 3.1)
The 4-sets of ring corners with exactly p and q beyond them are k-3 tetrahedra glued in a tree; the border of this ball W is the union of the two fans; each abcd (circular order) has ac in one fan and bd in the other; a glued triangle is a face of the q-kind on one side and of the p-kind on the other. So a star is a tree of tetrahedra with labels.

## 6. The computer part (H1, H2')
A *pattern* is a connected part of such a tree with some labels (kinds, surface bits, marks). List: 134 patterns (section 9). *Type table:* for one tetrahedron abcd, which labels together with the signs of p+t, q+t (t = its faces) are possible; signs agree on both sides of a glued triangle; 684 of 2,200 types are impossible.
**(P)** Each pattern and each excluded type contradicts rules (i) to (iii) together with (V), (G1) to (G3) below, for facts (T,B), B = all corners beyond T, with T + B among its named corners and containing p or q; a surface tetrahedron p q c c' is used only if a fan triangle on the side cc' belongs to the pattern (condition P2').
*Signs.* Corner c has position x_c in R^4 and image w_c in R^4 (a vector; only its direction counts). Write X_c = (1, x_c) in R^5, g(abcde) = sign det(X_a,X_b,X_c,X_d,X_e), chi(abcd) = sign det(w_a,w_b,w_c,w_d); general position makes all of them +1 or -1, and exchanging two entries changes the sign. In the 4-simplex S = (s_0,...,s_4) the face opposite s_i has the sign (-1)^i g(S) chi(S without s_i) (one common sign for the whole shape is fixed by d > 0).
The unknowns are the signs chi of all 4-sets and g of all 5-sets of named corners. Besides rules (i) to (iii) and the labels, the following relations, true for all real points and vectors, are used.
(V) *Vector relations.* For any six different named corners a,b,c,d,e,f: [abcd][abef] - [abce][abdf] + [abcf][abde] = 0 with [abcd] = det(w_a,w_b,w_c,w_d). Hence the three signs chi(abcd)chi(abef), -chi(abce)chi(abdf), chi(abcf)chi(abde) are not all equal.
(G1) *Point relations.* The same for the X_c with three common entries: for seven corners a,b,c,d,e,f,h the signs g(abcde)g(abcfh), -g(abcdf)g(abceh), g(abcdh)g(abcef) are not all equal.
(G2) *All edges present.* For six corners s_0,...,s_5 exactly three of the six signs (-1)^i g(S without s_i) are positive (every six corners split 3 + 3).
(G3) For ring corners c, c', c'' in circular order g(p q c c' c'') = +1.
*Which facts may be used.* Corners x, y lie on the same side of T if g(T,x) = g(T,y). A corner e outside the named ones is added with unknown signs g, subject to (G1), (G2) and to the stated surface, fan and ring-ball tetrahedra (which have no corner, exactly p or exactly q, exactly p and q beyond them). A fact (T,B) is used only if, in the given arrangement of the named corners, these relations force every such e to the side of T away from B.
The relations (V) cannot be left out: for patterns 0, 1, 3, 4, 5 and 105 there are real shapes with a sign assignment that obeys all allowed facts and labels and violates only (V) (B224). Lemma L' is not changed: the determinants of the real points and vectors satisfy all these relations. (This paragraph was missing until B224 asked for it; the programs had used the relations from the start.) The 2,200 types and their coding are defined in the program files (table2.txt, nodetab.py), not on this page.
**(H1)** F >= 1/10 on every clean star of every degree k >= 5 with possible types and without a pattern.
**(H2')** Every clean connected part of such a tree with o open ends, with possible types and without a pattern, has weight (without the constant -10) >= 10.1 - 20 o.
How found: linear program for the multipliers and a dynamic program over all trees, by turns. How checked: section 8.

## 7. End of the proof
**Lemma L' (B217, B218, B221).** In one star let nu be the largest number of patterns (or impossible types) without a common tetrahedron. Sum of nu over all edges <= A1 eta V^2 with A1 = 12288 (4+L0)(5 L0+7) 2^L0, L0 = most corners beyond a fact; here L0 <= 8, A1 = 1,774,190,592. *Proof.*
- Each occurrence holds a bad fact, since otherwise the real signs would solve the sign model. Bad facts: at most 6144 * 2^(L0+1) eta V^2.
- A fact lies in at most (4+L0)(5L0+7)/2 stars: both ends in T + B: C(4+L0,2); one end q, the other outside: p is joined to at least three corners of R = T + B - q in the link of q, a planar graph, so there are at most 2|R| - 4 such p.
- In one star a fact serves at most 2 disjoint occurrences: it has three ring corners c1,c2,c3 (or is p q c c', and then only the two fan triangles on cc' count). The tetrahedra at c_i form a connected part of the tree. If two disjoint connected parts both contain c1,c2,c3, every tetrahedron on the path between them contains the three, so the two parts are neighbours across the triangle c1c2c3, which is glued only once. QED

**Lemma (sides with a negative tetrahedron; full proof in section 10).** *A side cc' without own fan triangle whose surface tetrahedron p q c c' is negative* (the type table uses its sign as positive): then both fan triangles on cc' are not clean and are cut off below, so in what is left every tetrahedron at cc' has both faces at cc' glued or open; relabel cc' there as an inner side that is negative towards the inside. Weights and the real signs stay, no pattern appears, and (H2') covers the part. (Idea B220; proofs by B221 and, in full, B222; also tested by B222 by a run in which such sides carry the negative sign along the chain: same minimum.)
*One star.* Let Z = the tetrahedra of a largest family of disjoint occurrences and those with a fan triangle that is not clean. Sum of |Z| over all edges <= (7 A1 + 221) eta V^2 (a pattern has at most 7 tetrahedra). If Z is empty, F >= 1/10. Otherwise what is left falls into parts without a pattern; by (H2') and since each of the four faces of a tetrahedron of Z costs at most 20: F >= -10 - 80|Z|. (Edges of degree 4 and 6 are never clean.)
*Sum.* N/10 <= sum F + 90.1 sum |Z| <= [283 + 90.1 (7 A1 + 221)] eta V^2 = 1.119*10^12 eta V^2. A surface tetrahedron holds at most two degree-3 edges, so N >= V^2/6 + V/2 and **eta >= 1.489*10^-14**; this needs only this page, rules (i) to (iii) and, for small V, the known bound below (R52, in Lean). With R71 (E3 <= V(V-3)/4; rests on rule R2 and an exhaustive finite check) N >= V(V+1)/4 and **eta >= 2.234*10^-14**.
*Why earlier readers had other values (settled by B224, every ratio accounted for).* B221's 6.36*10^-14 (4.24*10^-14 without R71) had a wrong input: 9 ring corners and 6 tetrahedra, but pattern 104 has 10 and 7; ratio 2 * (12/11) * (47/42) * (7/6) = 2.85. B222's 2.3*10^-15 is right but coarser: factor 2 kept back for a term in V that is in fact negative, 9/8 for rounding, 390.1/90.1 for a rougher loss per tetrahedron of Z; ratio 9.74. For 6 <= V < 10^6 the known bound 12d <= 2V^2 - 7V gives much more. QED

## 8. How it was checked
| part | by |
|---|---|
| sections 2 to 5, 7 | B216, B217, B218 in parts; **B221** and **B222** each read the complete chain |
| rules of section 2 and their use for named corners | **B223**, derived from P692 before seeing anything else; own program: 16 patterns of the first list impossible, all 2,200 types decided: the same 684; 8,684 rule instances on real shapes agree with direct computation |
| the 134 patterns | three sign programs with separate encodings: B220 and route A2 (DRAT certificates for final clauses and learned facts, 134 of 134 in both), B222 (all 134; 12 of them with DRAT) |
| P1', P2' for each pattern | B221 and B222, every clause of the program's input |
| H1, H2' | two dynamic programs (B220; route A2 version v5), each with a separate check of the fixed point inequality by inequality; B220: 1,710 states closed, 1,784 open; route A2: 5,552 and 5,756; same minimum 1/10 |
| patterns recognised only where they occur | B221 (29,641 stars, 5,349 of them made to fool a matcher with the old error), B222 (8,397 stars, each with one gluing turned or mirrored or one label changed), 0 false reports in both programs |
| completeness for small degree | B222, own lists: all 5, 22, 378, 1,787, 20,866 stars with F < 1/10 of degree 5, 7, 8, 9, 10 (up to symmetry; none of degree 6) are excluded |
| small degrees without any list | B222: own enumeration and own sign program, degrees 5, 7, 8, 9: no star with F < 3/25 (weights of the first table) survives |
| **this page alone, by a fresh reader** | **B224** (saw nothing else): own sign program 134 of 134 impossible (with (V); solver verdicts, no DRAT); own type table and own dynamic program: H1 and H2' with the same least totals; Lemma L', sections 3, 4, 5, 7 and 10 derived again; 5,098 real occurrences, none survives. Not checked by B224: rules (i) to (iii), R71, 12d <= 2V^2 - 7V, the number 684 of 2,200 |
| real shapes | B221: 4,610 occurrences of 130 patterns in 246 real shapes: in each one some allowed fact must be bad |

**What went wrong on the way (kept on purpose).** 11:50 PT: first "complete" table (109 patterns) was wrong: a program took a triangle glued on in a turned position for the same. Found by B220's independent program (a star of degree 28). 13:25 PT: B222 found that the parity rule was used against P2' for three patterns; repaired, and then avoided completely (this list).
**Weak spots a human reader should look at first.** (B224 has read these four; no gap was found except the missing text on vector relations.) (1) Section 6 (P): from geometry to clauses. (2) Lemma L' for edges of very high degree. (3) H2' and open ends. (4) The tests on real shapes say little for degree >= 7, because no real star of such a degree had all its facts right.

## 9. The 134 patterns
Columns: number | ring corners | tetrahedra (a,b,c,d in circular order; ac a side of the fan at q, bd of the fan at p) | objects. `S c c'` = c and c' are neighbours on the ring, so p q c c' is a surface tetrahedron. A mark p3(2,4) also gives the ring sides 2 3 and 3 4. A pair of corners that is a side of a listed triangle in both fans is a ring side as well (the two fans have no inner side in common; B220's program uses this, B224's did without it). No other ring sides are given; between other corners unnamed ring corners may lie.
`surf-p0.1.4` = 0 1 4 is a clean triangle of the fan at p and p 0 1 4 is a surface tetrahedron (so its sign is positive: kind 5 or X). Every listed triangle is a free triangle of the tree. Every triangle that is glued inside the pattern follows from the tetrahedra; free triangles that are not listed carry no condition.
A surface tetrahedron p q c c' enters with its positive sign only if a listed triangle contains c and c' (P2').
`p1.2.4:*` = triangle 1 2 4 of the fan at p, kind * any clean, 5, X, 1@c = pattern (1) with positive corner c; `mark-p3(2,4)` = p3 has degree 3, ring neighbours 2 and 4. All turnings, reversals and the exchange of p and q are included.
```
0 | 5 | 0,1,3,4 3,4,1,2 | p4.1.2:* q3.1.2:* mark-p3(2,4) mark-p0(4,1)
1 | 5 | 0,1,3,4 3,4,1,2 | p4.1.2:* q3.1.2:* q0.1.3:* q0.3.4:5 mark-p3(2,4)
2 | 5 | 0,1,3,4 2,3,0,1 | q2.0.1:* mark-p2(1,3) surf-p0.1.4 surf-p1.3.4
3 | 5 | 0,1,3,4 0,1,2,3 | q0.3.4:5 q0.2.3:* mark-q1(0,2) mark-p0(4,1)
4 | 5 | 0,1,3,4 2,3,0,1 | q2.0.1:* mark-p0(4,1) surf-p2.3.1 surf-p1.3.4
5 | 5 | 0,1,3,4 0,1,2,3 | q0.2.3:* mark-p0(4,1) surf-q0.3.4 surf-q0.1.2
6 | 5 | 0,1,2,3 0,1,3,4 | p1.3.4:1@1 mark-q1(0,2) surf-q0.2.3 surf-q0.3.4
7 | 5 | 0,2,3,4 0,1,2,4 | q0.2.3:1@0 mark-p3(2,4) surf-p0.1.4 surf-p1.2.4
8 | 6 | 0,1,2,5 0,2,4,5 4,5,2,3 | p5.2.3:* p1.2.5:* mark-p0(5,1) mark-p4(3,5) mark-q5(4,0)
9 | 6 | 0,1,4,5 4,5,1,3 1,2,3,5 | p2.3.5:* p1.2.5:* mark-p0(5,1) mark-p4(3,5) mark-q5(4,0)
10 | 6 | 0,1,4,5 0,1,2,4 2,3,4,1 | mark-q5(4,0) mark-q3(2,4) surf-q0.2.4
11 | 6 | 0,1,4,5 4,5,1,3 3,5,1,2 | p4.5.3:* p0.1.5:* q0.1.4:* mark-q2(1,3) mark-q5(4,0) surf-p3.5.2
12 | 6 | 0,1,4,5 4,5,1,3 2,3,4,1 | q2.4.1:* q0.4.5:* mark-p0(5,1) surf-p2.3.1 surf-p5.1.3
13 | 6 | 0,1,4,5 4,5,1,2 4,5,2,3 | q4.2.3:* q4.1.2:* q0.1.4:* p5.1.2:1@5 mark-q5(4,0) mark-p4(3,5)
14 | 6 | 0,1,2,5 5,1,2,4 2,3,4,1 | q5.2.4:* q0.2.5:* mark-q1(0,2) mark-q3(2,4) mark-p2(1,3)
15 | 6 | 0,1,4,5 0,1,2,4 2,3,4,1 | q0.4.5:5 p3.4.1:* mark-q3(2,4) mark-p0(5,1) surf-q0.1.2
16 | 6 | 0,1,4,5 4,5,1,2 4,5,2,3 | q4.1.2:* q4.2.3:* mark-p4(3,5) mark-p0(5,1) mark-q5(4,0)
17 | 6 | 0,1,2,3 2,3,5,0 4,5,2,3 | p1.2.3:* p0.1.3:* p3.5.0:* q2.5.0:* mark-p4(3,5) mark-q3(2,4)
18 | 6 | 0,1,2,3 0,1,3,5 3,4,5,1 | q0.3.5:* p1.2.3:* mark-q1(0,2) mark-q4(3,5) mark-p0(5,1)
19 | 6 | 0,1,3,5 1,2,3,5 3,4,5,2 | q1.2.3:* p4.5.2:* surf-q0.1.3 surf-q0.3.5 mark-q4(3,5) mark-p3(2,4)
20 | 6 | 0,1,3,5 2,3,0,1 5,1,3,4 | p1.3.4:* p0.1.5:* q5.3.4:* mark-p2(1,3) mark-q1(0,2) surf-p5.1.4
21 | 6 | 0,1,2,4 3,4,0,2 3,4,5,0 | p4.5.0:* p0.1.4:* p1.2.4:X q3.0.2:* mark-p3(2,4) mark-q4(3,5)
22 | 6 | 0,1,2,3 0,1,3,5 3,4,5,1 | q0.3.5:X p1.2.3:* mark-q4(3,5) surf-q0.2.3 surf-p3.4.1
23 | 6 | 0,1,2,5 0,2,4,5 4,5,2,3 | p1.2.5:* q0.2.4:* mark-p0(5,1) mark-q5(4,0) mark-q3(2,4)
24 | 6 | 0,1,3,5 1,2,3,5 3,4,5,2 | p1.2.5:* p4.5.2:* q1.2.3:* q0.1.3:* q0.3.5:* q3.4.5:* mark-p3(2,4)
25 | 6 | 0,1,2,5 3,5,0,2 4,5,0,3 | p1.2.5:* p4.5.3:* mark-p0(5,1) surf-q3.0.2 surf-p3.5.2 mark-q5(4,0)
26 | 6 | 0,1,4,5 4,5,1,3 3,5,1,2 | q0.1.4:* p4.5.3:* p5.1.2:X mark-q5(4,0) mark-p0(5,1) surf-p3.5.2
27 | 6 | 0,1,2,5 5,1,2,4 3,4,5,2 | p1.2.4:* surf-q0.1.2 surf-q0.2.5 surf-q3.5.2 mark-p3(2,4)
28 | 6 | 0,1,2,3 0,1,3,5 5,1,3,4 | p1.2.3:* p1.3.4:* surf-q0.2.3 surf-q0.3.5 surf-q5.3.4
29 | 6 | 0,1,4,5 0,1,3,4 0,1,2,3 | p1.2.3:* p1.3.4:* p1.4.5:X q0.3.4:* mark-p0(5,1) mark-q1(0,2)
30 | 6 | 0,1,2,3 3,4,0,1 3,4,5,0 | q3.5.0:X p1.2.3:* mark-q4(3,5) surf-q0.2.3 surf-p3.4.1
31 | 6 | 0,2,3,5 1,2,3,0 3,4,5,2 | p0.2.5:* mark-q2(1,3) mark-p1(0,2) surf-p3.4.2 surf-p4.5.2
32 | 6 | 0,1,3,5 3,5,1,2 5,2,3,4 | S 4 5 p5.1.2:* p2.3.4:* surf-q0.3.5 mark-p0(5,1) surf-p5.2.4
33 | 6 | 0,1,3,5 3,4,5,1 1,2,3,4 | q0.3.5:* mark-p0(5,1) surf-p4.5.1 surf-p1.2.4 surf-p2.3.4
34 | 6 | 0,1,4,5 4,5,1,3 2,3,4,1 | S 1 2 surf-q0.4.5 mark-p0(5,1) surf-p5.1.3 surf-q2.4.1
35 | 6 | 0,1,2,3 3,4,0,1 3,4,5,0 | p1.2.3:* q3.4.5:* surf-q0.2.3 surf-p3.4.1 surf-q3.4.5 surf-q3.5.0
36 | 6 | 0,2,3,5 0,3,4,5 0,1,2,5 | p2.3.5:* mark-q5(4,0) surf-p3.4.5 mark-p0(5,1) surf-p1.2.5
37 | 6 | 0,1,2,5 2,3,5,1 4,5,2,3 | p4.5.3:* q0.2.5:* mark-q3(2,4) surf-p2.3.1 surf-p3.5.1
38 | 6 | 0,1,3,5 3,5,1,2 3,4,5,2 | S 4 5 p5.1.2:* surf-q0.3.5 mark-p0(5,1) surf-q3.1.2 surf-p4.5.2
39 | 7 | 0,1,5,6 5,6,1,4 2,4,5,1 3,4,5,2 | p6.1.4:X q0.5.6:* q0.1.5:1@5 q2.5.1:* q3.5.2:* q3.4.5:* mark-p5(4,6)
40 | 7 | 0,1,5,6 5,6,1,4 5,1,3,4 5,1,2,3 | p6.1.4:X q0.5.6:* q0.1.5:1@5 q5.1.2:* q5.2.3:* q5.3.4:* mark-p5(4,6)
41 | 7 | 0,1,5,6 5,6,1,4 1,2,4,6 2,3,4,6 | p5.6.4:* p1.2.6:* mark-q6(5,0) mark-q3(2,4) mark-p0(6,1) surf-q5.1.4
42 | 7 | 0,1,5,6 5,6,1,4 1,3,4,6 3,6,1,2 | q5.1.4:* p3.4.6:* p5.6.4:* mark-q6(5,0) mark-q2(1,3) mark-p0(6,1)
43 | 7 | 0,1,3,6 3,6,1,2 3,4,6,2 6,2,4,5 | q3.1.2:* mark-p3(2,4) mark-p0(6,1) mark-q5(4,6) surf-p6.2.5 surf-q0.3.6
44 | 7 | 0,1,2,6 6,1,2,4 5,6,2,4 2,3,4,1 | q5.2.4:* q5.6.2:* q0.2.6:X mark-q1(0,2) mark-q3(2,4) mark-p2(1,3)
45 | 7 | 0,1,5,6 5,6,1,4 5,1,3,4 5,1,2,3 | S 1 2 q0.5.6:* mark-q4(3,5) mark-p0(6,1) surf-q5.2.3 surf-q5.1.2 surf-p6.1.4
46 | 7 | 0,1,2,6 2,3,6,1 2,3,4,6 5,6,2,4 | p3.4.6:* q0.2.6:X q0.1.2:* mark-p2(1,3) mark-p5(4,6) mark-q3(2,4)
47 | 7 | 0,3,4,6 4,0,2,3 1,2,4,0 4,5,6,3 | q1.2.4:* q1.4.0:* q0.4.6:X mark-q5(4,6) mark-q3(2,4) mark-p4(3,5)
48 | 7 | 0,1,5,6 0,1,2,5 3,5,0,2 5,2,3,4 | mark-q6(5,0) mark-q4(3,5) surf-q3.5.0
49 | 7 | 0,1,5,6 5,6,1,4 2,4,5,1 3,4,5,2 | S 1 2 q0.5.6:* mark-q4(3,5) mark-p0(6,1) surf-q3.5.2 surf-q2.5.1 surf-p6.1.4
50 | 7 | 0,1,5,6 5,6,1,4 5,1,2,4 3,4,5,2 | q5.1.2:* q0.1.5:* q0.5.6:* mark-p5(4,6) mark-p3(2,4) mark-q4(3,5)
51 | 7 | 0,1,5,6 5,6,1,2 2,3,5,6 5,6,3,4 | p6.1.2:* p2.3.6:* p6.3.4:X mark-p5(4,6) mark-p0(6,1) mark-q6(5,0)
52 | 7 | 0,1,4,6 4,5,6,1 1,2,4,5 4,5,2,3 | q4.5.6:* q0.4.6:X q0.1.4:* q1.2.4:* p1.2.5:* mark-q3(2,4) mark-p4(3,5)
53 | 7 | 0,1,5,6 0,1,4,5 0,1,3,4 2,3,0,1 | q0.3.4:* q0.4.5:* q0.5.6:* mark-p0(6,1) mark-p2(1,3) mark-q1(0,2)
54 | 7 | 0,1,5,6 0,1,4,5 0,1,2,4 3,4,0,2 | p1.2.4:* q0.4.5:X q0.5.6:* mark-p0(6,1) mark-p3(2,4) mark-q1(0,2)
55 | 7 | 0,1,2,6 6,1,2,4 4,5,6,1 2,3,4,1 | q0.2.6:* p5.6.1:* mark-q3(2,4) mark-q5(4,6) mark-p2(1,3) surf-q0.1.2
56 | 7 | 0,1,5,6 0,1,4,5 0,1,2,4 2,3,4,1 | p2.3.1:5 p3.4.1:* p1.4.5:* p1.5.6:X q0.4.5:* mark-p0(6,1) mark-q1(0,2)
57 | 7 | 0,1,5,6 0,1,2,5 5,1,2,3 4,5,2,3 | S 4 5 q0.1.2:* mark-q6(5,0) surf-p1.5.6 surf-q0.1.2 surf-q0.2.5 surf-q4.5.2
58 | 7 | 0,1,2,6 2,5,6,1 5,1,2,4 2,3,4,1 | q0.1.2:* q0.2.6:X q2.5.6:* q5.2.4:* p5.1.4:* mark-q3(2,4) mark-p2(1,3)
59 | 7 | 0,3,4,5 4,0,2,3 1,2,4,0 0,3,5,6 | S 0 1 q0.4.5:X p3.5.6:* surf-q1.4.0 mark-q6(5,0) surf-p0.3.6
60 | 7 | 0,1,4,6 1,3,4,6 2,3,4,1 4,5,6,3 | q0.1.4:* q0.4.6:* q4.5.6:* mark-p4(3,5) mark-p2(1,3) mark-q3(2,4)
61 | 7 | 0,3,4,6 2,3,4,0 2,3,0,1 4,5,6,3 | p5.6.3:* p0.3.6:* p3.0.1:X mark-p2(1,3) mark-p4(3,5) mark-q3(2,4)
62 | 7 | 0,1,2,6 2,4,6,1 3,4,6,2 5,6,3,4 | p3.4.2:* q5.6.3:* surf-q0.2.6 surf-p0.1.6 surf-p4.6.1 mark-q4(3,5) mark-p5(4,6)
63 | 7 | 0,1,4,6 1,2,4,6 3,4,1,2 6,2,4,5 | q0.4.6:X q0.1.4:* p1.2.6:* mark-q2(1,3) mark-q5(4,6) mark-p3(2,4)
64 | 7 | 0,1,2,6 4,6,0,2 5,6,0,4 2,3,4,6 | p0.1.6:* surf-p1.2.6 mark-q6(5,0) mark-p5(4,6) mark-q3(2,4) surf-p2.3.6
65 | 7 | 0,4,5,6 3,4,5,0 3,4,0,2 1,2,3,0 | p0.4.6:* surf-q0.5.6 surf-q3.5.0 surf-p4.0.2 surf-q1.3.0 mark-p1(0,2)
66 | 7 | 0,4,5,6 3,4,5,0 3,4,0,2 1,2,3,0 | p0.4.6:* surf-q0.5.6 surf-q3.5.0 mark-p3(2,4) surf-p4.0.2 surf-q1.3.0 surf-p1.2.0
67 | 7 | 0,1,2,6 2,3,6,1 2,3,4,6 6,3,4,5 | p6.3.5:* surf-q0.2.6 surf-p0.1.6 surf-p3.6.1 surf-q2.3.4 surf-q2.4.6 surf-q6.4.5
68 | 7 | 0,1,4,6 4,6,1,2 2,3,4,6 4,5,6,3 | q0.1.4:* mark-p0(6,1) surf-p6.1.2 surf-p2.3.6 surf-p4.5.3 surf-p5.6.3
69 | 7 | 0,1,3,6 3,6,1,2 3,4,6,2 6,2,4,5 | S 5 6 p3.4.2:* surf-q0.3.6 mark-p0(6,1) mark-q2(1,3) surf-p6.2.5 surf-p2.4.5
70 | 7 | 0,1,2,6 2,4,6,1 3,4,6,2 3,4,5,6 | S 5 6 q0.1.2:* mark-p0(6,1) surf-p4.6.1 surf-p4.5.6
71 | 7 | 0,1,4,6 0,1,2,4 3,4,0,2 6,1,4,5 | surf-q0.4.6 mark-q1(0,2) surf-q3.4.0 mark-p3(2,4) surf-q6.4.5 surf-p1.4.5
72 | 7 | 0,1,3,6 3,6,1,2 3,5,6,2 3,4,5,2 | surf-q0.3.6 mark-p0(6,1) surf-p6.1.2 surf-p5.6.2 mark-p3(2,4) surf-p4.5.2
73 | 7 | 0,1,5,6 5,6,1,2 2,4,5,6 2,3,4,6 | q0.1.5:1@5 mark-p0(6,1) surf-p6.1.2 surf-p4.5.6 surf-p2.3.6 surf-p3.4.6
74 | 7 | 0,1,5,6 5,6,1,2 1,2,4,5 4,5,2,3 | S 5 6 surf-p5.6.2 mark-p4(3,5) surf-p5.2.3
75 | 7 | 0,2,3,6 4,6,0,3 5,6,0,4 2,6,0,1 | q2.0.1:5 q0.2.3:* q4.0.3:* q5.0.4:X p4.6.3:* mark-q6(5,0) mark-p0(6,1)
76 | 7 | 0,1,2,6 2,3,6,1 2,3,4,6 6,3,4,5 | p0.1.6:* surf-q0.2.6 surf-p3.6.1 mark-q3(2,4) surf-q2.4.6 surf-q6.4.5 surf-p6.3.5
77 | 7 | 0,1,2,5 0,1,5,6 2,3,5,1 2,3,4,5 | p2.3.1:* p3.4.5:* surf-q0.2.5 surf-q0.5.6 surf-p1.5.6 surf-p3.5.1 surf-q2.4.5
78 | 7 | 0,2,5,6 1,2,5,0 2,3,5,6 2,3,4,5 | S 1 2 S 2 3 surf-q1.2.5 surf-q2.3.4 surf-q2.4.5
79 | 7 | 0,1,5,6 0,1,2,5 2,3,5,1 2,3,4,5 | p3.4.5:* surf-q0.5.6 surf-p1.5.6 mark-q1(0,2) surf-q0.2.5 mark-p2(1,3) surf-q2.4.5
80 | 7 | 0,1,5,6 5,6,1,4 3,4,5,1 1,2,3,4 | S 1 2 surf-q0.5.6 mark-p0(6,1) surf-p6.1.4 surf-p1.2.4
81 | 7 | 0,3,5,6 0,1,3,6 0,1,2,3 3,4,5,6 | q0.3.5:* p4.5.6:* surf-p1.3.6 surf-q0.2.3 surf-p1.2.3 mark-q4(3,5) surf-p3.4.6
82 | 7 | 0,1,3,6 3,6,1,2 6,2,3,4 6,2,4,5 | S 5 6 p2.4.5:* surf-q0.3.6 mark-p0(6,1) mark-q2(1,3) surf-q6.3.4 surf-p6.2.5
83 | 7 | 0,1,2,4 0,2,3,4 3,4,5,0 5,6,0,4 | q3.4.5:* surf-p0.1.4 surf-p1.2.4 mark-p3(2,4) surf-q3.5.0 surf-p5.6.4 surf-p6.0.4
84 | 7 | 0,1,5,6 5,6,1,4 5,1,3,4 3,4,1,2 | p4.1.2:* surf-q0.1.5 mark-p0(6,1) surf-p5.6.4 surf-q5.1.3 surf-q3.1.2
85 | 8 | 0,1,6,7 6,7,1,3 2,3,6,1 2,3,4,6 4,5,6,3 | S 6 7 p7.1.3:* p4.5.3:* mark-q5(4,6) surf-q2.6.1 surf-q2.4.6 surf-p6.7.3
86 | 8 | 0,1,2,7 2,3,7,1 2,3,4,7 4,5,7,3 4,5,6,7 | S 0 7 surf-q0.2.7 mark-q3(2,4) surf-q2.4.7 surf-p5.7.3 surf-q4.6.7 mark-p6(5,7)
87 | 8 | 0,1,3,7 3,7,1,2 3,4,7,2 3,4,5,7 7,4,5,6 | S 0 7 p7.4.6:* surf-q0.3.7 surf-q3.4.5 surf-q3.5.7 mark-q6(5,7)
88 | 8 | 0,1,2,5 3,5,0,2 4,5,0,3 5,6,0,1 5,6,7,0 | S 4 5 surf-q4.5.0 mark-q6(5,7) surf-q5.7.0
89 | 8 | 0,1,6,7 6,7,1,5 4,5,6,1 4,5,1,3 1,2,3,5 | S 1 2 surf-q0.6.7 mark-p0(7,1) surf-p7.1.5 surf-p1.2.5
90 | 8 | 0,5,6,7 0,4,5,7 3,4,5,0 3,4,0,2 1,2,3,0 | S 7 0 surf-p0.4.7 surf-q3.5.0 mark-p3(2,4) surf-p4.0.2 surf-q1.3.0 surf-p1.2.0
91 | 8 | 0,1,2,7 2,4,7,1 3,4,7,2 5,7,3,4 6,7,3,5 | S 6 7 q0.1.2:* mark-p0(7,1) surf-p4.7.1 surf-q3.7.2 surf-q6.7.3
92 | 8 | 0,1,2,3 2,3,4,0 4,5,0,3 4,5,6,0 0,5,6,7 | S 0 1 p0.5.7:* surf-p0.1.3 surf-p4.5.3 surf-p5.0.3 surf-q4.5.6 surf-q4.6.0 surf-q0.6.7
93 | 8 | 0,1,2,3 0,1,3,7 3,4,7,1 3,4,6,7 3,4,5,6 | S 2 3 surf-q0.2.3 surf-q0.3.7 surf-q3.6.7 mark-q4(3,5) surf-q3.5.6
94 | 8 | 0,1,5,7 0,1,2,5 5,1,2,4 2,3,4,1 6,7,0,5 | S 5 6 mark-q1(0,2) surf-q0.2.5 surf-q5.2.4 surf-p5.1.4 mark-p2(1,3) surf-p3.4.1 surf-q6.0.5
95 | 8 | 0,1,2,7 0,2,3,7 3,4,7,2 3,4,5,7 7,4,5,6 | S 7 0 surf-q0.3.7 surf-p3.4.2 surf-q3.4.5 surf-q3.5.7 surf-q7.5.6 surf-p7.4.6
96 | 9 | 0,1,7,8 7,8,1,3 2,3,7,1 2,3,5,7 3,4,5,7 7,4,5,6 | q0.7.8:* mark-p2(1,3) mark-p0(8,1) mark-q6(5,7) surf-p7.8.3 surf-q2.5.7
97 | 9 | 0,1,4,8 4,8,1,2 2,3,4,8 4,5,8,3 4,5,6,8 8,5,6,7 | S 0 8 p8.5.7:* surf-q0.4.8 surf-q4.5.6 surf-q4.6.8 mark-q7(6,8)
98 | 9 | 0,1,3,8 3,8,1,2 3,4,8,2 3,4,5,8 5,6,8,4 5,6,7,8 | S 0 8 surf-q0.3.8 mark-q4(3,5) surf-q3.5.8 surf-p6.8.4 surf-q5.7.8 mark-p7(6,8)
99 | 9 | 0,1,2,8 5,8,0,2 5,8,2,3 5,8,3,4 5,6,8,4 8,4,6,7 | S 8 0 surf-q5.8.0 surf-p8.3.4 mark-p5(4,6) mark-q7(6,8) surf-p8.4.7
100 | 9 | 0,1,3,8 7,8,0,3 7,8,3,6 5,6,7,3 5,6,3,4 3,8,1,2 | S 2 3 p6.3.4:* surf-p7.8.6 surf-p8.3.6 surf-q5.6.7 surf-q5.7.3 surf-q5.3.4 surf-p3.8.2
101 | 9 | 0,1,7,8 0,1,4,7 4,6,7,1 4,5,6,1 4,5,1,2 1,2,3,4 | S 0 1 S 1 2 surf-q0.1.4 surf-q1.2.3 surf-q1.3.4
102 | 9 | 0,1,2,3 8,0,2,3 2,3,4,8 4,5,8,3 4,5,6,8 7,8,4,6 | S 7 8 surf-p0.1.3 mark-p2(1,3) surf-q8.0.2 surf-p8.0.3 mark-q3(2,4) surf-q2.4.8 surf-q7.8.4
103 | 9 | 0,3,4,8 5,8,0,4 7,8,0,5 7,8,5,6 3,8,0,2 0,1,2,8 | p3.8.2:* p3.4.8:X p5.8.4:5 p8.5.6:X q5.0.4:5 mark-p7(6,8) mark-p0(8,1) mark-q8(7,0) mark-q1(0,2)
104 | 10 | 0,3,4,6 5,6,0,4 5,6,7,0 7,8,0,6 7,8,9,0 0,2,3,6 0,1,2,6 | S 0 1 q7.9.0:* surf-p7.8.6 surf-p8.0.6 mark-p9(8,0) surf-p0.1.6
105 | 5 | 0,1,2,4 2,3,4,1 | p2.3.1:* surf-q0.1.2 surf-q0.2.4 surf-q2.3.4
106 | 7 | 0,1,2,6 2,3,6,1 2,3,5,6 2,3,4,5 | p3.4.5:* p3.5.6:* surf-p1.3.6 surf-q0.2.6 surf-p2.1.3 surf-q3.2.4 mark-q1(0,2)
107 | 7 | 0,4,5,6 3,4,5,0 0,1,3,4 1,2,3,4 | p4.5.6:* p1.2.4:* p0.4.6:* p0.1.4:* surf-q0.3.5 mark-p3(2,4) surf-q4.3.5
108 | 7 | 0,1,3,6 3,5,6,1 3,4,5,1 1,2,3,4 | S 0 1 q1.2.3:* surf-p1.2.4 p1.5.6:* surf-q0.3.6 surf-q0.1.3 surf-q3.5.6
109 | 7 | 0,2,5,6 1,2,5,0 1,2,3,5 1,3,4,5 | p2.5.6:* q1.2.3:* surf-q0.5.6 surf-q0.1.5 surf-q1.4.5 mark-p4(3,5)
110 | 7 | 0,1,2,6 2,5,6,1 2,3,5,1 2,3,4,5 | q2.3.4:* surf-q2.5.6 surf-q0.2.6 q2.4.5:* surf-p2.1.3 mark-q1(0,2)
111 | 5 | 0,1,2,4 0,2,3,4 | q0.2.3:1@0 surf-p1.2.4 surf-p2.3.4 surf-p0.1.4
112 | 8 | 2,6,7,0 0,1,2,6 5,6,7,2 2,4,5,6 3,4,5,2 | p2.3.4:* surf-p1.2.6 surf-q2.5.7 surf-q2.3.5 q6.5.7:* mark-q1(0,2)
113 | 8 | 0,1,4,5 1,3,4,5 2,3,4,1 4,5,7,0 4,5,6,7 | q0.1.4:* q1.2.4:* q0.4.7:* q4.6.7:* surf-p4.3.5 mark-q3(2,4) mark-q5(4,6)
114 | 8 | 0,1,5,7 5,6,7,1 1,3,5,6 1,3,4,5 2,3,4,1 | S 0 1 surf-p1.3.6 surf-q0.1.5 mark-p2(1,3) q3.2.4:*
115 | 8 | 0,1,2,7 2,5,7,1 2,5,6,7 4,5,6,2 2,3,4,5 | p5.6.7:* surf-p1.5.7 p2.3.5:* q0.2.7:* surf-p4.3.5 surf-q5.4.6 mark-q1(0,2)
116 | 8 | 0,1,5,7 5,6,7,1 0,1,2,5 2,3,5,1 2,3,4,5 | S 5 6 surf-p1.5.6 p3.4.5:* surf-q0.2.5 surf-q2.4.5 mark-p2(1,3) q1.0.2:*
117 | 7 | 0,2,3,6 3,4,6,2 3,4,5,6 1,2,3,0 | surf-q0.1.3 surf-q0.3.6 surf-q3.5.6 mark-q2(1,3) mark-q4(3,5)
118 | 6 | 1,2,5,0 1,2,4,5 2,3,4,5 | surf-p3.4.5 surf-p2.3.5 surf-p0.2.5 mark-p1(0,2)
119 | 8 | 0,1,2,7 0,2,6,7 2,5,6,7 4,5,6,2 2,3,4,5 | q2.3.4:* surf-p2.5.7 surf-p1.2.7 surf-p2.3.5 surf-p6.5.7 q1.0.2:*
120 | 7 | 0,1,2,6 2,5,6,1 2,3,5,1 2,3,4,5 | p0.1.6:* surf-p1.5.6 surf-q2.4.5 surf-p2.1.3 mark-q3(2,4) surf-q1.0.2
121 | 7 | 1,2,5,0 0,2,5,6 1,2,3,5 1,3,4,5 | p3.4.5:* p2.5.6:* surf-p2.3.5 surf-q0.1.5 surf-q1.4.5 surf-q0.5.6
122 | 7 | 0,1,3,6 0,3,5,6 0,3,4,5 0,1,2,3 | S 3 4 surf-p1.3.6 surf-q0.3.4 mark-p2(1,3) q1.0.2:*
123 | 7 | 1,2,6,0 1,2,5,6 1,2,3,5 3,4,5,2 | q1.3.5:1@3 surf-p2.4.5 surf-q1.5.6 mark-p1(0,2) mark-p3(2,4) surf-q2.1.3
124 | 7 | 0,1,2,5 0,2,4,5 2,3,4,5 4,5,6,0 | p0.5.6:* p2.3.5:* surf-p1.2.5 surf-p4.3.5 surf-q5.4.6 mark-q1(0,2)
125 | 7 | 0,2,3,6 1,2,3,0 3,4,6,2 4,5,6,2 | p0.2.6:* p2.5.6:* surf-p0.1.2 p2.4.5:* mark-p3(2,4) surf-q2.1.3
126 | 7 | 0,1,5,6 1,4,5,6 3,4,5,1 1,2,3,4 | surf-p1.4.6 surf-p1.2.4 p0.1.6:* q1.2.3:* surf-q0.1.5 surf-p5.4.6
127 | 8 | 0,1,2,3 0,1,3,7 0,3,6,7 3,5,6,7 4,5,6,3 | p3.4.5:* p1.2.3:* surf-p3.5.7 surf-p1.3.7 surf-q3.4.6 surf-q0.3.6 surf-q0.2.3
128 | 8 | 2,6,7,0 0,1,2,6 2,3,6,1 2,3,4,6 4,5,6,3 | S 6 7 surf-q2.4.6 surf-q2.6.7 surf-q0.2.7 surf-p2.1.3 mark-q5(4,6)
129 | 8 | 0,1,2,3 0,1,3,7 0,3,6,7 3,5,6,7 3,4,5,7 | S 3 4 p5.6.7:* p1.2.3:* surf-p3.4.7 surf-p1.3.7 surf-p4.5.7 surf-q0.3.6 surf-q0.2.3
130 | 7 | 2,5,6,0 0,1,2,5 2,3,5,1 3,4,5,1 | p0.1.5:X p1.4.5:* p0.5.6:* surf-q2.5.6 surf-q3.4.5 surf-q2.3.5
131 | 6 | 0,1,2,3 2,3,4,0 0,3,4,5 | surf-p0.1.3 surf-p0.3.5 surf-p1.2.3 surf-p4.3.5
132 | 8 | 2,6,7,0 0,1,2,6 2,3,6,1 2,3,4,6 4,5,6,3 | S 6 7 p3.5.6:* surf-q2.4.6 surf-q4.5.6 surf-q2.6.7 surf-q0.2.7 surf-p2.1.3
133 | 9 | 0,1,2,7 2,7,8,0 4,7,8,2 2,3,4,7 6,7,8,4 4,5,6,7 | p3.4.7:* p2.3.7:* p5.6.7:* p4.5.7:* mark-p8(0,7) surf-q7.6.8 mark-q1(0,2)
```

## 10. The lemma on sides with a negative tetrahedron (text of B222, section 2)
**Setting.** A real star, W its tree. For a ring side s = cc' the tetrahedra of W at s form a chain; one end tetrahedron holds the triangle of F_q on s, the other the triangle of F_p on s (they may be the same tetrahedron); every glued triangle of the chain holds s. Call s *bad* if the surface tetrahedron p q c c' is negative.
Z1 = tetrahedra of W with an unclean fan triangle. For a tetrahedron outside Z1 write its label: true kinds, true surface bits, true signs of p+t, q+t on glued triangles, true sides, **but a bad ring side is written "side of the p-fan, negative towards its p-face" (label 2 of star.cpp; label P with the reversed sign in A2)**.
Z2 = tetrahedra outside Z1 whose label is excluded by the table of one tetrahedron. Z3 = the tetrahedra of a largest family of disjoint occurrences of listed patterns that avoid Z1 and Z2. Z = Z1 + Z2 + Z3.
> **Lemma.** (a) Both ends of the chain of a bad side are in Z1. (b) Each tetrahedron of Z2 has a bad fact that satisfies P1' and P2'; so Z2 is charged by Lemma L' like a pattern with s0 = 1. (c) Each connected part of W without Z, with these labels and o open ends, is one of the objects of the open run, with the same weight. Hence H2' holds for it.

*Proof.* (a) Let t = cc'x be a fan triangle on s, say at (p,q). In the five-set p+q+t the face opposite x is p q c c', a surface tetrahedron, so lambda_x is its sign: minus. So the pattern is not (5); if it is (1), this negative face lies on the border, so the pair is not clean.
(b) What does the table use for a tetrahedron T of W? The facts of T with P1' and P2', and the sign of p q x y at each side as written in the label. The written signs are true: at a good ring side the sign is plus, at a bad one minus, at an inner side it is read from the fan triangle for which the side is negative (exactly one of the two, because their third corners lie on different sides of the hyperplane p q c c'; this needs no clean triangle).
So if all facts of T that satisfy P1', P2' were good, the real signs would be a solution. Hence one is bad. A side with own (clean) fan triangle is positive by (a). The exclusions that use a side without own fan triangle therefore use a true statement about a label, not a fact that must be charged.
(c) Let T be a tetrahedron of the part and s a bad side of T. By (a) T is no end of the chain, so both faces of T at s are glued in W (to a tetrahedron of the part, or open).
 1. *Kinds and weights.* No border triangle of T contains s. So kinds, bits and weights of all fan triangles of the part are unchanged.
 2. *The type is allowed as a production.* A side of the p-fan needs a glued q-face at it: true. The sign choice is allowed because T is not in Z2.
 3. *Glued triangles.* In a glued triangle t of T at s the diagonal of the neighbour is a side x of t; x is a real inner side, so x is not s and is not relabelled. So the entry data (which side is the diagonal, its sign, the label of the third side) are real, and only the third side can be s. The neighbour, if it is in the part, is in the same chain and writes the same label for s; so both sides of the gluing agree.
 4. *Several bad sides.* Relabelling at one side touches only the label of that side; 1 to 3 hold for each side by itself. A glued triangle has a real inner side x, so not both of its other sides than the own diagonal can be ring sides.
 5. *Ends.* The run has an open end for every one of the 80 entry states (label of the third side, two signs of sides, two signs p+t, q+t), with empty memory, cost D. In the real star the chain of s runs into Z1 at both ends, so no part would have to close there with a side of the p-fan that has no diagonal.
 6. *No pattern appears.* A pattern asks for border triangles, kinds, bits, glued triangles with a given diagonal, and ring sides. The first four are unchanged, a ring side is lost. So a pattern present after relabelling was present before; but Z3 is a largest family, so none is left. (A2's rows: every set of allowed side labels contains R, and fixed signs stand only on sides of own fan triangles, which are never bad outside Z1.)
 7. *Small cases.* k = 4: the only tetrahedron is in Z1. A part of one tetrahedron with 1 to 4 open ends is a root form of the open run. If Z is empty there is no bad side, and H1 is used. QED
**Consequences.** Number of open ends <= 4|Z|, so B217 4.4 / B218 go through with |Z| <= s0 nu + c, nu counting listed patterns and excluded single tetrahedra together.
**Test.** lab6/star.cpp has a sixth side label "ring side with p q c c' negative, both faces glued or open", with the reversed sign, carried along the chain (414 more productions; ring sides asked for by patterns still count as present). Results: 137 table: closed 12/100, open (D = 20) 12/100; final2: closed 1/10, open 1/10; all FIXED, the same least totals as without the label. So the statement also holds directly with a free sign.

