# REPORT B441: P921 sections 3 to 6, second program for section 2, and part C
Cold reader, 2026-12-25. Own programs, exact unless marked. Pages read: P821 to P825 (P824, P825 in the parts cited), P860, P765, P742, P701, P724, P726, P727, P822, P823 (section 1), ledger sections 4 and 5; P801, P802, P743, P744 only in part. NOT available, so claims resting on them are NOT CHECKED: P653, P660, P665, P668, P677, P688, P692, P693, P862 (some have one ledger line, named below).

## 1. Part C settled: the largest circle-free part of the P822 members is LINEAR
f(m) = largest set of members A_(j-k)B_jC_k (j-k even; for odd m without (m,1), which is no triangle of the sphere) with no contradictory triple.
**3m-6 <= f(m) <= 3m-5 for every even m tested (lower bound) and all m >= 5 (upper bound, proof below).** With V = 3m: V-6 or V-5.
| m | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| f(m) | 7 | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 or 31 | 36 or 37 | 42 or 43 |
| status | exact | exact | exact | exact | exact | exact | exact | exact | >= found, <= proved | same | same |
m = 13, 15: at least 33, 39 (local search with the rule below), at most 34, 40. Local search at m = 18, 20, 24, 28, 32: 48, 54, 65, 78, 89, never above 3m-6.
**The other window (M = 0: 7, 10, 12, 16, 18, 24):** the number of contradictory triples is the same for M = 0 and M = 1 (tested m = 4 to 8, 10). For odd m that window counted the member (m,1); it lies in no contradictory triple, so 10 = 9+1, 16 = 15+1. No conflict.
**Rule (found from exact answers for m <= 12, then 0 errors in 56,812 new exact answers at m = 14; not proved).** Three members (j,k) are contradictory iff one, P = (p,r), has both numbers larger than both others Q = (a,b), R = (c,d); a-b < p-r <= c-d; and, with c1: r+a >= c+b, c2: p+d > c+b: (c1 or c2) if a<c and b>d, otherwise (c1 and c2).
**Explicit family, m even, 3m-6 members** (explicit3.py, fam(m,2)): on hub 0: (x,x) for x = 1,3,..,m-5 and x = m-4, m-3; hubs i = 4,..,m-4: (m-3,m-3-i),(m-2,m-2-i),(m-1,m-1-i); hub 2: (m-3,m-5),(m-2,m-4); hub m-2: (m-1,1),(m,2); hub -2: (m-5,m-3),(m-4,m-2),(m-3,m-1); hubs -i, i = 4,..,m-2: (m-1-i,m-1),(m-i,m). EXACT, all triples: m = 12, 16, 20. By the rule: all even m from 8 to 60.

### Lemma L and the upper bound, full proof (all m >= 3, all M >= 0; UNREVIEWED, by this reader)
Coordinates of P822: B_j = (1,-P_j,0,q^(2j-1)), C_k = (1,R_k,q^(2k),0), A_i = (0,0,1,q^(2i)), P_j = M+j, R_k = M+k, q = 4(M+m).
**Lemma L.** Let P = (p,r), R = (c,d) be members on the same hub, p-r = c-d = i, and Q = (a,b) a member on a smaller hub, i' = a-b < i, with d < b < r. Then P, Q, R have no common heights (so by the circle lemma they overlap in a circle).
*Proof.* Suppose they have; let y_P, y_Q, y_R be the linear functions, f = y_P-y_Q, g = y_R-y_Q, u = f-g = y_P-y_R, with coordinates f1..f4 etc. A function is > 0 at a corner of its first member that the second does not have, < 0 the other way round, 0 at a common corner. C_b is not a corner of P or R; C_r, C_d are not corners of Q; A_i is not a corner of Q.
(1) f(A_i) = f3+q^(2i)f4 > 0 and f(A_i') = f3+q^(2i')f4 < 0. As i' < i: f4 > 0, f3 < 0. In the same way g3 < 0.
(2) f(C_r) > 0 > f(C_b): (r-b)f2 > |f3|(q^(2r)-q^(2b)), so f2 > |f3|X, X = (q^(2r)-q^(2b))/(r-b).
(3) g(C_d) > 0 > g(C_b): g2 < |g3|Y, Y = (q^(2b)-q^(2d))/(b-d).
(4) u(A_i) = 0, so u3 = -q^(2i)u4. Put t = r-d = p-c >= 2. u(B_p) > 0 > u(B_c): t·u2 < (q^(2p-1)-q^(2c-1))u4. u(C_r) > 0 > u(C_d): t·u2 > -(q^(2r)-q^(2d))u3 = (q^(2p)-q^(2c))u4. Together (q^(2p)-q^(2c))u4 < (q^(2p-1)-q^(2c-1))u4, so u4 < 0. Hence D := |g3|-|f3| = u3 = q^(2i)|u4| > 0 and g2-f2 = -u2 > (q^(2p-1)-q^(2c-1))|u4|/t = D·Z/q with Z = (q^(2r)-q^(2d))/t.
(5) So |f3|X + D·Z/q < g2 < (|f3|+D)Y. But X >= Y (q^(2x) is convex in x), and Y < q^(2b) <= q^(2r-2), while Z/q >= q^(2r-1)(1-q^(-4))/t > 4q^(2r-2)(1-q^(-4)) > Y because t < m <= q/4. Contradiction. ∎
Check: 273 random cases with m up to 30, M = 0, 1, 5: all contradictory (exact).
**Theorem.** A set S of members with no contradictory triple has at most 3m-4 members; for m >= 5, at most 3m-5.
*Proof.* Call a member of S an *end* if it is the lowest or the highest member of S on its hub, else *inner*. If P0 = (a0,b) is inner on hub i, there are members of S on hub i with rows d < b < r; by Lemma L no member of S in row b lies on a smaller hub, so P0 is the leftmost member of row b. So each row has at most one inner member, and rows 1 and m have none: at most m-2 inner members.
m even: m-1 hubs, at most 2(m-1) ends, total 3m-4. m odd: hub -(m-1) has one place, the other m-2 hubs give at most 2 ends each: 2(m-2)+1+(m-2) = 3m-5.
m even, one less: hub -(m-2) has the places (1,m-1),(2,m) only. If (1,m-1) is in S, it is the leftmost of row m-1 and an end, so row m-1 has no inner member; if not, that hub has at most one end. Either way 3m-5. ∎
**Consequence for the project:** members of one convex shape have no contradictory triple, so **at the coordinates of P822 at most 3m-5 = V-5 (m >= 5) of these members can be faces of one convex shape, with any heights.** This replaces the bound C·n^(3/2) (Theorem P) of P822 section 8.3 and P825 section 3.3 for these members. It says nothing about other coordinates.
f(m) = 3m-6 exact for m = 5 to 10 by integer program (optimum), m = 11 by infeasibility of 28 members; it uses Lemma L as an extra condition; the plain program without it agrees for m = 4 to 8.

## 2. Second program for section 2
Definitions: T_8, N_8 from P860; U_k from P922; "two" = share of (corner, tetrahedron) pairs containing one of the two busiest edges; "cover" = edges chosen greedily until 90% of the tetrahedra are covered, /V; "stay" = share of triangles at which the flat edge (pair of opposite edges with the longest edges) is the same on both sides (my reading; it fits). Every sphere up to 4,000 tetrahedra passed: closed, edge pictures circles, corner pictures spheres, E-V = F.
| shape (V) | U_8/V² | T_8/V² | N_8/F | two | stay | cover |
|---|---|---|---|---|---|---|
| P822 rule 2 (24, 48, 138) | .014, .116, .301 | .215, .220, .222 | .86, .92, .97 | .67, .60, .54 | .60, .56, .53 | .63, .60, .60 |
| P822 rule 3 (16, 32, 64) | 0, .03, .10 | .41-.47, .16-.19, .17-.19 | 1, .77, .86 | .72, .65, .59 | .63, .70, .66 | .69, .69, .70 |
| striped P823 (14, 44, 134) | 0, .04, .19 | .47, .13-.18, .15-.16 | 1, .72, .88 | .76, .62, .55 | .63, .65, .56 | .64, .75, .73 |
| flips, own version (20, 40, 60) | .015, .18, .36 | .39-.52, .26-.38, .21-.36 | .93, .83, .76 | .56, .36, .26 | .57, .56, .56 | .95, 1.7, 2.45 |
| cyclic (12, 40, 140) | 0, 0, 0 | 0, 0, 0 | 0, 0, 0 | 1, 1, 1 | .89, .97, .99 | .67, .68, .68 |
| sewn, own choice of steps (12, 40, 140) | 0, .003, .011 | .23-.37, .02-.03, .003 | .63, .08, .02 | .83, .71, **.67** | .75, .89, .96 | .67, .70, .69 |
| two polygons (12, 40, 128) | 0, 0, 0 | .50, 0, 0 | 1, 0, 0 | 1, 1, 1 | -, 1, 1 | .50, .45, .45 |
(Two values: degree < 8 and <= 8.)
**Beside P921.** P822: T_8 .22, N_8 .97, two .54, cover .60 agree; U_8 .31 against my .30: U_k is not well defined when edges tie; over all tie choices tried V = 138 gives .288 to .337. **Disagreements:** (1) "two busiest neighbours": dense convex "0.77-1.0" is not a range for all sewn shapes: ten sewn shapes with random steps give .66 to .73 at V = 40, 100, 140. P822 at V = 48 has .60, so this row separates less than the page says. (2) N_8/F of dense convex shapes "falls to 0.02-0.23": it is 0 for cyclic and two polygons. (3) The striped spheres are in the shape list but not in the U_8 row; they grow too, only to .19. (4) U_8 "0.02" is not the value at the smallest P822 sphere (V = 9: 0). Not done: R66, P762 shapes, P743 convex shapes, grids, broken borders ("far"), clusters.
**Table D, P822.**
| row | P921 | mine |
|---|---|---|
| contradictory triples, m = 4..10 | 3.6, 5.5, 5.4, 6.1, 5.9, 6.3, 6.2 % | 2/56, 12/220, 44/816, 123/2024, 293/4960, 622/9880, 1211/19600 = the same |
| m = 12 | 7.5% (sample of 400) | **6.34%** (3782 of 59640, all). m = 11, 14, 16: 6.43, 6.45, 6.54% |
| smallest contradictory set | 3 | agree (a pair is never contradictory, pair lemma) |
| largest family | 7, 9, 12, 15, 18, 21, 24 | the same numbers; **the reading V^(3/2) is WRONG** |
| common heights up to m = 8 | yes | agree (families of the same size; models checked exactly) |
| m = 9, 10: "the one found has none" | none | m = 9: five of my families have none, six undecided (time limit). **m = 10: two of four families with 24 members DO have common heights** |

## 3. Verdicts
### Section 3
| claim | verdict |
|---|---|
| triple contradictory iff seen as a circle from one viewpoint; convex shapes never have this | CORRECT (circle lemma) |
| "one circle at every second place of the board, all of the same form" | CORRECT AFTER REPAIR. 13, 25, 41, 85 = half of (m-3)² places of ONE form, {(j,k),(j,k+2),(j+3,k+3)} (= F1 of P825). All circles: 293, 1211, 3782, 22310 at m = 8, 10, 12, 16, of hundreds of forms |
| "no two sharing a fold" | WRONG for these circles: the one at (1,1) and the one at (1,3) both contain the triangle (1,3). True for the seven-fold sets of Theorem 2, which are 8, 18, 32, 72 |
| **"each viewpoint sees only a few of them"** | **WRONG for all circles.** Only true for the one form (best I found 3, 4, 5 of 13, 25, 41, above the page's 1, 3, 4 at every size). Counterexample below |
| "the damage is spread evenly", "every piece needs its own viewpoint" | WRONG as a conclusion |
| "every piece takes three members at two different A-corners" | WRONG in general: 89 of 293 (m = 8) and 12686 of 22310 (m = 16) circles use three |

**Counterexample (exact; coordinates of P822, M = 1, order (w,s,x,z)).** Viewpoint (a direction, w = 0) v = (0,-1,-q^(m+2),q). m = 8, q = 36, v = (0,-1,-36^10,36): sees **94 of 293** circles; m = 12, q = 52: 990 of 3782; m = 16, q = 68: 5355 of 22310 (24%). Second one: (0,1,-q^3,-q^(m+1)): 62, 850, 5002. Best viewpoints found: 20 of 44, 102 of 293, 381 of 1211, 1028 of 3782 at m = 6, 8, 10, 12. Example at m = 8 seen from the first: members (1,1),(1,3),(6,6).
Repair, new words: "There are 293, 1211, 3782, 22310 circles at m = 8, 10, 12, 16, about 6% of all triples. One viewpoint can see about a quarter of them. Only the circles of the smallest form are seen a few at a time."

### Section 4 (table 4)
| group | verdict |
|---|---|
| 1 | CORRECT AFTER REPAIR. Reason right for P824 (two faces, one minor), P825 N3, R70 (ledger). Not right for **P765** (corner removal IS the goal: group 4) and **P742** (needs an edge in order V tetrahedra, a new hard statement). "Pieces of <= 8 corners": right for R66 without coordinates; with coordinates a circle already fits on **7 corners** in P822. P701's sentence covers only private third points |
| 2 | CORRECT AFTER REPAIR. P823, P860 (turning), line shellings: right. Delete "one viewpoint sees only a few circles". P688's circle form is an equivalence (ledger R57), so it belongs to group 4. P860's closed upward walk does separate; it is not "true for all straight spheres". P660: not checked |
| 3 | Partly checked: P824 counts (solutions of the counts, not shapes) and P825 Prop. 5 are right. P692 is about c\*, not the wall. P653 is "not true" in the ledger rather than "true also elsewhere". P665, P693: not checked |
| 4 | CORRECT AFTER REPAIR: way back proved for (CR), (CR-set), (CALM), (JOIN), (S1)+(S2), N\*, Π (the last two inside their class), DEC (corrected form, equal to the model problem M3). "Trade-off I1" is an IDENTITY (P701), nothing was proved back. (LAB-low): not checked |
| 5 | CORRECT AFTER REPAIR. Right for P727, Example M: 2(N-1)r changes, 2r members. P726: 2r changes, not n². **Wrong for N1 and N2:** N1 is a counterexample to one-way motion; N2 is a pattern WITH n² members that is no (PP) instance |
| 6 | Finite lists, K(s,s): right (R24). P801 is a proof that no two-parameter shift rule exists; the reason "every small pattern occurs" is not its reason |
| "What every one leaves out" | OPINION, with exceptions beyond P707: Theorem P (three faces at a time) and P825 helper 6 Theorem 3 do go round a circle of three; group 4 omits nothing (it is the goal); group 1 contains 7- and 8-corner pieces. New words: "What most of groups 1, 3, 5, 6 leave out" |
Missing from the table: clusters of grown shapes (P744, reduced to triangles across three clusters, page P728 by its title says false), Theorem T\* with regions (R21), exchange inequalities (P673), sewing or one tetrahedron at a time (B123), the "level route" (S23), algebraic and topological tools (P653, P656), density of edges.

### Section 5
| row | verdict |
|---|---|
| (BUSY) | CORRECT; numbers 0.015 and V <= 249 not checked |
| broken folds | CORRECT; even one broken fold would be enough |
| circles of three | CORRECT: my program finds 0 crossings, 0 circles in 16,215 triples, the three sets of four contradictory, none seen from one viewpoint. Repair: "the best convex 7 × 7 is 45" -> "the best KNOWN convex 7 × 7 is 45" (P802 is a search) |
| T_8, N_8, "stay" | T_8, N_8 CORRECT (P860 Theorem E). "Stay": no proof in the pages read |

### Section 6
| claim | verdict |
|---|---|
| (RPS) => the wall | CORRECT. Add: "a convex shape is first turned into points with heights by looking through one of its tetrahedra; at most one member is lost" and "strict faces stay faces when the points move a little", so general position is enough |
| "at most nine points" | CORRECT |
| Theorem P, "TRUE with bound C·n^(3/2) at Pak's points" | CORRECT for the members A_(j-k)B_jC_k, not for all triangles on these points; Lemma L improves it to 3m-5 |
| "Order n^(3/2) is also what the counts of section 2 D show" | **WRONG.** New words: "The counts show a line, 3(m-2) = V-6 from m = 5 on; proved: at most 3m-5." |
| grid searches | FLOAT, not checked (150,000 here, 186,000 in COMMON) |
| **remark on regular divisions** | **WRONG as worded**, see below |
| "If it is false: k(ε) members" | CORRECT as a weaker statement that still implies the wall |
| "passes T1 to T5" | not checked (P862 not available) |

**Counterexample to the remark (exact).** Three wedges round the z-axis with borders x,y-directions (1,0), (-1,1), (-1,-1); a regular division (convex function = max of x-2y, x+2y, -x). One triangle in each piece, so heights inside pieces are no question. T1: (10,0,11), (11,0,-13), (-37,-37,2). T2: (-12,12,17), (-13,13,-19), (41,0,3). T3: (-9,-9,23), (-14,-14,-29), (-43,43,-5). No 4 of the 9 points on a plane, no two triangles meet. Viewpoint v = (0,0,0): the edge of T1 crosses the segment from v to T2's corner (41,0,3) at 251/987 of its length; T2's edge crosses the segment to T3's corner (-43,43,-5) at 449/1543; T3's edge crosses the segment to T1's corner (-37,-37,2) at 583/1934. So T1 before T2 before T3 before T1.
*Where the argument breaks:* corners on a common border: there the order of the pieces gives only "equal". *Repair:* if no corner of a member lies on a border, the remark's first half is right, but then the members have COMMON heights (K·Y + inner heights, Y the convex function of the division, K large), so such a patchwork gives nothing beyond convex families. New examples can only come from members with corners on the borders, and there circles must be checked. "So (RPS) says such a patchwork carries o(n²)" does not follow.
OPINION: "why this one", "forbids nothing that exists".

## 4. Not done
f(12), f(14), f(16) to the last unit; a proof of the rule or of the explicit family for all m; R66, P762, P743 convex shapes; the missing pages. Files in this folder: circ.py, fam.py, tri.py, rulecheck.py, ls.c, ub.py, ub2.py, explicit3.py, sph.py, sph2.py, fl.py, extra.py, view.py, view3.py, patch.py, grid.py, hz.py, final_checks.py.
