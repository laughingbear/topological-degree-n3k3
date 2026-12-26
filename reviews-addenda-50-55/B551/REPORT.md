# REPORT, breaker on CLAIM.md (version 2)
**Verdict: NO ERROR FOUND in Theorem 1 and Theorem 2.** Three wording repairs (section 2), none changes a step. No counterexample. This is one cold reading by the same model family as the authors; no Lean, no human.

## 1. Line by line
**Step 0. RIGHT.** (i) If all three corners are in W, then y_t = 0 on W, so X has just these three: one member. If exactly two, y_t on X is >= 0 and 0 only there: an edge of conv X, used once. (ii) Corners of S that lie in E are in convex position, so no three are collinear; two images in W/v are parallel only if the line of the two hubs meets the line x0x1 in v: one value of s for each pair. The functional on W with zero line x0x1 vanishes at v and is > 0 on all other hubs: open half-plane. The viewpoint may lie on the border, only y_t(v) > 0 is used. u_c = 0 means c in W, so it does not happen for p, q. v is not in the span of a member (y_t(v) > 0), so its three images are independent, also if a facet of S is not a tetrahedron. (iii) y_t(v) = 1 for all t gives d(v) = 0 and d_st + d_tu = d_su. Two different corners may get the same ray; that is harmless (Lemma 1 separates them).
Loss: at most (n+1) + n members.
**Step 1. RIGHT.** Lemma 1: strict signs survive; the three equations are independent, or all three members have one common corner and one equation is superfluous. Lemma 2: the class count and the four sign cases are right (the intervals are half-open, so the total width stays < pi). Constants in the right order: eps, then the share, then n0.
**(b) Theorem A. RIGHT, derived again from section 3 of limit-R2.**
- Energy: E_i <= 2, s steps, one gain <= 2/s. Cells: at most (1+1/kappa)^(1/delta_i).
- All pairs in G: >= beta (Hoelder twice, Jensen). (a) 3 kappa for p + 3 kappa for q. (b) 2m/R by injective rows.
- (c) J' depends on the pair (i,j) and the shift only. Given p_i, p_r the corner q_j is uniform in Q, because D is drawn independently of C; so P(t_ij in J) <= delta_{i+1} for each J. This needs p_r, not q_j, in the role of the hitting corner; for a hitting q_r the mirror (given q_j, q_r, the corner p_i is uniform). For r = i no independence is used. Sum over all (i,j), r, shifts, p and q: K^3 m/(kappa^2 s).
- (d) the sum over D of (|D|/N)(1/|D|) gives the number of cells. The case p_i = p_k as elements is included.
- Total (1/4 + 1/8 + 1/4 + 1/4) beta < beta. The good sample has NO bad event for any (i,j), any r, any shift: so all six corners have a hub in each of the m intervals after AND before each of the nine times, at once. "Every corner has a hub in every gap" is proved. Here m = 1 is enough.
**(a) Lemma R2. RIGHT.** H_c is made from the cleaned subfamily P1 x Q1, a subset of the crossing-free family, so R2 applies. The member of r may share p or q with (t;p,q): Rule R needs strictness at r only, and r is not in (t;p,q) because its direction is different. Hub equal to t does not occur (gaps are open).
**(c) Step 3. RIGHT.** F1 = P - be Q and F2 = Q - si P checked; be si < 1 from the open half-plane. Which hubs give "increasing": P: p' before and after e; Q: q' before and after e; F1 (member (B;p,q')): p' before and after B; F2 (member (A;p',q)): q' before and after A. All are there, by the first and last gap too. Order of g, h: at s = min(g,h) one has F1(s) <= F1(g) < 0, F2(s) <= F2(h) < 0, and P(s) > 0 or Q(s) > 0; g = h is allowed. Reverse: s = max(g,h), all signs turned. A hub cannot be a table time.
**(d) Step 4. RIGHT.** Proof of V in solver-VW read and derived again (I0 to I5, steps 1 to 8). Table:
| order | lemma | hub asked for | why q* or p* is new |
|---|---|---|---|
| A < O < e < B | V | of p' in (e,B) | a != O, so q* != q' |
| B < e < O < A | W | of p' in (B,e) | the same |
| A < e < O < B | V' | of q' in (A,e) | h != O, so p* != p' |
| B < O < e < A | W' | of q' in (e,A) | the same |
All five triangles are members of the cleaned family, the hub is in the gap next to e on the side away from O.
**(e) Step 5. RIGHT.** "Exchange rows and columns AND reverse time" keeps cell (1,1) "-" and turns "(1,2) is +" into "(2,1) is +". The four uses of step 4 checked one by one, the closing chain t23 < t21 < t11 < t13 < t23 is right. Own program (orders.py): of 362,880 orders 684 satisfy Lemma N, 18,972 satisfy step 4, **0 both**.
**Remark "rows M not needed, also not in P944": RIGHT** (P944's hits for its rows 1, 2, V, V', W, W' depend only on corners other than the hitting one, and its bound runs over all indices, so they hold for all nine 2 x 2 tables at once).

## 2. Wording repairs
1. Theorem 2 should say: the three rays of each triangle are linearly independent, and "p, q off the hub line". Used in Lemma 1. In Step 0 it is automatic.
2. Theorem 2 should say what "cross" and "circle" mean for two members with the SAME hub (there is no order in time): nothing is asked of them. The proof uses only members with different hubs.
3. T7: "Step 2 stays true" holds for Theorem A, not for the numbering by directions, which rests on step 1.

## 3. Attempts to break
- **Lemma N, own z3 set-up, witnesses of pairs only, no Phi, all unknown:** impossible in both directions. Sharper: for each of p', q' one hub in the gap next to e and one beyond B (for p') or beyond A (for q') are enough; the hubs on the other side of e are not needed. With p' having no hub in the gap, or none beyond B: possible (sat).
- **V, W, V', W', own z3 set-up:** 4 of 4 impossible. For V: without pair (A,O), without pair (a,B), or without D13 = D12 + D23: possible, so the "impossible" is not empty.
- **Real convex shapes, end to end (poly.py):** 4,047 random shapes, 8 to 16 points drawn in a plane E, 8 to 20 free, four kinds; qhull proposes, whole numbers decide each face. Step 0 carried out with v on the edge x0x1: 339,603 members kept; 1,059,826 pairs have the right signs. 405,144 triples (e,A,B): on the same side of e 162,117; of these 2,633 have both gap hubs, 156 have all hubs R2 needs, **0 have both**. O strictly between A and B: 10,180; **0 of them have the hub step 4 asks for**. (The families here are all triangles with one corner in E, also with common edges: the lemmas do not need edge-disjointness.)
- **Few extra hubs, common heights, checked in fractions (alt.py, SEARCH):** e < A < B exists with no extra hub (3), with only one gap hub (2), with only beyond-hubs (1 and 3), with two (gap p', beyond A: 1); the V order exists without the hub a (1). With the hubs of the claim: none. So Lemma N and step 4 are false without the extra hubs, and Theorem A is really needed.
- **Table's own hubs only:** 272,596 of the 362,880 orders are not excluded by Lemma N and step 4. So the theorem forbids no bare 3 x 3 table. No conflict with small complete tables.
- Not needed in step 5: the 2 x 2 table of rows 1,3 and columns 1,3. Each of the other eight is needed. 2 x 3 tables stay possible (8 orders), 2 x 4 too (16).

## 4. Known families
| family | result |
|---|---|
| complete 5 x 5 grids of P944 (time j-k), Pak's points (k-j) | orders only (the texts give no coordinates): Lemma N holds in 100 of 100 sub-tables; O between A and B in 70, so circles of three must occur; P944 reports them. Consistent |
| P945, 4 x 4 table | hubs have rank 4, not on a line: not covered. 16 of 16 of its 3 x 3 sub-tables break Lemma N or step 4, as they may |
| order n^(3/2) families, 4 x m and 6 x 7 grids | no conflict: hubs not on one line, or no table with hubs in all gaps |
| 5-space, P961 (III) | see 5 |

## 5. T7
First false line: **step 1, "R^4/(hub plane) = R^2"**; in 5-space it is R^3. Confirmed. Own check on P961 (III), n = 60, x = 30,32,34, y = 30,36,42: nine members with nine times, all six corners have a hub in every gap, so Theorem A's table is there. In all 72 ways to name rows, columns and the direction of time the conclusions fail: Lemma N in 68, step 4 in the other 4. All 18 determinants (hub space; three of the corner directions) are not 0, so no corner is "between" two others and no Phi exists. Lemma N, V, W with hubs on a line are false there; Step 0, Lemma 1, Theorem A, the identity (*) and step 5 (as a statement on orders) stay true.

## 6. Not done
Coordinates of Pak's points and of the 5 x 5 grids were not rebuilt. Theorem A was checked by derivation, not by an own program. z3 gives no separate proof object. P961 read only in part. The reductions from (2C) and the words of P834 were not looked at.
Files: orders.py, z3N.py, z3V.py, poly.py, t7own.py, alt.py with *.out; dbg.py; NOTES.md.
