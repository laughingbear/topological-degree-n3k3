# B260: cold review of P742 (12-25, Opus 5.6)
**Limits.** No Projects tool in this session and no copy on disk: P686, P692, R61, L19 and the definition of (LOW*) were NOT read. Every new proof below is UNREVIEWED.

## Verdicts
| Claim | Verdict |
|---|---|
| Overlap formula | CORRECT WITH REPAIR (state: V >= 7, general position, signed degree) |
| abs(I) <= abs(D_v) + abs(W), every shape | CORRECT; point near -C_v is allowed |
| Counts k-2, k-2, k-3 with all edges, hence 2k-5 | CORRECT |
| Sharper k-3 (SEARCH) | TRUE with all edges, hand proof below; FALSE in general with missing edges |
| Section 2, cost(vw) lower bound | CORRECT WITH REPAIR, conditional on R61 (unread) |
| Section 2, "a shape need not have any" long edge | NOT SUPPORTED: this is the open long-edge question |
| Section 3.1 | CORRECT (implied) |
| Section 3.2 | logic correct, conditional on (LOW*)/L19 (unread) |
| Section 3.3 | CORRECT WITH REPAIR: only for all edges, same condition as section 2 |
| Section 3.4 | CORRECT for the shapes checked; V = 21 is an exception and must be named |

## 1. Derived again
- Signs +,-,-,+. A 4-set without v,w cancels unless both lie beyond it (W, sign +). With v only: cancels unless w is beyond (sign -). With both: tetrahedron of P (+). The inner side is the same in all four surfaces as soon as P-v-w is 4-dimensional, so V >= 7.
- Degree must be signed (orientation with d(P) >= 0). With abs(d) for the smaller shapes the formula can fail when a degree changes sign; harmless when d is much larger than V.
- Point near -C_v: a cone containing C_v and -C_v would have 0 in the hull of its vectors, excluded by general position; cones are closed, so a neighbourhood is free. Same with w, so min(D_v, D_w) may be used.
- P-v, P-w, P-v-w keep all edges (removing corners never destroys an edge between the others).
- Hole at v: a corner or edge inside it has only visible tetrahedra around it, so it is not a face of P. With all edges neither exists. So D_v is a k-gon without inner corners: k-2. Then V(V-3)/2 - (V-1)(V-4) + (V-2)(V-5)/2 = 1 gives W = k-3. k = 3: 1, 1, 0.
- Pairs not joined: D_v and D_w are empty, W is closed and not the whole surface, so empty: I = 0.

## 2. New: proof of k-3
**Claim A (every shape).** abs(I) <= c + abs(W), c = number of triangles in both D_v and D_w.
*Proof.* Let H be the plane through C_v, C_w and S its circle; divide R^4 by H to get a plane. Count Z at a general q on S outside the short arc from C_v to C_w. Tetrahedra at the edge vw miss q. v∪t (or w∪t) meets S only if the image of t contains 0, and then in an arc from C_v (C_w) to a point p_t. A tetrahedron of W meets S in nothing or in one arc p_t to p_t'. All arcs are shorter than half a turn. Z is closed, so the ends at each p_t pair off with opposite signs. The arcs form paths between C_v and C_w, paths from C_v to C_v or C_w to C_w, and closed loops; close the first kind by the short arc, which misses q. I is the sum of the turns. With s arcs from W the turns are at most:
 v to w: 3+s arcs, so 1+floor(s/2); v to v or w to w: 2+s arcs, s >= 1, so floor((s+1)/2); closed: ceil(s/2)-1.
Each is <= s when s >= 1. A path with s = 0 has at most 1 turn and uses up a common triangle. Each tetrahedron of W is used once. QED
**Claim B (all edges, k >= 4).** c = 0. *Proof.* A common triangle contains a common diagonal xy. xy is an edge of P but wxy, vxy are not faces. Divide by the edge xy: P becomes a polygon Q. w is a corner of Q without v but not of Q; v is a corner of Q without w but not of Q. Since v is no corner of Q, Q without v equals Q, so w would be a corner of Q. Contradiction. QED
**So with all edges: abs(I) <= k-3 for k >= 4, and <= 1 for k = 3.** Equality occurs for k = 3 to 6 in my shapes with all edges (whole numbers).
**Missing edges:** k-3 fails. ex_log.txt: V = 8, 23 edges, k = 3, I = 2 (D_v 7, D_w 1, W 5, c 0).

## 3. Section 2
- **Claim C (all edges), replaces the unread "2V/3 plus exceptions":** cost(v) <= (2V - 7 + x_v - 2m_v)/3. Here + tetrahedra of the hole cover -C_v positively, m_v of them cover it negatively, x_v positively oriented ones have C_v in their cone.
 *Proof.* The hole is a tree of V-4 tetrahedra. Two + neighbours are impossible (apexes would lie on the same side). Let N be the rest and K a connected piece of N with s tetrahedra; at most 3s+1 tree edges touch K. If 3s+1, all neighbours are +, so after dividing by C_v all boundary triangles of K are seen from 0 with one orientation; the boundary sphere then winds round 0, and K contains a tetrahedron counted in x_v or m_v. Hence V-5 <= 3|N| + x_v + m_v, and cost = V-4-|N|-m_v. QED Tested on 4,236 corners, no failure.
- **Still needed from R61 (unread):** sum of cost(v) >= 2V^2/3 - A1*eta*V^2 - B1*V and sum of x_v <= A2*eta*V^2 + B2*V. Then with A = A1 + A2/3, B = B1 + B2/3 and s = sqrt(A*eta + B/V), at most sV corners cost less than (2/3 - s)V. So **O(sqrt(eta)) must read O(sqrt(eta + 1/V)).**
- Better result with section 2: **cost(vw) >= (4/3 - 2s)V - (k-3)**. A cheap ordinary pair needs k >= (2/3 - 2s)V + 3, not only V/3.
- Number of long edges: edge degrees add up to 3V(V-3), so at most 9(V-3) have degree >= V/3 and 4.5(V-3) have degree >= 2V/3.
- Whether some dense shape has no such edge is open; delete "a shape need not have any" or mark it as open.

## 4. Section 3
1. Rule "some pair costs <= V/2 + C": I >= 2(1/4+eps)V - V/2 - C = 2*eps*V - C. Now k >= 2*eps*V - C + 3 (P742 had about eps*V).
2. With all edges there are V(V-3) triangles, all with three short edges if degrees are bounded. That (LOW*) forbids this is taken from P742. The rule excludes only families that have a map with every corner expensive, as P742 says.
3. Holds for pairs of ordinary corners with all edges. Nothing is shown for shapes with missing edges.
4. look_log.txt, own exact program: the cheapest pair includes ends of a longest edge at V = 16, 18, 20, 22, 24 (degrees 12, 14, 12, 18, 20). V = 21: cheapest pairs have degrees 5, 6, 8, longest edge 9. None of these shapes is near V^2/6, so they say nothing direct about section 2.

## 5. Tests (own C++ and Python, whole numbers)
V = 8 to 14, random and climbed maps, full signed counts over all four surfaces; repeated counts of a pair under different maps included. All edges: 80,865 pair tests; missing edges: 115,478. Formula, counts, old bound, Claim A: 0 failures. k-3 with all edges: 0 failures; with missing edges 188 failures.
Files: t.cpp, test_log.txt, ex.cpp, ex_log.txt, c2.cpp, c2_log.txt, look2.py, look_log.txt.
