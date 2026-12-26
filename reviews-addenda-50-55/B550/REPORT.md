# B550, cold reader on P1030 sections 3 to 5 and the flat-group remark (25 Dec 2026)

## Verdict in short
| item | verdict |
|---|---|
| Position, Rule R | CORRECT. One sentence after it is WRONG (1.1) |
| formula Phi·det(u_p,u_q) = det(A_tau,p,q,r) | CORRECT (symbolic). "Vanishes at the point z" needs slope of Phi not 0 |
| what (PP) adds; Facts 1, 2 as cases | CORRECT |
| Lemma R2 | CORRECT |
| planar fact | CORRECT |
| Lemma N' | CORRECT, and one of its three extra hubs is not needed |
| Lemma M' | CORRECT |
| "flat groups are used in exactly two places" | NOT PROVED on the page (V, W missing). True after the proof in section 2 below (own, no reader) |
| section 4 claims | the example and all four orders CONFIRMED; Lemma M failure CONFIRMED with an own example; the counts (22 of 24, 54 cases) not run again |
| **main question** | **YES AFTER REPAIR** (section 3): bent walls on both other sides are included |

## 1. The items
**Position.** d(c)/x = W·u_c - (tau c3 - c4), hubs: d = x t - chi, d(t1) < 0 < d(t2), so x > 0 and t1 < tau < t2 strictly. Right.
**Rule R.** At the witness the corners p, q of the one triangle satisfy a weak inequality (equality if shared with the other triangle), r a strict one (r is not in (t;p,q)). lambda, mu > 0 gives a strict sign of Phi. Shared p or q is allowed. h = t gives nothing. u_p, u_q must be independent. Test: 1,545 crossing-free pairs of 2,430 (557 with a shared corner), 0 violations.
**1.1 Wrong sentence:** "Rule R says on which side of that plane hubs between the two triangles must lie." It gives only SOME time between, not every hub between. EXACT: t = -9, h = 6, p = (6,-1,6,-5/2), q = (11/4,-1,-8,-5/4), r = (125/16,-9/4,-11/2,-11/2), partner of r (-17/2,-1,-27/4,7): no crossing, h > t, but Phi(h) < 0; a hub just before h is on the wrong side. (The page itself says that the form "at the hub h" fails.) Nothing later uses the sentence.
**Phi.** Symbolic difference 0. If Phi is constant the plane does not meet the hub line in a finite point.
**(PP).** In u-order the corners are near p, far p, far q, near q, because u_C is minus the turned q of P944. So the FARTHER corner lies between, as Rule R needs. For r a C-corner Phi(0) = -lambda b_p < 0; for r a B-corner the slope is mu c_q > 0. "Phi(h) > 0" and "hp above line(q,q')" agree in 3,000 of 3,000 random cases.
**Lemma R2.** tau- < t < tau+, Phi(tau-) < 0 < Phi(tau+), Phi affine: strictly increasing. "Every later hub" means: later than t, of a triangle with corner r that does not cross (t;p,q). 150 cases, 0 violations.
**Planar fact.** For slopes i < r < j: Phi_{ij;r} > 0 iff xi_ir < xi_ij < xi_rj. The three chains give xi_q'q < xi_p'q' < xi_pq' < xi_q'q. z3 with all numbers unknown: impossible, both signs.
**Lemma N'.** Proof right, h = g allowed. **Sharper: the hub of q' before e is not needed.** Rule R gives a time s in (e,h) with Phi_{pq;q'}(s) > 0. The other two Phi increase (Lemma R2, from the hub of q' after A and the hub of p' after B) and are < 0 at h and at g, so also at s < h <= g. Planar fact at time s. z3 (all unknown, only Rule R used): impossible with these two hubs. For every choice without one of these two, the conditions of Rule R alone can be met.
Mirror N1 (reverse the time): B < g <= h < e, A < h; needed: a hub of q' before A and a hub of p' before B.
**Lemma M'.** At h: xi_q''q2 < xi_p1q2 < xi_p1q'' < xi_p1q1 < xi_q''q1; at h' exchanged. The difference is affine, so h != h' and there is exactly one zero, strictly between. q1, q2, q'' are then independent (otherwise the determinant would vanish at all times), so "the plane" exists. z3 (all unknown): the negation is impossible with the four extra hubs; from Rule R alone it is possible when any one of them is left out. With only the two "after" hubs one still gets the point between two times s1 in (t(p1,q1),h) and s2 in (t(p2,q2),h').
**Section 4.** The printed example has common heights (own program). Reversing time and reflecting it gives all four orders of Lemma N, each with common heights. Own example against Lemma M (15 of 15 pairs with checked witness, 1 circle of three): in t5.out.

## 2. Lemmas V, W, V', W' with free corners, IF the hubs on both sides are there (own proof, NO READER)
Order of directions p, p', q', q, u = (x,-1). F1 = Phi_{pq';p'}, F2 = Phi_{p'q;q'}. Suppose q' has hubs on both sides of A and p' on both sides of B. By Lemma R2 both F increase; let z, y be their zeros.
Write u_p = c1 u_p' - c2 u_q', c1 = (x_q'-x_p)/(x_q'-x_p') > 1, c2 = c1 - 1 > 0, and E = c1 p' - c2 q' (a vector of R^4). For a linear d with x, tau as in "Position", for some k1, k2 > 0:
 (i) d(E) = d(p) + x k1 (tau - z);
 (ii) d(E) = g1 d(q') - g2 d(q) + x k2 (y - tau), with g1 = (x_q-x_p)/(x_q-x_q') > 0, g2 = (x_q'-x_p)/(x_q-x_q') > 0.
(E - p is a hub-line vector with a(tau) = -c1 F1(tau); in (ii) the hub-line vector has a(tau) = const·F2(tau), const > 0; and d = -x a(tau) on such vectors. Identities checked by sympy.)
*V* (A < O < e < a < B): F2(O) > 0, F1(a) < 0, so y < O and z > a. Suppose D12 [(O,p',q') to (e,p,q)], D23 [to (a,p',q*)], D13 = D12 + D23. D12: d(q') <= 0, d(q) >= 0, tau > O > y, so D12(E) <= 0 by (ii). D23: d(p) <= 0, tau < a < z, so D23(E) <= 0 by (i). D13: p' shared, d(q') < 0, so D13(E) = -c2 d(q') > 0. Contradiction.
*W* (B < a < e < O < A): y > O, z < a, all signs turned. V' and W' by reflection and time reversal.
Test: 250 + 250 random free tables with these conditions, all circles. Without the conditions 24 and 39 of 250 are not circles. This does not decide V, W without the extra hubs (that is the solver's task).

## 3. MAIN QUESTION: YES AFTER REPAIR
**Setting.** Vectors X u Z in R^5, open half-space, n in all, m = abs Z. X lies in a 3-dimensional W (points of one 2-plane F). T = faces {x,z,z'}, one corner in X, no two sharing two corners. No other condition on Z: a = (1,a2,p), b = (b1,1,q) with a2, b1, p, q all free is included. (Faces with two corners in the flat group: that pair is an edge of the polygon conv X, so at most n of them.)
**Step 1, corners of Z in F (c).** If z is in W, {x,z} is an edge of the polygon of all vectors in W: at most n faces. Drop them, delete those z.
**Step 2, dependent triples.** If one of x, z, z' is a positive combination of the others, every face with this vector contains the same three: at most n faces. Drop them. The other faces survive a small move of Z (X stays in W). So all directions u_z in R^5/W = R^2 may be taken pairwise not parallel.
**Step 3, viewpoint (a), (b).** Let x0 x1 be an edge of the polygon conv X and v = x0 + s x1, s > 0 general. Each witness y vanishes on exactly one vector of X, so y(v) > 0. **The viewpoint need not be inside the shape**; F may only touch it.
 Seen from v (R^5/v = R^4) all other hubs lie in one OPEN half-plane, and general s makes their directions different. Scaling gives (0,0,1,t). Drop the hubs x0, x1: at most m faces. **So no factor 2 is lost, only m faces.** (If X spans less than 3 dimensions, only two vectors can be hubs: at most m faces.)
**Step 4, heights.** Take v as fifth basis vector, H(c) = fifth coordinate, scale y(v) = 1: y = H - l with l linear on R^4, >= 0 everywhere, 0 exactly at the face. So the images have common heights, hubs on one line, u_z != 0, and c3, c4 free for every other corner.
**Step 5, half-plane (d).** Cut R^2 by R lines through 0 into R double sectors with at most ceil(m/R) directions each. Faces with both z, z' in one double sector: at most R·ceil(m/R)^2/2 (opposite and nearly equal directions are here). Every other face has its corners in two sectors I, J with J != I, -I; I u J lies in an open half-plane and a line separates I from J: all p on one side, all q on the other. There are 2R^2 - 2R such pairs of sectors.
**Result.** Let Lam(n) be the largest family with common heights in the position of sections 5, 6 (hubs on a line, the two groups in two separated sectors of a half-plane, n rays). Then for every R
 **abs T <= 2n + m + R·ceil(m/R)^2/2 + (2R^2 - 2R)·Lam(n).**
So Lam(n) = o(n^2) gives abs T = o(n^2) (first n, then R to infinity). Share kept from eps·n^2 faces: with R about 1/eps, one pair of sectors keeps order eps^3·n^2.
**(e)** For two faces d = y1 - y2 is linear on R^4 (H cancels), < 0 on the corners of 1 only, > 0 on those of 2 only, 0 on shared ones: no crossing. For three, D12 + D23 = D13 automatically: no circle of three. Both survive the deletions.
**Converse.** Common heights over a hub line lift back to vectors (ray, H) in R^5 with the hubs in a 3-dimensional subspace. So for common heights the two statements are equivalent up to the losses above.
**(f) Exact test (t4).** 16 shapes, 7 hubs, 12 other corners, a2 and b1 both varying; 8 with F through the inside, 8 with F only touching. 938 faces (333 with one a and one b), 646 left after dropping x0, x1; all 646 again faces with common heights and hubs on one line; 11,138 pairs: correct witness and correct time order, 0 failures; Rule R 4,664 times, 0 failures.

**What must be repaired in the remark of section 6**
1. "Five or more corners, so F passes through the inside" uses that all facets are tetrahedra. With a flat group this is not given: in the 8 "touching" shapes 7 corners lie in F and F only touches. The number of corners plays no part; with the v above nothing is needed.
2. "At least half on one side": true, but it must be half of the FACES, not of the hubs; with the v above only two hubs go.
3. Missing: corners of Z in F (step 1), dependent triples and parallel directions (step 2), the half-plane condition (step 5).

**What (L1), if proved, would give for (2C):** every configuration in which one of the three groups lies EXACTLY in one 2-plane has o(n^2) edge-disjoint faces, the other two groups arbitrary, bent on both sides. This is the case P944 section 7 leaves open. Also for boundedly many 2-planes covering the group (add up).
**What it would NOT give:** (2C), (LOW*), c* = 1/8; bent walls with a hub group that is not flat (also not hubs in a hyperplane, on a bent surface, or on a number of planes that grows with n); groups that are only NEARLY flat (closeness fixed before n, see P672 section 5); any rate.
(L1) asks more than is needed: it forbids only crossings and circles of THREE. If (L1) fails, the statement for convex shapes can still be true. And (L1) is a GUESS.

## 4. T7 (5-space)
Example P961 (III), checked for n = 4: each of the three groups has rank 3, so each lies in a 2-plane of 5-space; n^2 faces. The translation of section 3 works there too (hubs on a LINE, rays in R^5, common heights confirmed). So (L1) with hubs on a line is FALSE in 5-space. Hubs in a PLANE: false too (put the flat group into a general 4-dimensional subspace of R^6 that contains no other corner).
| item | hubs on a line, 5-space | first line that breaks |
|---|---|---|
| translation, steps 1 to 4 | true | none |
| step 5 (sectors) | fails | "R^5/W = R^2": now R^3, no cyclic order; lines through 0 no longer cut |
| Rule R, R2 | true word for word, but empty in the example | hypothesis "u_r = lambda u_p + mu u_q": three directions in R^3 are independent. In the example no third corner lies even in the plane of u_p, u_q (0 cases) |
| Phi formula | only if u_r lies in the plane of u_p, u_q | a 5 x 5 determinant needs one more corner |
| planar fact | true (plane geometry) | "four slopes in order" is not available |
| N', M', V, W (section 2) | true if the directions in play lie in one plane of R^3 | the same: "between" is no longer forced |
With hubs in a plane the directions stay in R^2 and step 5 holds, but the very first line of "Position" breaks: d vanishes on a line of the hub plane, not at one time tau; there is no "before" and "after".
So the proof breaks where it should: **at "its direction lies between those of p and q".**

## 5. Not done
Section 6 steps 2 to 4 (limit argument, rows M); V, W without the extra hubs; the counts of section 4; P834 itself (only the shortened text was here). The inequality of section 3 and the proof in section 2 are mine and have no reader. Nothing was posted.
Files: lib.py, t1 to t7 (*.py), t1_t2.out, t3.out, t4.out, t5.out, t6.out, NOTES.md.
