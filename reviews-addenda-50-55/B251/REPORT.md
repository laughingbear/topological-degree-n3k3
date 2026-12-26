# REPORT B251 (cold reader of P744's PROOF.md, 12-25)
## 1. Result
1. **(X) is FALSE.** Theorem B below: for every m, k >= 1 there is a grown shape with V = 2m+k+6 corners and at least 2m(k+2) triangles with one corner in each of three groups A, B, C grown from three of the first five corners. With k = 2m-2 this is (V-4)^2/4 for V = 4m+4, and these triangles are cross for EVERY N <= m+1 = V/4. PROVED (own, UNREVIEWED), and EXACT for V = 8 to 38.
2. So the hypothesis of the Corollary fails (once repaired, see 3) and no bound f(N) <= K N^a with a < 2 exists (Lemma 5's hypothesis is false). Theorem R and Lemmas 1 to 4 stay true, but this road to (LOW*) is closed.
3. The Corollary as written is wrong in its hypothesis: at N = 1 all clusters are single corners, F_3bad(1) = 0, so "there is N with F_3bad(N) <= eps V^2" always holds and says nothing.
4. (LOW*) is NOT refuted. In the example every triangle counted has one of only 2m edges bc, each of degree >= k+2. T_6 and T_8 are linear in V.

## 2. Theorem B, full proof
All steps: new corner x = p + eps*w, eps as small as one likes (chosen after everything earlier).
**Stage 1.** First five corners a, b1, c1, d, e; put a = 0. Current last corners b, c (first b1, c1). In turn stack a new b' near b, then a new c' near c, then b', ..., always beyond the one facet (a,b,c,e). This is possible: the normal of that facet is an extreme ray of the normal cone at b, so some w has n_e(w) > 0 and n(w) < 0 for all other facets n at b. 2m steps give b1..b(m+1), c1..c(m+1).
Let n_e = facet (a,b,c,e), n_d = facet (a,b1,c1,d), and let n_i = facet (a,b,c,new corner) made in step i. No n_i is ever removed. In the order n_d, n_1, ..., n_2m neighbours share the triangles a r_1, ..., a r_2m with r = b1c1, b2c1, b2c2, b3c2, ..., b(m+1)c(m): 2m different edges between B and C ("rungs").
**Claim.** After step j there is a vector U_j, as close to U_0 = b1 - c1 as one likes, with n_d(U) < 0, n_1(U) > 0, n_2(U) < 0, ... (strict, alternating) for all strip facets before n_j, and n_j(U) = n_e(U) = 0. (n(U) means normal times U; n_0 = n_d.)
*Proof.* j = 0: U_0 is orthogonal to both normals. Step j -> j+1, say at b (b' = b + eps w). The new facet N = (a,b,c,b') contains a, b, c and N(w) = 0, so N = s n_j + t n_e with s, t > 0; hence N(U_j) = 0. The new last facet is n_e' = n_e - eps n_e(w) f, where f is the linear function with f(b') = 1, f(c) = f(e) = f(d) = 0. For small eps, f(U_j) is near the b-coordinate of b1 - c1 in the basis b1,c1,d,e, that is near 1. So n_e'(U_j) = -eps h with h > 0 bounded away from 0. N and n_e' are independent (also in the limit), so there is Z of size O(eps) with N(Z) = 0 and n_e'(Z) = eps h. Put U_(j+1) = U_j + Z: N and n_e' vanish on it. The earlier strict signs survive for small eps. Finally n_e(Z) = eps h + O(eps^2) > 0, and 0 = N(Z) = s n_j(Z) + t n_e(Z) gives n_j(U_(j+1)) = n_j(Z) < 0. At a step at c the coordinate is near -1, so all signs turn and n_j(U_(j+1)) > 0. Steps at b and c alternate, step 1 is at b: n_d gets -, n_1 gets +, n_2 gets -, ... QED
**Stage 2.** After step 2m move U_2m a little so that n_2m(U) < 0 and no facet normal at a is orthogonal to U. Now n_d, n_1, ..., n_2m have strictly alternating signs. Split a by x = a + eps U: a stays a corner (n_d is unseen), and each rung r_i lies between a seen and an unseen facet, so all 2m rungs lie on the curve gamma. The new facets a x r_i give the triangles a r_i and x r_i, and all r_i lie in the link of the edge ax.
**Stage 3.** Put y0 = x. Given y with all r_i in the link of ay, choose y' near y seeing exactly the facets at the edge ay: direction (a - y) + delta*(q - o), q the middle of ay, o an inner point, delta small. Facets at ay are seen; the other facets n at y have n(a-y) < 0 and are not (there are some, so y stays). gamma = link of ay. New facets y y' r_i and y' a r_i: the triangle y r_i stays, y' r_i is new, and r_i is in the link of ay'. Do it k times.
Then a, x, y1, ..., yk each form a triangle with every rung: 2m(k+2). V = 5 + 2m + 1 + k. QED
**Clusters.** A, B, C are the subtrees of the root children a, b1, c1. For N <= min(k+2, m+1) all three are big, the root is a branch node, and no cluster meets two of them. So all 2m(k+2) triangles are cross. By Lemma 3 with Lemma 2, F_3bad >= 2m(k+2) - 20V^2/N - 44V, so F_3bad is of order V^2 for every large fixed N.

## 3. Tables (exact, breakX.py: rational points, every facet against every corner, each ridge in 2 facets, E - V = F)
| V | groups A,B,C | triangles A-B-C | F | cross/V^2 at N = 3, 4, 6, 8 | T_6 | T_8 |
|---|---|---|---|---|---|---|
| 18 | 8,4,4 | 49 | 86 | .306 .306 | 6 | 20 |
| 26 | 12,6,6 | 121 | 178 | .336 .308 .288 | 10 | 21 |
| 38 | 18,9,9 | 289 | 376 | .337 .307 .289 .276 | 16 | 33 |

f(m) for groups 2m+2, m+1, m+1 is at least 4m(m+1)+1 when k = 2m: quadratic.
Same growth made combinatorially only (comb.py, seg.py; same A-B-C count as the exact shapes for V = 10, 14, 18, 22, other cut facets of the split of a may differ):
| V | N = 2 | 5 | 10 | 20 | 40 |
|---|---|---|---|---|---|
| 84 | .377 | .300 | .275 | .262 | - |
| 164 | .376 | .300 | .275 | .262 (7059) | .256 |

cross/V^2 tends to 1/4 and does not fall like 1/N. Largest number across one triple of clusters: 51, 201, 801 for N = 5, 10, 20, that is 2N^2 + 1.
Why the earlier searches missed it: random or greedy growth never tunes one split to cut the whole strip alternately. In 60 random shapes F_3bad*N/V^2 <= .443.

## 4. Verdicts and repairs
**Item 1, section 0: CORRECT.** Grown shapes are in W, if x is a corner and p stays one. If p is swallowed, x just takes its place (same face list). As sets of points W is larger. Whether it has more face lists: NOT DECIDED (pulling x to p keeps this step's facets, but it moves normals, so later cuts may no longer be available). Not needed: everything is proved in W, and Theorem B is in the smaller class.
**Item 2, Lemma 1: CORRECT**, lower faces included. (A face with x and not p may also come from p*x*e; it still lies in x*s for the seen s at e.) Tested at 587 moments of 60 random shapes.
**Item 3, section 2: CORRECT WITH REPAIR.** As written a lowest big node belongs to no chain, and V < N is missing. Clean definition: if V < N, one cluster. Otherwise a *path* is a maximal downward sequence of big nodes in which each node but the last has exactly one big child, and which does not contain a branch node; it ends just above a branch node or at a lowest big node (no big child), which BELONGS to it. Walk down, collect the leaves of all small children (for a big leaf, N = 1, the leaf itself); close a segment when it has >= N leaves, and at the end of the path if anything is left. A branch node's small children together form one cluster; this occurs only at the root, since other nodes have two children. Every leaf lies below exactly one highest small node (or is itself a big leaf), whose parent is a big node: so it is in exactly one cluster.
Constants: with l <= V/N lowest big nodes, branch nodes <= l-1, paths <= 2l-1, segments <= 3V/N, big children of branch nodes <= 2l-1 <= 2V/N. Sizes: < 3N away from the root, < 5N always. near <= 5NV/2 holds. The "+6" and "+5" are not needed.
**Item 4, Lemma 2: CORRECT WITH REPAIR** (one sentence). "All pairs except ab are already separated" is false at the root, which separates 5 images at once. At most 5 tetrahedra have the root as last split; add 5, which the spare 22V covers. Case (a): b is the one below y, since it is in the big child of v and not in the same segment; if the segment ends the path at a lowest big node there is no y and the case is empty. The last split is one definite node and v lies in one segment, so nothing is missed; overcounting is harmless. For a fixed segment both the moment and the corner y are fixed, so Lemma 1 gives injectivity. Facets at a corner: at most 2(V-1)-4 = 2V-6.
**Item 5.** Lemma 3, Theorem R, Lemma 4: CORRECT. Corollary: WRONG as stated. Repair: "for every eps there is N >= 1/eps with F_3bad(N) <= eps V^2", or use (X) directly: T_D <= (5/2)DNV + #cross. Order of limits: eps, then N, then D fixed, then V -> infinity (or D*N = o(V)). L12 and L13 are not in my folder, so the step from (LOW*) to 1/8 is NOT CHECKED. The repaired hypothesis is FALSE by Theorem B. "Equivalent to (X)" is true only with N >= 1/eps. Lemma 5: arithmetic CORRECT, but its hypothesis (a < 2) is FALSE, so it is empty.
**Item 6: CORRECT.** Rebuilt with own program (rnd.py), and there is a simpler reason: stack 5 near b on (a,b,c,e), then stack 6 near a on (a,b,c,5). The curve of 6 is the triangle b,c,5, which contains the two edges bc and c5. So abc has descendants abc, ac5, then also bc6, c56. In Theorem B one split adds 2m descendants with 2m+6 corners: no bound exists. The 8-corner, 30-corner and per-triple search numbers were not rerun.
**Item 7: (X) is WRONG** (Theorem B).

## 5. Is (X) trivial, or (LOW*) in another form?
Neither. (X) would imply (LOW*) for grown shapes, but it is false, while (LOW*) stays open. What is true: T_D <= (5/2)DNV + #(cross triangles with all edges of degree < D), and the last number is <= T_D. So (LOW*) for grown shapes is the SAME as: low cross triangles are o(V^2) for N large. The degree condition cannot be dropped; that is where the reduction stops.

## 6. For the main work
Stop (X) and the three-cluster bound without degrees. Any new count must use that the edge between two clusters is short: in Theorem B few edges (2m) carry all cross triangles. Record Theorem B as a test shape.
Run: python3 breakX.py (27 s), rnd.py (2 s), comb.py (2 s), seg.py. Outputs: out_*.txt.
