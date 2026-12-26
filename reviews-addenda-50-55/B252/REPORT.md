# REPORT, cold reader B252 (Theorem B)
Program: check.py (own, exact fractions), output check.out; run `python3 check.py` (about 10 s).

## 1. Verdicts
| item | verdict |
|---|---|
| Theorem B, Stages 1 to 3, class, count 2m(k+2), V = 2m+k+6 | CORRECT (small wording repairs below) |
| (X) refuted | CORRECT |
| REPAIRS item 3 (clusters) | CORRECT |
| REPAIRS item 4 (Lemma 2) | CORRECT |
| REPAIRS item 5 (Theorem R and its use) | CORRECT WITH REPAIR (one word: "equivalent to (X)") |
| Theorem B against (LOW*) | says nothing against it |
L12, L13 (step to 1/8) are not in the folder: NOT CHECKED.

## 2. Line by line
**Stage 1.** Stacking beyond one facet is possible (w = towards the middle of that facet, plus a little outward). N does not depend on eps: it is the plane through a, b, c, w; n_j(w) < 0 < n_e(w) gives s, t > 0. n_j contains the CURRENT b and c, because it holds the last three new corners. Steps after the first: f is defined in the basis (b',c,e,d); as a = 0, this is a basis because it is close to b1,c1,d,e. That is the one missing sentence. Its value at U_j is near +1 (step at b) or -1 (step at c). Limit independence: n_e' -> n_e and N = s n_j + t n_e with s > 0. Signs: n_d -, n_1 +, n_2 -, correct. Nothing n_i is ever removed.
*Shorter proof (reader).* Both n_j and n_e contain a = 0, b, c, so U_j may simply be taken as U_j = b - c with the current b, c. Step at b: n_j(b'-c) = eps n_j(w) < 0. Step at c: n_j(b-c') = -eps n_j(w) > 0. Older strict signs survive for small eps. No f, h, Z needed. Checked exactly at every step of every built shape.
**Stage 2.** n_(2m-1) is +, so n_2m(U) < 0 is the right side; adding a little of (inner point - a) does it. n_1 is seen, n_d is not: x is a corner and a stays. All 2m rungs separate a seen from an unseen facet, so all are on the curve. U depends on the earlier eps's, but the eps of x is chosen after U and everything else: this is exactly "grown" (not "fixed groups"). No other corner is lost: each has a facet not containing a.
**Stage 3.** Facets at ay: value delta*(n(q)-n(o)) > 0; other facets at y: n(a)-n(y) < 0 before the delta term. So exactly the star of ay is seen; a and y stay (each has facets without the other). New facets y y' r_i, a y' r_i. Triangles a r_i and y r_i stay; the edge ay becomes inner, which does no harm. Correct.
**Clusters.** The root has the big children A (k+2 leaves), B, C (m+1 each) for N <= min(k+2, m+1), so it is a branch node and no cluster meets two of A, B, C. For k = 2m-2: V = 4m+4, N <= V/4 exactly, 4m^2 = (V-4)^2/4 triangles. F_3bad >= 2m(k+2) - 20V^2/N - 44V is right.

## 3. Exact rebuild
Every facet against every corner, every triangle in exactly two facets, facets connected, Euler, all points corners: passed for all eight.
| m,k | V | F | cross A,B,C | 2m(k+2) | degree of rungs | T_5, T_6, T_8 (whole shape) | of these cross |
|---|---|---|---|---|---|---|---|
| 1,1 | 9 | 21 | 7 | 6 | 6 | 1, 22, 42 | 1, 1, 7 |
| 2,2 | 12 | 38 | 17 | 16 | 7 | 1, 5, 76 | 1, 1, 17 |
| 6,2 | 20 | 86 | 49 | 48 | 7 | 1, 12, 110 | 1, 1, 49 |
| 3,4 | 16 | 68 | 37 | 36 | 9 | 1, 6, 20 | 1, 1, 1 |
| 4,6 | 20 | 106 | 65 | 64 | 11 | 1, 8, 21 | 1, 1, 1 |
| 5,8 | 24 | 152 | 101 | 100 | 13 | 1, 10, 21 | 1, 1, 1 |
| 3,14 | 26 | 158 | 97 | 96 | 19 | 1, 6, 20 | 1, 1, 1 |
| 6,10 | 28 | 206 | 145 | 144 | 15 | 1, 12, 25 | 1, 1, 1 |
The extra triangle is a b(m+1) c(m+1). Rungs have degree k+5 in all eight.
**Largest edge-disjoint cross family = 2m+1 in these shapes.** At most: every cross triangle uses one of the 2m+1 B-C edges that occur. At least: give the rungs alternately to a and x (checked by program: 2m), and add a b(m+1) c(m+1) (by hand: its two edges at a are free).
Clusters by the repaired definition, all N = 1..V+1: each corner in exactly one cluster, sizes < 5N, near <= 5NV/2, F_cl <= 10V^2/N + 22V, #cross <= 2F_cl + F_3bad, F_3bad <= #cross: no failure. Example V = 28, N = 7: #cross 197, F_3bad 190, F_cl 5.

## 4. (LOW*)
- PROVED: a triangle with all edge degrees < D uses a short B-C edge, and such an edge is in fewer than D triangles. So with e short B-C edges there are fewer than eD short cross triangles. With only O(V) B-C edges that is O(DV). Hence the 2m rungs cannot all be made short without losing order V^2 cross triangles. The same holds for A-B and A-C edges.
- A counterexample of this type needs order V^2/D short edges in EACH of AB, BC, CA. Here AB and AC have order V^2 edges, half of them or more of degree <= 4 in all eight shapes, but BC has only 2m+1 that occur.
- Splitting corners of B and C further, so that each long rung becomes many short edges, uses new corners; whether order V^2 short B-C edges can be reached this way is OPEN. I have no argument either way.
- Theorem B kills the degree-free route (X), not (LOW*).

## 5. REPAIRS.md
- Definition: each leaf has one highest small node, whose parent is big (or is a big leaf when N = 1), so exactly one cluster. A segment has < N leaves before its last node, which adds < N (chain node), < 2N (lowest node), or < 4N / < 5N at the root: < 3N and < 5N hold. Counts: paths <= 2l-1, big children of branch nodes <= 2l-2; a path ending at a lowest big node has a full last segment or none open. 3V/N and 2V/N hold.
- Lemma 2: the root exception (at most 5 tetrahedra) is right; case (a) with y the first node below the segment is right; 6V^2/N + 4V^2/N.
- Repaired corollary: T_D/V^2 <= (5/2)DN/V + 20/N + 44/V + eps <= 21 eps + o(1). Correct. Its hypothesis is false by Theorem B for eps < 1/84.
- "Equivalent to (X) with N >= 1/eps": true if N >= 1/eps is written INTO (X). From (X) as first stated it does not follow, since clusters for a larger N need not be unions of those for a smaller N. Harmless, as both are false, and (X) alone would give (LOW*) directly.
- Lemma 5: with m+1 = k+2 = N the three groups are single clusters of size N with 2N(N-1) triangles, so a < 2 is impossible. Confirmed.
