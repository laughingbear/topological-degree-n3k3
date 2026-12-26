# B261: review of P743 (cold reader, Opus 5.6, 12-25)
**Result.** Theorem N is true, also for all shapes grown by corners infinitely close to old ones, but the written proof does not cover the grown shapes; a short repair does, and gives the better bound D >= c^2 V/(20(k+1)). The (LOW*) bound is proved only for groups fixed in advance. For grown shapes its proof breaks, so "1/8 follows for all shapes grown by close corners" is NOT proved.

## The gap
"Nested" has two meanings.
- **Fixed groups:** tree and all group vectors chosen first, then every size ratio child/parent -> 0. The face list then does not depend on the order in which groups are shrunk (derived; 40/40 trees tested). P743's proof expands a whole segment at once, which needs this.
- **Grown:** the new pair {p,x} may be chosen after looking at all earlier corners. In x = p + e a2 + e^2 a3 + ... the point a2 may be an old corner that was itself split later than p's node. Then the order of the expansions may not be changed.
In grown shapes two steps of P743 are false for the tree of the growth (EXACT):
 - "at most 2 far tetrahedra per (s,t,q)": 3 found in sewn V = 20, 5 at V = 28.
 - "at most 3V edges st at a contracted group": sewn shape with V = 8, growth rule in t5.py, group {0,6}: 13 outside edges, allowed 12. Largest excess found for sewn V = 20, 28, 36, 44: factor 1.40, 1.86, 1.99, 2.15.

## Repair of Theorem N (both classes)
Keep the real time order. Fact: a tetrahedron of the final shape whose 4 images at time T are different is a tetrahedron at time T, and each one at time T has exactly one descendant (an outer triangle has one tetrahedron on each side). So count a far tetrahedron at its LAST split v.
 - Cluster = leaves of a segment, or ALL small leaves of one branch node together. Cluster size <= (k+1)N, near <= V(k+1)N/2.
 - v in a segment with bottom point y: the corners are a (small child), one below y, and s,t outside. When y is born this is already a tetrahedron at the point y: fewer than 2V per segment, 6V^2/N in all.
 - v a branch node: the tetrahedron contains a big child of v: fewer than 2V per big child; at most 2V/N big children: 4V^2/N.
 So F_far <= 10V^2/N without k. N = 20/c and W1: **D >= c^2 V/(20(k+1))** (V < N is trivial). QED
 With 4 points or fewer at time T a quadruple has two sides, so 2 instead of 1; harmless. Leaves that are no corners can be cut off the tree.

## Verdicts
| claim | verdict |
|---|---|
| Theorem N, fixed groups | CORRECT (constant 30k(k+1) included). Small repair: if the projected group has only 2 points, count its edge with its two normals; N need not be whole |
| Theorem N, as defined / grown shapes | CORRECT WITH REPAIR (above) |
| node, chain, segment counts; cluster sizes; (4),(3,1),(2,1,1) | CORRECT |
| T_D <= (4k+10) D V^(3/2), (LOW*), 1/8 | fixed groups: CORRECT (m, then D, then V; k fixed). Grown shapes: GAP, not repaired; no counterexample to the statement. Known separately for sewn shapes (L24) |
| every grown shape is nested, k <= 5 | CORRECT for the grown meaning, even k = 2 (up to 5 points nothing is to be checked), so D >= c^2 V/60. WRONG as "generic pair {p,x}" in the fixed meaning |
| cyclic | CORRECT: insert on the moment curve. With suitable fixed groups my program also gave F = V(V-3)/2 at V = 18, 24 (EXACT for these) |
| Shemer sewing | CORRECT: edge pq, left-out facet pquv: x = p + e q - e^2 u - e^3 v + e^4 w sees exactly the facets at pq except pquv. Not covered: Gale sewing |
| "infinitely close" enough? | YES: only general position of all points and closeness to p; the direction is free |
| W1 to W4 | CORRECT (W3 needs one common order for all b, as stated; W4 needs K <= V/2) |
| groups lemma, section 3 | CORRECT, sizes chosen last |
| section 1 | CORRECT: (LOW*) => D -> infinity, 2F <= (3D-2) lambda, at most order V^(1/2) by this route. Its last bullet (pair rule) agrees with P742 as written; not derived |
| sections 6 to 8 (searches, spheres, literature) | NOT CHECKED |

## Extra
- **Wider class (hand proof, one author, UNREVIEWED):** every shape grown so that each new corner x sees only facets at ONE old corner p, and p stays a corner. Replace x by p + e(x-p): the same facets are seen. So D >= c^2 V/60 there.
- **k:** it is lost only in the cluster size. The bound holds for k depending on V: D -> infinity while k = o(V); a D of order V needs k bounded in this proof. The (LOW*) bound (fixed groups) is o(V^2) while k = o(V^(1/2)).

## Tests (own programs, exact; t1 to t5)
29 grown shapes (cyclic, sewn, random, dense, V = 18 to 26): 0 violations of the repaired counts and of "exactly one descendant". 20 fixed-group shapes (F/V^2 up to .438): 0 violations of P743's counts and of the T_D bound. Final constants say nothing at these V; the tests check the steps. ../long-edge/ was not opened.
