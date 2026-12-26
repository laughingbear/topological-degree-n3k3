# B544: report on f-smaller-theorems/PART1.md (addendum 55, part 1)
Reader: Claude. No human has checked this. Read 2026-12-25, from 23:12 PT.

**Verdict: READY AFTER REPAIRS.** No theorem is wrong. One sentence of the summary is false (finding 1). One newly written proof has a gap that two sentences close (finding 2). The proof of 8V - 35 is right. The join example is right.

## Serious
**1. Summary item 3 is false, and the heading of section 11 says too much.** Item 1 of the summary lists "almost no edges in 4 or 6" among what a shape near 1/6 must have, and item 3 says that the spheres have "all these numbers at once". They do not. The source page (spheres, count "Other pairs") says that all but O(n) of the 4n^2 pairs (added corner, old corner) have degree 6. Own count (str.py, steps (a), (b)): n = 12: 461 of 576, n = 24: 2,069 of 2,304. Summed over the steps E6 = V^2/6 - O(V) for fixed n0. By Corollary 2.2 a convex shape near 1/6 has E6 <= 108 delta V^2. With E6 = V^2/6 bound (10) would give 0.1623, not 1/6. True is only what the page says: missing pairs, E3 and Odd.

OLD: 3. Counting alone cannot go below 1/6: there are surfaces that are not known to be convex and that have all these numbers at once.
NEW: 3. Three of these counts alone cannot go below 1/6: there are surfaces, not known to be convex, that have almost all pairs joined, about V²/6 edges in exactly 3 tetrahedra and about V²/3 edges of odd degree at once. (They also have about V²/6 edges in exactly 6 tetrahedra, which a convex shape near 1/6 cannot have.)

OLD: ## 11. Counting alone cannot go below 1/6
NEW: ## 11. Missing pairs, edges of degree 3 and odd edges alone cannot go below 1/6

OLD: V²·25^{−t} = n₀², so for fixed n₀ these are V²/6 + O(V) and V²/3 + O(V), what Corollary 1.10 asks for at 1/6. So no argument that uses only "3-sphere, almost all edges" can go below 1/6 by these counts.
NEW: V²·25^{−t} = n₀², so for fixed n₀ these are at least V²/6 − O(V) and V²/3 − O(V), what Corollary 1.10 asks of E3 and Odd at 1/6. So no argument that uses only "3-sphere, almost all edges" can show E3 ≤ (1/6 − ε)V² or Odd ≤ (1/3 − ε)V². The count of edges of degree 6 is different: all but O(n) of the 4n² pairs of an added corner and an old corner have degree 6, so these spheres have about V²/6 edges of degree 6, while a convex shape near 1/6 has almost none (Corollary 2.2).

**2. Proposition 5.3: "with positive coefficients" is not proved.** The projection along the plane of xyz shows only that the triangle vuw meets the PLANE of xyz: the lambda are positive, the mu only have sum 1. The sign of mu_z is used in the next line. It is true because xy, yz, zx are edges of P (all edges are present).

OLD: So for every w the triangle vuw meets xyz: λ_v v + λ_u u + λ_w w = μ_x x + μ_y y + μ_z z with positive coefficients, both sides with sum 1.
NEW: So for every w the triangle vuw meets the plane of xyz: λ_v v + λ_u u + λ_w w = μ_x x + μ_y y + μ_z z with λ_v, λ_u, λ_w > 0 and both sides with sum 1. The μ are positive too. None is 0 by general position. If exactly one is negative, say μ_x, bring it to the left: then a point inside the edge yz is a convex combination of v, u, w, x with positive weights, which is impossible because yz is an edge of P. If two are negative, the third corner is such a combination of other corners, which is impossible too.

## Small
**3.** Theorem 5.2 (iii): the claim quoted gives only t₁ ≤ l_v. That is enough. (Equality is true, but is not proved there.)
OLD: In a tree t₁ = 2 + t₃ + 2t₄, and t₁ = l_v by the claim in the proof of (T), section 1.3.
NEW: In a tree t₁ = 2 + t₃ + 2t₄, and t₁ ≤ l_v by the claim in the proof of (T), section 1.3.
OLD: so m₃ + 2m₄ ≤ t₃ + 2t₄ = l_v − 2.
NEW: so m₃ + 2m₄ ≤ t₃ + 2t₄ = t₁ − 2 ≤ l_v − 2.

**4.** "It depends on K only" has no reason. Here is one, derived by me.
OLD: β(v) is the least total cost over all choices. It depends on K only.
NEW: β(v) is the least total cost over all choices. It depends on K only, because the link L_v determines the hole: some corner u lies in only one hole tetrahedron (an end of the tree); by (c) these are exactly the corners with three neighbours in L_v, and the tetrahedron is u with these three. Cut it off and repeat.

**5.** Proposition 5.3, last line: that inner triangles are not in K is used but not said.
OLD: Finally all holes together have V(V − 5) inner triangles. ∎
NEW: Finally, an inner triangle of a hole N_v is never in K: neither of its two facets in Q_v is in K, so both tetrahedra of K at it would contain v and be the same one. All holes together have V(V − 5) inner triangles. ∎

**6.** Theorem 9.1: the reason for "already" is missing (it is on the source page).
OLD: If xy₂ occurs, up or uq is in 𝒞(K) already.
NEW: If xy₂ occurs, up or uq is universal in K; its degree is n − 2 ≥ 5, so it is in 𝒞(K) already.

**7.** Section 15, tags. The page (density note 1, version 2) is headed REVIEWED ONCE. The inequality of 15.2 was found by that reviewer and checked again by the main window. The list P1020 has R37 at 1R. "One earlier reader" and B200 stand on no page that I could open. Unless the drafter has a source for a second reader:
OLD: **Lemma 15.1 (TWO READERS).**
NEW: **Lemma 15.1 (ONE READER).**
OLD: **Proposition 15.2 (TWO READERS).**
NEW: **Proposition 15.2 (ONE READER).**
OLD: | 15 | B200 and one earlier reader | |
NEW: | 15 | one reader; 15.2 was found by that reader and checked again by the main window | |

**8.** Literature: LIT.md says that Google Scholar was never searched for any result.
OLD: MathSciNet and zbMATH were not searched for any of these.
NEW: MathSciNet, zbMATH and Google Scholar were not searched for any of these.

**9.** Undefined words in 13.2.
OLD: would already contain the open statement on edge-disjoint triangles.
NEW: would already show, by (i), that such shapes have only o(V²) triangles no two of which share an edge. That is open.

**10.** Section 14: the family of degree V²/16 − V/8 is on no page that I found. Leave the sentence out, or fill in the construction, before posting.
OLD: (A reader also recorded a family with degree V²/16 − V/8, for example 14 at V = 16; its construction is to be filled in.)
NEW: (nothing)

**11.** Reader entries, now that these proofs have been read (use only after repairs 2 to 5 are in):
OLD: The proofs printed here were written for this draft and have not been read
NEW: The proofs printed here were written for this draft and read by B544 (one gap in 5.3, closed)
OLD: the proof of 10.3 printed here is shorter than theirs and has not been read
NEW: the proof of 10.3 printed here is shorter than theirs; read by B544
OLD: the lower example was written for this draft: no reader, checked exactly for n = 3, 5, 7, 9
NEW: the lower example was written for this draft and read by one reader, checked exactly for n = 3, 5, 7, 9
OLD: | 14 | B201, B213 (the small movement of the vectors) | the example by `check_part1.py` |
NEW: | 14 | B201, B213 (the small movement of the vectors); the example: B544 | the example by `check_part1.py` |
The repair texts 2, 4 and 5 are mine and have had no reader.

## The questions put to me
- **8V - 35: right.** Derived again: all degree changes in a step, which edges are universal afterwards, the 4 + 2 + 2 = 8 edges, the start 21 at V = 7. The Paper 3 draft and the sewn-shapes page have the same statement and proof (marked as derived again by S6). Own program: 1,500 random sewing chains to V = 12, 20 or 30; never more than 8 added edges of C in a step, beta <= 8V - 35 always (largest 192 at V = 30). 8V - 35 < 10V - 45 for V > 5, so the ledger line L14 is true but weaker; update it.
- **Joins: right.** d = w^2 with w = (n-1)/2, V = 2n, n odd, gives (V-2)^2/16. It is below mn/4 = V^2/16 by (V-1)/4, so there is no conflict and the constant 1/16 is exact. The drafter's remark on P647 is right: Prop. 41.2 is an n-gon with a quadrilateral, linking number n - 2.

## Derived again
1.1 (all six sums), 1.2, 1.10, 1.11 and the leading constants; the sums for (10), (11), (12), Corollary 2.2, the numbers in Lemma 2.7; 3.4; 3.6; 3.7 (area count); 5.1, 5.2, 5.3; 7.1, 7.2, 7.3 (i) and (ii), 7.4; the degree sum in 8.1; 9.1; 10.3; the constant in 10.4; the sums over the steps in 11.1; the counts in 12.2; 13.1 (a), (d), (e); 13.2; 14.1; 15.1, 15.2.

## Tested by own programs (whole numbers)
- geo.py: shapes with all edges, V = 7 to 11, sewn with coordinates, most of them not cyclic: 2,423 maps, 21,489 corners, 0 failures. Tested: 5.1 (N1 from its definition), 5.2 (i) to (iii), 5.3, 7.1, 7.2, c <= 12b, first part of 7.4, 10.2, cost(v) = w_v - x_v + y_v and its bound, 3.6. This fills a hole in check_part1.py, whose shapes were nearly all cyclic. The largest |d| was 5, so maps near the maximum were hardly tested.
- six.py: Theorem 6.1, all signs: no solution; without the rule for 12345 there is one.
- e121.py: Example 12.1: 114 edges, 98 tetrahedra, signs 90 and 8, 68 edges not of degree 4, degree 23.
- sew.py, str.py: see above.

## Only read
1.3 to 1.9, 2.3 to 2.6, 3.1 to 3.3, 3.5, 4, 6.2, 7.3 (iii) and its finite step, 8.1 steps 1 to 6, 10.1, 10.2, the proof of 11.1, the certificates of 12.2, 13.1 (b), (c), section 16.

## Not reached
The Projects tool is not available to me; I used the machine copies in src/pages and P1020.md. The ledger itself, the archives on the PC, the Lean files and the full text of 9.2 were not opened. The reader numbers B196, B200, B201, B213 stand on no page I could open. Tags of 3.1, 3.2, 3.4: the Paper 3 table counts one reader, the handoff page names S13, S18 and S19; I left TWO READERS.
