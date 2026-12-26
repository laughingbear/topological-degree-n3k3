# REPORT S18: cold review of one-reader items (2026-12-24)
Reader: Claude (helper S18). I wrote none of the reviewed texts. I re-derived each item by hand, line by line, and tested it with
my own exact programs (whole numbers and fractions only; lib18.py etc. in this folder). Nobody else has read this report. No human has checked any of it.

## 1. Verdicts
| item | statement | verdict |
|---|---|---|
| 1a | S13 Cor. 2 for every triangulation without new corners: f4 = E - 3V + 6 + 2e', 2D = V - 3 - e' + even(Tr) | CORRECT |
| 1a | Prop. 2 and Lemma 0, which 1a uses | CORRECT (re-derived) |
| 1b | Cor. 4: D >= (m-2)/2 and F/2 - D >= (m-2)/2 | CORRECT, every V >= 5 |
| 1b | "each row uses the degree only through Lemma 3" | CORRECT for all rows (S),(T),(Z),(O),(Fa),(Fb),(Fc),(Fd) |
| 1b | bounds (1)-(12) with abs(d) + (m-2)/8 | CORRECT for V >= 7 and V = 6, M = 0. GAP for V = 5 and V = 6, M = 1 (not proved by rows); statement true there, repair R1 |
| 1b | examples 2V^2 - (17/2)V + 9/2; 32V^2 - 136V + 72 - ...; (O) row; equality for cyclic odd V | CORRECT (Odd = 2V for cyclic odd V, computed) |
| 1c | Theorem 5 (a)-(e), all V >= 6 | CORRECT, provided the face-orientation rule is stated (repair R2); wording of N_v in (e) unclear (R3) |
| 2 | S14 short proof of Lemma 8 for M = 0, incl. renumbering, g, last line | CORRECT; three short wording gaps (R4) |
| 3 | S12 product-rule translation (sec. 2) | CORRECT under the same face rule (R2) |
| 3 | S12 Theorem E (E1),(E2),(E4) and its Corollary (only what Theorem F uses) | CORRECT (re-derived; agrees with S15) |
| 3 | S12 Theorem F | CORRECT |
| 3 | remarks (i), (ii), (iii) | CORRECT; (ii) needs one clause (R5) |
| 4 | S11's three bounds 112/112/416 | CORRECT; M cancels; same conditions as Theorem 1 |
| 4 | "better than (8) when 2E3 < Odd"; "(7), (8) stay the best" | CORRECT; the second holds for (8) exactly when Odd <= V(V+1)/3 (R6) |
No item is WRONG. I found no counterexample.

## 2. The one point that matters for all of item 1c and item 3: the face orientation
"Oriented by its outer side" can be read two ways (outer normal first or last). They differ by a sign on every tetrahedron. Bounds,
Cor. 2 and Cor. 4 do not notice (they are symmetric under the swap d -> -d, p <-> q, D -> F/2 - D, even <-> odd). But Theorem 5 and
S12's translation are true only with the boundary rule; my control run with the other rule makes Theorem 5 (a)-(e) fail in every
case (3/3 shapes, 66/66 pairs). Both proofs already use the boundary rule silently (S13: "(-1)^k against the increasing order";
S12: "o(t) = (-1)^k chi(Q)"). So the texts must say it (R2).

## 3. Repairs (full text)
**R1 (S13 Cor. 4, add after "For -d use the mirror image.").** "This argument needs V >= 7, or V = 6 with all edges, where Theorem 1
is proved by the rows. For V = 5, |d| <= 1 and m = 4, and all bounds hold with |d| + 1/4 (several with equality). For V = 6 with one
missing edge ab, P is the bipyramid over the tetrahedron B of the other corners, and the two simplices a+B, b+B triangulate it. They
induce opposite orientations on B, so g(a+B) and g(b+B) are not both 1 or both -1, and |d| <= 1 by Proposition 2; with m = 5 all
bounds then hold with |d| + 3/8."

**R2 (S13 sec. 1 and S12 sec. 0; same sentence in both).** "Faces are oriented by the boundary rule: if the five corners
x_0, ..., x_4 are positively oriented, the face without x_k carries the sign (-1)^k against the order of the other four (outer normal
first). The tetrahedra of K carry the orientation they have in the boundary of any simplex t + z, z a further corner. With the
opposite rule all tetrahedra change sign: d, A_1, p - q change sign, D becomes F/2 - D, odd and even sets exchange, and Theorem 5 and
the product-rule translation fail."

**R3 (S13 Thm 5(e), replace the sentence "The members of N_v are ... these two.").** "By Gale's rule in the circle of the
remaining corners, a pair of neighbours there is a pair of neighbours in the circle 1, ..., V, except the new pair {v-1, v+1}
(indices mod V). So N_v consists of the facets T = {v-1, v+1, a, a'} of P - v with {a, a'} a pair of neighbours in the new circle
disjoint from {v-1, v+1}; there are V - 4 of them, as (a) of the degree text requires."

**R4 (S14 sec. 5, three insertions).**
(a) After "so they are T = u135 and its three neighbours u123, u345, u561": "(The three tetrahedra of the fan at the inner sides u13,
u35, u51 are different and their fourth corners are new, since the fan has exactly three inner sides; a coincidence would make a
border pair lie in two triangles.)"
(b) Replace "(Six vectors in 5-space have a relation; the supporting functions of the tetrahedra at vu give the signs.)" by: "(Work
with the vectors (1, x) in R^5. Modulo the span of v and u the images of 1, ..., 6 are the extreme rays, in this cyclic order, of a
pointed cone in R^3, whose facets are the images of the six tetrahedra at vu; on an affine slice they form a convex hexagon. For
a, b, c, d in cyclic order the diagonals ac and bd cross, which gives positive alpha, beta, gamma, delta; lambda and mu are then
fixed. The relation is unique up to a factor by general position.)" Here a "supporting function" of a face is an affine function
that is 0 on the face and positive at all other corners of the polytope in question.
(c) After "The hexagon can be renumbered ...": "(Fix f1, f2, f3 first. Both maps keep {1,3,5} and {2,4,6} and act on 14, 25, 36 as a
3-cycle and a transposition, so every order of the three ratios is reachable.)" Optional shorter reason for g: "g vanishes on the
line through 2 and 5 of the convex hexagon of (b), which separates 3, 4 from 6, 1."

**R5 (S12 remark (ii), add).** "The proof uses no property of cyclic polytopes, but we know real maps that satisfy the hypotheses
only on cyclic shapes; for other shapes only sign systems are known (section 4)."

**R6 (S11 wish 3, last sentence, replace).** "If only E3 is known, (7) is the only combination of (1) to (6) without M that uses
no other edge count. If only Odd is known, (8) is the best such combination exactly when Odd <= V(V+1)/3; for larger Odd the bound
(1) without M is better."

## 4. Derivations (short form; full lines in NOTES.md)
- 1a: three equations (Euler of the ball, 2f3 = 5f4 + F, Euler numbers of edge links: 2-sphere inside, disc on the border, sum
  3f2 - 6f3 + 10f4 = 2e' + E) give f4 = E - 3V + 6 + 2e'; with Prop. 2, 2D = (F - f4)/2 + even = V - 3 - e' + even.
- 1b: 4d = sum w_v - A_1 = sum w_v + q/2 - D exactly, so Lemma 3 holds as 4d + D <= sum w_v + q/2 (equality); D >= (m-2)/2 by Cor. 3(ii)
  (pulling from the corner with m edges, e' = V - 1 - m). The rows bound sum w_v; d enters nowhere else. For d < 0 the mirror.
- 1c: lambda at i_k = (-1)^(s + i_k + k); product 1; alternation <=> all positive; d = C(h,2) by Gale from corner 1; wrap facets
  {1,i,i+1,V} have sign (-1)^(V+1); in (e) three lambda on {v-1,v,v+1} and two on the other pair agree; 3a + 2b odd forces a = 1.
- 2: verified each inequality; renumbering group = S3 on the long diagonals; g exists (both the text's way and the hexagon way).
- 3: sorting cost 6,3,2,3,6 = k mod 2; prod sign alpha = (-1)^k prod_{i != k} phi = (-1)^k chi(Q) phi(t) = s_t. Theorem F from
  N1 = N1' = 0, (E1), (E2) with p_w = 2m_w - 4, (E4). Remark (iii): negative t has 1 or 3 negative alpha.
- 4: 2(2)+3(5) = 560|d| <= 90V^2 - 330V + 20E3 - 15E4 (36M - 36M); 2(3)+3(5) same with 10 Odd; 18(4)+4(2) = 832|d| <= 126V^2 - 498V
  + 40E3 + 18 Odd (-72M + 72M). Crossing points for R6 computed by hand: all at Odd = (V^2 + V)/3.

## 5. Exact tests (own programs; 0 failures everywhere except in the planted controls)
| test | data | size |
|---|---|---|
| Cor. 2, Prop. 2 (incl. d = sum g), Cor. 3(ii) | 600 paraboloid shapes V 7-11, M 0-15; all 431 with 10 corners; every 10th with 11 corners (1,394); cyclic V 7-15 | 6,508 maps; 27,471 (map, triangulation) pairs, e' = 0..14; 35,000+ corner checks |
| Cor. 4: D, F/2 - D >= (m-2)/2; bounds (1)-(12) and S11's three with abs(d) + (m-2)/8; six rows with 4d + D, map and mirror | same, plus 400 shapes with V = 5, 6 (4,000 maps) | 10,508 maps; slack 0 in the (O) row for cyclic odd V |
| Theorem 5 (a)-(e) | V = 6..17, three point sets each, all five-sets | 36 shapes, 1,938 pairs (v,T) |
| Lemma 8 geometry (both fans of middle type) | all 431 + all 13,935 neighbourly shapes; 3,000 random shapes | 64,251 edges of degree 6 with M = 0: never both; 240 "both" cases with missing edges: predicted missing pair in all 240 |
| S12 translation, (E1), (E2), (E4), Corollary, (iii), Theorem F | random maps (108 + 60 shapes), twisted-cubic maps on cyclic shapes with random sign changes | 77,850 pairs; 3,808 corners; 60 rule maps; 10 Theorem F instances (V = 7..15) |
| S11 "stay the best" | adversarial max-min over M of the six bounds, V = 7..60 | 4,698 cases, never above (7) or (8) |
| controls | "+e'" in Cor. 2; (m-1)/8 in the (O) row; opposite face rule in Thm 5 | fail 117/120; 5/5; all |
Largest |d| in the random tests is 6; the cyclic maps reach (V-1)(V-3)/8 = 21 at V = 15. Tests check bookkeeping, not proofs.
Search (not a test): 129,300 twisted-cubic maps in random orders on the 431 shapes with 10 corners; none satisfies the product rule at
all facet+corner sets, so Theorem F was tested on cyclic shapes only.

## 6. Safe wording for tonight
- 1a: "For every triangulation of P without new corners, with e' inner edges, f4 = E - 3V + 6 + 2e' and 2D = V - 3 - e' + even(Tr)
  (AI-found, two AI readers with separate exact programs, no human check)."
- 1b: "For V >= 7 every bound (1)-(12) stays true with |d| replaced by |d| + (m-2)/8, m the largest number of edges at a corner
  (V = 5, 6 separately); with all edges 12|d| <= 2V^2 - (17/2)V + 9/2. The leading constant does not change. (two AI readers)"
- 1c: "With the boundary rule for faces, the alternating maps on the moment curve have all five-sets odd, D = (V-3)/2,
  d = h(h-1)/2 with h = floor((V-1)/2), q = 0 for odd V and q = V - 3 for even V. (two AI readers; d for odd V was known)"
- 2: "A second proof of Lemma 8 for M = 0 uses only supporting functions; it is checked in Lean, and the text has been read by a second
  AI reader." Do not call the text machine-checked: Lean checks its own version, not this prose.
- 3: as S12 sec. 8, plus R2 and R5; status "two AI readers".
- 4: "Combining the bounds of Theorem 1 gives 112|d| <= 18V^2 - 66V + 4E3 - 3E4 (stronger than (7)), 112|d| <= 18V^2 - 66V + 2Odd - 3E4,
  and 416|d| <= 63V^2 - 249V + 20E3 + 9Odd (stronger than (8) when 2E3 < Odd)." Two AI readers.

## 7. Not checked
Theorem E beyond (E1), (E2), (E4) and its Corollary (S15 did it); S12 sections 1, 4, 5 (SAT counts, the "stable version", remarks
there); S13 sections 2, 5 and Cor. 1, Cor. 3(iii); the Lean files of S14; Lemma 0's sign convention for g(X) only through tests
and Lemma 1. No literature search for these items.
