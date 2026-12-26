# B341: cold reading of P822
**Verdicts.** Theorem 1: CORRECT. Theorem 2: CORRECT. Lemmas 1-5: CORRECT (two one-line additions). Headline: WRONG as worded ("V^2/18 for every size"), repair below. Section 8: point 1 CORRECT given the wording of (LOW*); points 2, 3, 4 NOT CHECKABLE here; one GAP ("nothing here is convex"), repair below. No counterexample found.

## Attack by my own program (rk.py, run1.py, run2.py, sym.py; the author's programs not opened)
"Far/near" was taken from the actual sign of the determinant, not from Lemma 2. Whole numbers or fractions only.
- Rule 2: M = 1, m = 3..10; M = 2 and 9, m = 3..6. Rule 3: m = 3..9 (all choices for m <= 6, five choices each for m = 7, 8, 9).
- Each time: K closed, all coefficients +-1, all tetrahedra positive, every triangle in 2 tetrahedra, edge links one circle, corner links spheres, cover number 1 at 20 (rule 2) or 8 (rule 3) random directions.
- Every pair of cones meets exactly in its common face (exact test): rule 2 with M = 1 for m <= 5 and M = 2, 9 for m = 3; rule 3 for m <= 5.
- Rule 2: V = 3m, all members are triangles of K, no common edge, number floor(m^2/2). (V,E,F) agrees with section 9 for m = 3..10; m = 11, 12 not run.
- Rule 3: same corner set for every choice; "edge B_j C_(k+1) present exactly if switched" true for every free switch; V <= 8m/3 + 3; number of free switches >= (N^2-1)/3.
- Lemma 1: 10,980 cases (m = 3..7, M = 1, 3, 11, i from -m-2 to m+2, indices 0 and m+1 included), all true.

## Derived again, for all allowed values
- All 11 determinant formulas (cells, F, G, p): symbolic identity, plus every inequality by hand from 4 <= P+R <= q/2, P,R >= 2, q >= 16. All strict.
- Lemma 2: all residues for both rules, all four sides. Three end cases hold for the reason given: j = 1 goes up; top row goes down; on the right side in rule 3, i <= -3, so both near cells exist.
- Boundary signs: dT = G, dK = 0, and p*(A*r) = -A*(p*r). G1-G4: correct. p lies strictly inside N_i; the bounds hold with 3.5 where the page says 3.
- Lemma 4: correct for every type of triangle in G; G4 never contains the edge B_1C_1 because m >= 3.
- Lemma 5: correct (constant degree, local degree >= 1 at every point). Moving into general position is safe: finitely many strict signs, degree unchanged.
- Section 6: stripe count (m-1 for both parities), member count, and each of the three cases (j,k<m; j=m or k=m; the corner (1,m)): correct.
- Section 7: number of cells per class, V <= 8m/3+3, exponent (1/3)(3/8)^2 = 3/64, division by V! = 2^O(V log V): correct.

## Small additions
1. Section 5: say why every A_i is a corner of K. N_i is empty or a disc with boundary, so N_i is not all of dS_i and D_i is not empty. All B, C occur in G1.
2. Section 7: say that V does not depend on the switches (each stripe that can receive a free switch cell also has fixed cells). For sizes in between, put a fixed number of labelled new corners in one after another; removing them by name gives the old complex back, so different complexes stay different.

## Repairs
**R1, headline.** Theorem 1 gives floor(V^2/18) only for V = 3m, m >= 3. For other V, extra corners inside tetrahedra give V^2/18 - O(V). Write "for every V divisible by 3, V >= 9", or "(1/18 - o(1))V^2 for every size".

**R2, "nothing here is convex" (section 0; section 8 point 4).** What is shown is a straight sphere at these coordinates. It is not shown that the COMBINATORIAL sphere of Theorem 1 is not the boundary of some convex shape elsewhere. If it were, (LOW*) would fall. So write "not known to be an example against (LOW*)" for Theorem 1.
A statement that is proved, by counting: take rule 3 and switch at most m^2/30 free cells up. A_(j-k)B_jC_k with j-k = 0 mod 3 and j, k < m is a triangle of K unless the cell Q(j-1,k) goes up (segment C_kC_(k+1) at B_j, far by Lemma 2). Each cell going up costs at most one member, and forced cells and the sides cost O(m). So at least 0.3m^2 - O(m) = Omega(V^2) edge-disjoint triangles remain. There are 2^(Omega(V^2)) such spheres but only 2^(O(V log V)) convex ones. Hence: **for large V, most of these straight spheres with order V^2 edge-disjoint triangles are not the boundary of any convex shape.** (Program, about 10% switched: m = 8, 11, 14, 17 keep 20/22, 36/41, 58/66, 86/97.) This argument is mine and has no second reader.

## Section 8
1. Follows, if (LOW*) says that the number of edge-disjoint triangles is o(V^2) or has a constant below 1/18 (its wording is not on the page; please add it). The 3-space part is also right: no member contains o, all other corners have w >= 0, so after a small move and division by w one gets 3m-1 points in real 3-space with floor(m^2/2) triangles, no two crossing, no two with a common edge.
2. Rests on "helper 3's Theorem C" and "helper 1's pair lemma": not read. Treat as a guide, not a consequence.
3. **NOT CHECKED:** I had no Projects tool, so P723 (R84) was not read. The step is valid only if R84 covers this position: "line" and "plane" are meant after projection from the centre. In 4-space the A's lie in a 2-dimensional plane through the centre, the B's and the C's each in a hyperplane through the centre, and a convex shape may move each corner along its ray. If R84 assumes corners on a true line, or in a true 2-dimensional plane of 4-space, then "R84 truly needs convexity" does not follow. The corner o is harmless (at most V/2 edge-disjoint triangles contain it). Quote R84's hypotheses next to this point.
4. The first sentence needs R2. The n^(3/2) claim rests on S3, Theorem P: not read.

## Literature (8 web calls, the limit)
- Nevo, Santos, Wilson, arXiv:1408.3501 (version 1 read in part): Theorem 1.5 (order n^(3/2) in the exponent for geodesic 3-spheres) and Lemma 1.6 (upper bound of order n^2) are quoted correctly. With Theorem 2 the exponent for geodesic 3-spheres is of order n^2 exactly. They also ask whether the limit of log g_d / log s_d is zero or positive; Theorem 2 does NOT settle this for d = 3, a factor log n stays open.
- Their Corollary 4.11 has one point set in 3-space with 2^(order n^(3/2)) triangulations. Theorem 2 uses the same rays for all switches, so it gives one set of n rays in 4-space with 2^((3/64-o(1))n^2) simplicial fans: worth stating.
- I found no earlier order-n^2 exponent for geodesic 3-spheres and no earlier straight triangulation with order n^2 edge-disjoint triangles. The search was short, so "new" is not established. Not looked at: papers citing 1408.3501, and Karolyi-Solymosi, "Almost disjoint triangles in 3-space" (known to me from memory only), the closest older question.
- **Credit line to check:** arXiv:2612.06757 is an unrelated machine-learning paper. If "hexagon:" is a different server this may be fine; I could not find Pak's text, so neither the credit nor the coordinates' origin is confirmed.
