# REPORT, reader B, round 15 (review B190), 2026-12-24 ~21:35 to ~23:30 PT
I am a cold reader and wrote none of the texts. I read BRIEF.md, ROUTE-B-REPORT.md, texts/S5-REPORT.md (Lemma (i)) and the definitions in P692/P693.
All programs are my own, in work/: exact integer determinants (Bareiss), my own facet program and my own SAT model. I did not use the author's code. Details and numbers are in NOTES.md.

## Verdicts
| # | claim | verdict | derived again / only read |
|---|---|---|---|
| 1 | Shadow picture and heredity | **CORRECT** | Derived again, both directions. EXACT check of both directions on all 431 shapes with V = 10 and the 15 record files. |
| 2 | 3 E3 = F - m0 + m2 | **CORRECT** | Derived again, including S5 Lemma (i). EXACT check on every shape and sphere in data/. |
| 3 | R2 (and R1 from it) | **R2 CORRECT, as a computer proof.** My own SAT model gives UNSAT in all 15 cases with 3 solvers. **No hand proof found.** R1 from R2 is CORRECT. | R2: my own model plus EXACT data checks. R1: derived again. |
| 4 | E3 <= F/2 = V(V-3)/4, V >= 7, from R2 | **CORRECT** (it depends on R2) | Every line derived again; the counts were checked on the data. |
| 5 | The 10-corner pattern is impossible | **CORRECT** | My own model gives UNSAT with 4 solvers. Every 3 or 4 of the 5 edges give SAT. |
| 6 | CERT-degree7-edges.md | **CORRECT as stated**: 0 failures in my exact recomputation. One caveat, below. | Recomputed from the coordinates. |

## 1. Shadow picture: CORRECT
- **"If" direction.** Suppose every other corner p has signs (-,-,+,+,+) with respect to the simplex vuxyz. Then vuxy, vuyz and vuxz are facets. The link circle of vu contains the 3-cycle xyz, so it equals it.
  - This direction does not need all edges.
  - So heredity follows at once.
- **"Only if" direction.** This direction needs all edges.
  - Every edge ua lies in a facet without v. So the hole N_v has no inner edges.
  - The link of u in N_v is then a disc bounded by xyz with no inner corner: one triangle. So uxyz is a facet of P - v seen from v. That gives the sign of v; u is handled the same way.
- **Remark.** The author's sentence about "the fan of u" uses "N_v has no inner edges" without saying so. One added sentence fixes it; there is no gap in substance.
- **Check.** EXACT on all 431 shapes with V = 10 and on the records (V = 12 to 23): for every edge vu and every triple xyz, the shadow condition holds exactly when vu has degree 3 with link xyz. That is 5455 of 5455 and 656 of 656 edges, with 0 failures.

## 2. The count: CORRECT
- I derived S5 Lemma (i) again: the link of a would be the boundary of the tetrahedron bb'cd, with 4 corners, but a has V - 1 >= 5 neighbours.
- So the degree-3 edges of one facet are pairwise disjoint, at most 2. Then 3 E3 = m1 + 2 m2 and F = m0 + m1 + m2.
- No convexity is used. The identity, and j <= 2, hold in:
  - all 431 shapes with V = 10, all 13,935 with V = 11, the 100 with V = 12 and the 15 record files;
  - all 15,214 spheres in sph10/11/12.
- At V = 11 the E3 distribution agrees with the author's, with 208,494 degree-3 edges.
- Small wording slip: m0 is 1 at V = 12 and 0 at V = 14, so "0 -> 75" is loose.

## 3. R2 and R1
**My own SAT model** (work/om.py):
- one variable per 5-set orientation;
- every 3-term Grassmann-Pluecker relation (uniform);
- every 6-set splits 3|3;
- degree 3 written as shadow facts.

**Controls:**
- The true orientations of 10 real shapes are accepted (10 of 10).
- 20 false degree-3 claims are rejected (20 of 20).
- Inside the model (7 to 10 elements), "vuxy, vuyz, vuxz are facets and no other facet contains vu" implies all the shadow facts. So the OM wording is justified.

**Results:**
- All 15 cases of the link t of uw are UNSAT with CaDiCaL 1.5.3, Glucose 4 and Minisat 2.2. The 15 cases come from how t meets {x, y, z, z'}; t can not contain v, and the link of vw can not contain u.
- Without the edge uw the model is SAT for 7 to 10 corners.
- The same-link case is UNSAT with 7 corners and SAT with 6. So V >= 7 is needed in R1, and enough.

**EXACT data checks:**
- R2 never fails in 431 + 13,935 + 100 + 15 shapes. At V = 11 there are 126,943 pairs of degree-3 edges at a corner whose links share two corners. Links sharing three corners never occur.
- R2 fails in every sph11 and sph12 sphere and in 2253 of the 8218 sph10 spheres.

**Hand proof: NOT FOUND.** What I found on the way:
- **(a) Reduction.** By heredity a counterexample lives on at most 10 corners: v, u, w, x, y, z, z', a, b, c.
- **(b) Minimal core.**
  - The generic case needs only 8 shadow facts, plus GP and 11 six-sets:
    - a, b, c lie behind xyz from vu;
    - a, b, c lie behind xyz' from vw;
    - z, z' lie behind abc from uw.
  - The "mutual" facts are not enough, even with all the facts of vu and vw (SAT). These are: w behind xyz, u behind xyz', v behind abc.
- **(c) GP is not needed: Radon splits and a linking parity suffice.**
  - Parity lemma (PROVED, mod-2 linking numbers in R^4). With all edges, no segment crosses a tetrahedron. So a triangle crosses an even number of the 4 triangles of a disjoint tetrahedron. EXACT check: 42,000 instances in V = 11 shapes, 0 odd.
  - The model "one 3|3 split per 6-set + parity lemma + shadow facts" is UNSAT in the generic case. It is SAT without the parity lemma, and SAT without the edge uw.
  - The case t = xyz then has a one-line proof: xyz crosses exactly 3 of the 4 triangles of vuwz'.
  - The other cases have no GF(2)-linear certificate. The smallest cores I found have 49 (t = xya) and 451 (generic) parity facts: not readable.
- **(d) Heptagon lemma** (PROVED by hand, using the standard fact that 7 corners with all edges are in cyclic position). The corners v, u, w, x, y, z, z' stand in the cyclic order u z z' w x v y. EXACT check: all 3534 pairs at V = 10. This might be a first step of a hand proof.

**R1 from R2: CORRECT.**
- If a ≠ c, apply R2 at the corner x.
- If a = c, the link of x is a bipyramid with 5 corners, which is impossible for V >= 7.
- The words "or any two equal" are not needed.

## 4. The bound: CORRECT (it depends on R2)
- Facets with two degree-3 edges correspond to pairs (degree-3 edge e, degree-3 side of the link of e), and each facet is counted twice. EXACT: the sum of such sides equals 2 m2 in every shape.
- R1 then gives m2 <= E3, so E3 <= (F - m0)/2 <= F/2. That is slightly sharper than the stated bound, at no cost. Here F = V(V-3)/2.
- All the numbers in the report agree with my runs: 16, 20, 25, 36 against 17.5, 22, 27, 38.5. The spheres reach 23 > 22 and 28 > 27.
- The bound is V²/4, not below V²/6, as the author says.

## 5. The pattern: CORRECT
- UNSAT with 4 solvers (CaDiCaL, Glucose, Minisat, Lingeling). All five edges are needed.
- EXACT: the pattern, under any labelling, is absent from all shapes with V = 10, 11 and 12 in data/ and from the records. As a control, a 3-edge piece of the pattern is found in 80 of 200 shapes with V = 11, so the search works.
- Not checked: S5's 5852 patterns in the sphere with V = 200. That file is not in my folder.

## 6. Certificate: CORRECT as stated
- **Example 1.** V = 12, 47 facets, 7 missing edges.
  - Edge (2,10) has degree 7, link {0,1,3,4,6,7,8}. The 9 vector corners are exactly the edge and its link.
  - All 14 surface tetrahedra inside the 9 corners are positive, for every inner corner.
  - There are 8 level-1 hole pairs, all of pattern (5).
  - 20 five-sets obey the product rule (levels 1, 2, 3: 8, 6, 6).
- **Example 2.** V = 18, 108 facets, 27 missing edges.
  - Edge (12,15) has degree 7, link {1,2,5,6,8,13,17}, which matches the vector corners.
  - 13 surface tetrahedra are positive.
  - There are 11 hole pairs: 8 of pattern (5) and 3 of pattern (1).
  - 19 five-sets obey the product rule (levels 1, 2: 11, 8; there is no level-3 set inside the 9 corners).
- In both examples no 4 vectors are dependent, and there are 0 failures.
- **Caveat.** Neither shape has all edges, and the two ends of the degree-7 edge themselves miss edges. In Example 1 they miss 2-9, 2-11 and 10-5. In Example 2 they miss 12-4, 12-7, 15-0, 15-4, 15-7 and 15-11. No edge is missing among the 9 corners.
  - "ALL justified conditions up to level 3" should read "all conditions of the three listed kinds, inside the 9 corners".
  - Example 2 has nothing to check at level 3.

## Files
- NOTES.md and REPORT.md in this folder.
- work/: geo.py, comb.py, run_data.py, run_sph.py, om.py, test_om.py, om_shadow.py, r2sat.py, core.py, subsets.py, parity.py, parity_core.py, gf2.py, pl_check.py, pat10.py, patsearch.py, patctl.py, cert.py, hepta.py.
- Nothing was written outside /home/claude/round-15/reader-b.
