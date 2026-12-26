# B423: cold reading of P860 (version 2)

**Source.** The Projects tool was not available here. I read the PC copy [a folder of ours] (sha256 51cedd56...26d4e5d4). It should be compared with the project page. The folder listing showed the authors' program names; I opened none of them.

**Result.** No statement in sections 2 and 3 is wrong. Theorem E stands, and it has a shorter proof that needs neither L13 nor the D < 5 case. Section 4's counts could not be recomputed, because the page has no coordinates. Ledger lines 2, 3 and 4 need new wording.

## Verdicts
"Derived" = I redid the proof by hand. "Tested" = own program `check.py` or `lemA.py`.

| statement | verdict | basis |
|---|---|---|
| Lemma 1, T_D <= 2 N_D | CORRECT | derived, tested |
| N_D <= 2 T_D + 4 H_D | CORRECT (needs vertex links to be 2-spheres: true here) | derived, tested |
| (LOW*) <=> (JOIN) | CORRECT; shorter proof below | derived |
| "both <=> (NB)" | TAKEN AS CITED | not checked |
| Fact A, with B380's proof | CORRECT | derived, tested |
| Lemma 2, 2V - 4 + 2 R_h | CORRECT | derived, tested |
| Lemma 3, m <= V - 2 + R_h | CORRECT, convex only | derived, tested |
| Lemma 4, turning identity | CORRECT for uniform h; "each line at least 2 pi" is Fenchel's theorem, convex only | derived, tested in FLOAT |
| Lemma A (i) and (ii) | CORRECT; every constant rechecked, last one 5.803 <= 5.9 | derived; (i) tested in FLOAT |
| 0.6164 for the regular position | CORRECT (0.616444; turning/(pi mu) = 2.2329) | recomputed |
| Lemma 5 | CORRECT (closed walk without backtracking) | derived |
| cyclic V = 40: one line through 1,480 triangles; two 20-gons: 40 lines | CORRECT for the consecutive-edge rule; I did not check that this is the natural rule | recomputed |
| Section 4 table | CONSISTENT, NOT RECOMPUTED | arithmetic only |
| Section 4 readings, section 5 | CORRECT AFTER REPAIR | see overstatements |

## Tests
- Exact integers: 48 random convex shapes (V = 6 to 26) and 48 straight spheres made from them by 7,389 flips; D = 3 to 15 (1,248 cases). No failure of the inequalities.
- Exact signs: 576 directions on the convex shapes, 1,440 on the flipped spheres. Fact A and Lemma 2 (two random rules) never failed. Closed upward walks: 0 of 576 convex, 20 of 1,440 flipped. So such walks also occur outside P822.
- Lemma 4 on four spheres, 200,000 directions each: both sides agree within 0.007 (in units of 2 pi).
- Lemma A: 150 climbs, best rho/mu = 0.6137 on 10^6 fresh directions. SEARCH, not a bound.
- Table: F = V(V-3)/2 on the P762 rows, all ratios and percentages, T_8 <= flat places <= 2 N_8, N_8 <= 2 T_8 + 4 H_8, and degree sums all fit. Every row implies smallest sampled R_h = 0.

## Repairs
1. **Shorter proof of (LOW*) => (JOIN).** N_D grows with D, and H_D' <= 6F/D' because the degrees add up to 6F. So for every D' >= D: N_D <= N_D' <= 2 T_D' + 24 F/D'. Divide by V^2 (F <= V(V-3)/2), let V grow, then D'. L13 is not needed, and D < 5 is no special case.
2. **L19 in two lines.** Let M = largest number of edge-disjoint triangles. A triangle of T_D shares an edge with at most 3(D-2) others, so M >= T_D/(3D-5). Also M <= T_D + H_D <= T_D + 6F/D. So M = o(V^2) exactly when T_D = o(V^2) for every fixed D.
3. **Lemma 5:** add "without backtracking".

## Overstatements
1. Section 0.3 gives 0.5% to 2% of uniform directions for "every P822 sphere tested". It was measured only for m = 4, 6, 8, by B380 alone: 2, 9, 5 of 400 (0.5%, 2.25%, 1.25%). With so few hits these are rough estimates.
2. Section 4: Lemma 3 fails on P822 "as it must be". Not justified: the page proves convex => no closed upward walk, not the converse. (AC) itself allows for non-convex spheres without such walks.
3. Section 4, reading 2: Lemmas 2, 4 and A are proved without convexity. Lemma 3's conclusion for the natural rule was only tested on P822 (m <= 12, sampled directions). "Cannot prove the wall" is therefore proved for the turning budget only.
4. Section 5: (AC) is "stronger than the wall". Proved: (AC) implies the wall. Strictly stronger is not shown. "P822 spheres have many" walks should carry the percentages.
5. "Mean stay of a line at one edge" is not defined.

## Ledger lines (section 7)
| line | supported? |
|---|---|
| 1 | Yes. Add the scope and the new proof |
| 2 | Yes, but it must say which parts need convexity |
| 3 | Partly: "two programs" holds for m = 4, 6, 8 only; percentages are samples |
| 4 | Yes, with the limit in overstatement 3 |
| 5 | Yes, as OPEN |

**Corrected wording:**
1. PROVED (hand; readers B380, B423). In every sphere of tetrahedra T_D <= 2 N_D and N_D <= 2 T_D + 4 H_D; hence N_D <= 2 T_D' + 24 F/D' for D' >= D, and (LOW*) <=> (JOIN) for all convex shapes. The link to (NB) with all edges present is cited, not reread.
2. PROVED (hand; B380, B423). For all straight spheres: Fact A, Lemma 2, the identity of Lemma 4 (uniform h), Lemma A (absolute constant, astronomically large). For convex shapes only: Lemma 3, Lemma 5, and "each line turns at least 2 pi".
3. EXACT for the sampled directions. P822 spheres m = 4, 6, 8 (two programs) and m = 10, 12 (one program) have closed upward walks. Share of uniform directions, m = 4, 6, 8 only: 2, 9, 5 of 400 (one program). Convex shapes have none, by Lemma 3; the five P762 shapes agree in 300 directions each.
4. DOES NOT WORK: the turning budget (Lemma 4 with Lemma A) as a way to the wall, since it holds without convexity; "lines are rings" (false for cyclic shapes); (JOIN) as a reduction (it is the wall).
5. OPEN: (AC), a straight sphere without closed upward walks has o(V^2) edge-disjoint triangles. (AC) implies the wall; the converse is not known.

## Not checked
L13 (no longer needed), the (NB) equivalence, P822's theorem, P665, section 1's verdicts on other pages, and all raw counts of section 4, including the shortest walks.
