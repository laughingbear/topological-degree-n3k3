# Report of reader B562 on the shortened texts of Addenda 50, 51, 52, 55 and the front page (26 December 2026)

I am a fresh session of Claude. I wrote none of these texts. I am not a human, and this is not an independent check in the sense of a second person. "Old wording" is quoted exactly; "new wording" can be pasted.

## Verdicts

| text | verdict |
|---|---|
| Addendum 50 | **Mathematics correct and complete.** Nothing that is left uses something that was taken out. One hypothesis is missing in the Lean table (finding 5), small repairs (10) |
| Addendum 51 | **Section 12.1 is correct**, derived again; one reference should say that the step also holds with missing pairs (4) |
| Addendum 52 | **Theorems 1, 2, 3 and Lemmas 1 to 6 stand.** Two sentences on tests and sizes need repair (6, 7), one disclaimer is weaker than what follows easily (9) |
| Addendum 55 | **No theorem fell.** The first paragraph of section 6 and point 4 of the summary say more than is proved (1); the line on Lean at the top is wrong (3); a layout error (8) |
| front page | Consistent with the four texts, except two phrases (7a, 7b) |
| Lean folder | The theorems named are in the files named. **As it stands the folder does not build**, and the README has an unfilled placeholder (2) |

No theorem, lemma or bound is wrong. There are 14 findings.

## Findings, most serious first

**1. Addendum 55, section 6, first paragraph, and summary point 4: stated for all shapes, proved for shapes with all edges present; and only for bounded level.**
The definition of "level" itself is good. It fits Lemma 6.2 (derived again, and tested, see below) and rule (iii) of Addendum 51, section 6, step 1: a set X of level L gives a pair (T, v) of level L in the sense of Addendum 51, and X is even exactly if that pair is. But "Near 1/6 almost every pair ..." and "holds for almost all X of each fixed level" are said for all shapes, and the text then points to a proof for M = 0 only. "Beyond a four of them" is hard to read.

*Old (section 6):* "Near 1/6 almost every pair (v,T), T in N_v, has one of two sign patterns: *pattern (5)*, all five signs λ of v + T positive, or *pattern (1)*, exactly one positive, at a corner of T. The *level* of a set X of five corners is the smallest number of corners beyond a four of them, on the side of the fifth, with the fifth counted; level 1 means that X = v + T for a pair (v,T) as above. Near 1/6 the product rule (section 4), which says that the number of positive λ is odd, holds for almost all X of each fixed level. For shapes with all edges present both facts are proved in [Addendum 51](../n4-all-edges-below-one-sixth/README.md), section 6, step 1. They are not needed for the statements below."

*New:* "Two sign patterns of a pair (v,T), T in N_v, matter here: *pattern (5)*, all five signs λ of v + T positive, and *pattern (1)*, exactly one positive, at a corner of T. The *level* of a set X of five corners is defined as follows. For each corner x of X count the corners of the shape that lie on the side of x of the hyperplane through the other four, x itself included. The level is the smallest of these five numbers. Level 1 means that X = v + T for a pair (v,T) as above. The product rule (section 4) says that the number of positive λ is odd. For shapes with all edges present and 12d = 2V² − 12ηV² it is proved in [Addendum 51](../n4-all-edges-below-one-sixth/README.md), section 6, step 1, that all but O(ηV²) of the pairs (v,T) have one of the two patterns, and that for each fixed L the product rule holds for all but C_L·ηV² of the sets X of level L. Nothing is said there about sets whose level grows with V. These facts are not needed for the statements below."

*Old (summary):* "4. An edge that lies in exactly 5 tetrahedra breaks one of the sign rules that hold almost everywhere near 1/6."

*New:* "4. If all pairs are joined, an edge that lies in exactly 5 tetrahedra always breaks at least one of a short list of sign rules. Near 1/6 each of these rules holds almost everywhere for sets of five corners of bounded level (section 6). The level of one of the sets used here is not bounded, so this alone does not bound the number of such edges."

**2. Lean folder: placeholder, and a build file that does not fit the folder.**
(a) LEAN-README.md contains the line "@BUILDTEXT@". Replace it by what was really compiled, on which date and with which result, or delete it.
(b) `lakefile.toml` has no library `Priced2`, so the files with the main result of Addendum 51 are not known to `lake build`. It also names libraries, among them default targets, whose folders are not there. A plain `lake build` will stop with an error. *New:* `defaultTargets = ["TwoPolygons", "LeanShapes", "StraightSph", "BelowSixth", "Priced", "Priced2"]`, exactly these six `[[lean_lib]]` blocks, and for the last one
```
[[lean_lib]]
name = "Priced2"
globs = ["Priced2.+"]
```
The names that have to go are in the separate list. (Every `import` in the folder finds its file; I checked this for all 598 files.)

**3. Addendum 55, line "Lean" at the top contradicts section 10.**
*Old:* "Checked in Lean 4, in general position: the nine bounds of Theorem 1.1 and Corollary 1.2, the six inequalities behind them, and, for shapes with all edges present only, the bound (12) of Theorem 2.1. Nothing else in this text is checked in Lean (section 10)."
Propositions 1.9 and 1.11 and most of Corollary 1.10 are checked too (`best_sums`, `closed_O_euler`, `corollary_3`).
*New:* "Checked in Lean 4, in general position: the nine bounds of Theorem 1.1 and Corollary 1.2, the six inequalities behind them (Proposition 1.8), Propositions 1.9 and 1.11, Corollary 1.10 without the statement on min(p,q), and, for shapes with all edges present only, the bound (12) of Theorem 2.1. Apart from the row (Fc) for such shapes, nothing else in this text is checked in Lean (section 10)."
In section 10 add after "Proposition 1.11": " (there Euler's relation E = F + V is a hypothesis; for closed 3-manifolds it is a standard fact)".

**4. Addendum 51, section 12.1: a step is used for shapes with missing pairs, but quoted from a proof written for shapes with all edges.**
The step is true in general; the reader has to be told. *Old:* "(Step 3 of Lemma 3)". *New:* "(as in Step 3 of Lemma 3; this part of the step does not use that all edges are present, see also (I4) in Addendum 55, section 3)". I found the rest of 12.1 correct.

**5. Addendum 50, section 3, first row of the table: a hypothesis is missing.**
`twelve_degree_le` has the hypothesis that all n points are corners of the hull. Without it the wording covers point sets with inner points, about which the theorem says nothing.
*Old:* "n ≥ 6 vectors of ℝ⁵ in an open half-space, any five independent (these are n points of ℝ⁴ in general position);" *New:* "n ≥ 6 vectors of ℝ⁵ in an open half-space, any five independent (these are n points of ℝ⁴ in general position), all of them corners of their hull;"

**6. Addendum 52, section 12, first row of the table: a test may be credited to the wrong statement.**
*Old:* "three separately written programs, m ≤ 13 with random choices, all choices for m = 6, 7, 8: all signs, links, cover number 1 at random vectors. All pairs of cones compared for m ≤ 5". Section 2 now needs m ≥ 5, so "m ≤ 5" can only mean m = 5. In the full text the tests of signs, links and cover numbers and the comparison of all pairs stood in another place (see the separate list). I cannot tell from my files whether they were also made for the spheres of this text. Confirm it from the programs, or use:
*New:* "three separately written programs, m ≤ 13 with random choices, all choices for m = 6, 7, 8. B562, own program, whole numbers, M = 1: all choices for m = 5 and 6, eight of the 32 for m = 7, one for m = 8, 10, 12, 16: all signs, no border, cover number 1 at random vectors; for m = 5, 6, 7 also: same corners and same surface G for all choices, different choices have different edges".

**7. Two phrases of the front page, and one sentence of Addendum 52.**
(a) Row 52, last column. *Old:* "nothing about convex shapes, and no bound for the degree". Theorem 3 of Addendum 52 is about convex shapes. *New:* "not that these spheres are surfaces of convex shapes, and no bound for the degree".
(b) Entry on Addendum 55. *Old:* "3-spheres, not known to be convex, which show that three of these counts alone cannot lead below 1/6". The three counts are missing pairs, edges in 3 tetrahedra and odd edges; missing pairs are not in the list before. *New:* "3-spheres, not known to be convex, which show that the numbers of missing pairs, of edges in exactly 3 tetrahedra and of edges in an odd number of tetrahedra alone cannot lead below 1/6".
(c) Addendum 52, after the table of sizes. *Old:* "The number of points in all depends a little on the order in which the program takes the corners; the table gives one run of each. Other runs for m = 6 gave 230 to 242 points." The table has 263 for m = 6, which is outside this range, and 230 against 263 is not "a little". *New:* "The number of points in all depends on the order in which the program takes the corners; the table gives one run for each m. For m = 6 the runs gave between 230 and 263 points." (All values are far below the bound 73·15 of the proof.) I could not run `close3.py`; it was not among my files.

**8. Addendum 55, section 11: layout.**
"**Checks.**" follows a list item without an empty line and is shown as part of that item. "On December 26 this text was shortened; ..." follows the table without an empty line and is shown as a table row. Put an empty line before both. In Addendum 52 put an empty line before "**Files.**".

**9. Addendum 52, section 11.** *Old:* "Not that any of these spheres is, or is not, the surface of a convex shape." The front page says "not convex in general", and this does follow, by counting. *New:* "For no single one of these spheres do we say that it is, or is not, the surface of a convex shape. (For large n most of them are not: there are only 2^(O(n log n)) types of convex shapes with n corners, by Goodman and Pollack and by Alon, 1986.)" I quote the two sources from memory; look them up before printing: J. E. Goodman, R. Pollack, *Upper bounds for configurations and polytopes in R^d*, Discrete Comput. Geom. 1 (1986); N. Alon, *The number of polytopes, configurations and real matroids*, Mathematika 33 (1986).

**10. Addendum 50, small points.**
(a) Say where V ≥ 6 is used. Section 2.1, *old:* "Let v be a corner, m_v the number of its neighbours, and Q_v the convex hull of the other corners." *New:* "Let V ≥ 6, v a corner, m_v the number of its neighbours, and Q_v the convex hull of the other corners. (As V − 1 ≥ 5, Q_v is again a 4-dimensional shape whose facets are tetrahedra.)" V ≥ 7 is used only for "at most three" in Lemma 4, and so only in 2.5.
(b) *Old:* "“at most three” for V ≥ 7 is in a second set of files." (section 3; the text has straight quotes). All files are now in one folder. *New:* "“at most three” for V ≥ 7 is in `HoleNumbers.lean`, the sharper form in `Bounds.lean`." In section 8, B185: "rebuilt the first set of files" becomes "rebuilt the files for Theorem 1". In Addendum 55, section 10: "first set of files" is `Bounds.lean`, `RowT.lean`, `RowO.lean`, `Corollaries.lean`, `BestSums.lean`, `ClosedSurface2.lean`, `SmallShapes.lean`; "second set" is `RowFc.lean`. Name them.
(c) Theorem 1 is marked ONE READER, but the table in section 8 lists two who derived it again (B184 and S8). Make them agree.

**11. Words used as marks are not explained.** LEAN, ONE READER, TWO READERS, EXACT stand in all four texts without a definition. Add once in each: "Marks: LEAN = proved in Lean 4; ONE READER, TWO READERS = the proof was derived again by so many sessions of Claude that did not write it; EXACT = tested or computed by a program with whole numbers or fractions."

**12. PROOF-51.4.md: two sources a stranger cannot find.** Rules (i) to (iii) are taken from a page that is not public, with the numbers 4.8, 36 and 6144·2^L. Addendum 51, section 6, step 1 proves the same rules with other numbers: its Lemma 3 gives 4.8 for (i), 40 for (ii) and L(L+1)(L+2)(L+3)(L+4)/3 for (iii), which is below 6144·2^L for every L ≥ 2. With 40 for 36 only the small summand 221 changes, beside 7·A1 = 1.2·10^10, so the result 1.4·10^-14 stays. Add to the note at the top: "Rules (i) to (iii) of section 2 are proved in Addendum 51, section 6, step 1; the price formula there gives 40 in place of 36 in rule (ii), which does not change the constant 1.4*10^-14. B214 and B216 to B218 are names of readers too; R52 is the bound 12d <= 2V^2 - 7V (Addendum 50). Times and names of windows are notes of the working session."

**13. Comments in the Lean files point to places that do not exist here.** `RowFc.lean`: "(R6) and (R46) of the addendum" (Addendum 55 has no such rows). `Bounds.lean`: "the text PROOF-final.md". `BestSums.lean`: "section 5 of the text", "section 4". `SmallShapes.lean`: "7.3 of the text". `ClosedSurface.lean`: "section 7.1 of the text", "identity of 7.1". `SixFan.lean`, `RowFc.lean`: "Lemma 8 of the text". `Winding.lean`, `RowO.lean`: "Lemma 4 of the text" (now Lemma 1.7). `Corollaries.lean`: "Corollaries 2 and 3 of the text" (now 1.2 and 1.10). Either correct them, or add to LEAN-README.md: "In the comments, 'the text', 'the page' and 'the plan' mean earlier working texts with other numbers; the bounds (1) to (9) and (12) have the numbers of Addendum 55." LEAN-README.md also says that declarations none of the theorems needs were taken out; a few are still there (separate list). *New:* "most declarations that none of the theorems above needs were taken out".

**14. Addendum 55, "What is not claimed".** *Old:* "That "convexity enters only with 9 or more corners" is not claimed; an earlier note said so, and it is wrong." If that note is public, link it. If not, delete the sentence.

Two sentences of the front page and of the status lines become true only when this report is worked in: "last by B562; their repairs are worked in", and "after that a fresh session read all changed text once more".

Points on numbering, file names, and phrases such as "it keeps ..." are in the separate list, not here.

## What I derived again

- **Addendum 50, all of section 2**: the counts (2), (3); the border and inner triangles; Lemmas 1 to 4; (4), (5); Theorem 1; the sharper form 2V² − 7V − M. V = 5 by hand.
- **Addendum 51, section 12.1**: each removal changes the degree by at most the number of hole tetrahedra; that number is m_v − 3 + i_v ≤ V − 4 + i_v; an extra edge was a missing pair and stays joined, so all i_v add up to at most M; M ≤ tV; the final estimate; the limit t < 1.55·10⁻⁵·V; V − t ≥ 7 is what Theorem 51.1 needs; the case of many missing pairs. The numbers ε/840 for both certificates.
- **Addendum 52**: the stripe rule in Lemmas 1 and 2, the right and top side in Lemma 3 (which cells exist, j′ = j + 2, i ≤ −3); that a free choice is seen in the edge B_jC_(k+1); that the corners and G do not depend on the choices; the counts and the constants 3/64 and 8·10⁻⁶; the whole proof of Theorem 3. No step uses anything that was taken out.
- **Addendum 55**: the changed places; section 6 completely (Theorem 6.1 with every sign and every three-term relation; Lemma 6.2, including that the corners 3 and 5 each give V − 6, which is never below 3 + min(...) for V ≥ 9, and that the formula is false for V = 8); Corollaries 1.10 and 2.2 from the bounds; that (ii) and (iii) of Theorem 5.2 give bound (2). No proof that is left uses a removed statement, and all numbers of sections, theorems and propositions point to the right place.

**Own programs** (folder `own/`, whole numbers and fractions only):
- `shapes.py`: 250 random shapes with 6 to 9 corners: counts of 50, section 2.1, I ≤ 4M and I ≤ 3M, Theorem 1 and the sharper form, and the change of the degree at each removed corner; for 173 of them with missing pairs also the chain of removals of 51, section 12.1. No failure. 120 edges of degree 5 in shapes with 8 to 10 corners and all edges present: the names of Theorem 6.1 always exist, the corners z always go to one of the pairs 12, 14, 24, and the level is 3 + min(...) in all 29 cases with V ≥ 9 (it is 2 in the 91 cases with V = 8).
- `spheres52.py`: the test named in finding 6.
- `more.py`: corners and tetrahedra of T in the table of Addendum 52 for m = 8, 10, 12, 16 (all as printed; 5 and 6 by `spheres52.py`), and Example 8.1 of Addendum 55 (E = 114, F = 98, degree 23, signs 90 and 8).

**Lean.** I read the definitions and statements in LeanShapes, StraightSph, `BelowSixth/Statement.lean`, `FinalB.lean`, `Priced/Statement.lean`, `FinalP.lean`, `Priced2/FinalQ.lean` and compared them with the four texts and the README. All names given there exist in the files given. Constants agree (1/6 − 22/10¹⁵, 1/6 − 4/10¹², e/840 with e = 32347/2500000 and 523987/20000000). No `sorry`, `native_decide` or `axiom` occurs in any file. **I did not run Lean.**

**Lists.** The names of readers in the four texts and in REVIEWS-README.md agree, with and without a report.

## What I only read

Addendum 51, sections 3 to 7 (unchanged apart from three phrases); Addendum 52, Lemmas 4, 5, 6 and the proof of Theorem 2 (followed, not computed again); Addendum 55, sections 1 to 5 and 7 to 9 (followed; the long finite parts not repeated); the list of patterns in PROOF-51.4.md. References to papers were not looked up. Not among my files, so not checked: the programs and data named under "Files", the checksums, the readers' reports, and the rest of the front page.
