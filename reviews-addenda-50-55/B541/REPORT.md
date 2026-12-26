# B541: cold reading of draft (b), Addendum 51 (2026-12-25, 23:10 to 23:21 PT)
**Verdict: READY AFTER REPAIRS.** No wrong theorem and no wrong constant found. All the passages that nobody had read are CORRECT. One sentence of section 6 (finding 1) states the finite check more widely than the count before it allows and than the programs did it. The other repairs are small. (The draft still waits for P1000 and for its own "to be added" list.)

## Findings
**1 (serious for the text, harmless for the result). Section 6, Step 3: which 4-sets T are used.** "Named corners" include g. So the old text also asks the rules for T that contain g, but Step 2 counted only T made of ends and ring corners. Also g itself must not lie on the side in question. The programs of B203 and B434 do it the narrow way (seen in second.py, `facts` and `rules`, and in sat.py, `s.star`), so the 54 results stand.
- Old: `and rules (i) to (iv) for every 4-set T of named corners that contains p or q and for each side of it on which no further corner can lie.`
- New: `and rules (i) to (iv) for every 4-set T that consists of ends and ring corners and contains p or q (never g), and for each side of it on which neither g nor any other corner outside the star can lie.`

**2. Section 6, Step 2, the choice of g is only asserted.** The count is short (B214 has it); I derived it again.
- Old: `So for all but o(V²) of these edges there is a corner g, not on the ring, such that (i) to (iv) hold for all these T.`
- New: `So (i) to (iii) hold for all these T, up to O(ηV²) of these edges. For (iv) add up over all corners g: the pairs (f, g) for which (iv) fails for some such T number O(ηV³). An edge f for which every g outside its star fails uses up at least V − 14 such pairs, so there are only O(ηV²) such edges. So for all but o(V²) of these edges there is a corner g, outside the star of f, such that (i) to (iv) hold for all these T.`

**3. Section 6, Step 4: "have no corner g" has no meaning for degree above 12.**
- Old: `that are spoiled or have no corner g, at most 36r + o(V²)`
- New: `that are spoiled, or have degree at most 12 and no corner g as in Step 2, at most 36r + o(V²)`

**4. Section 4.4, proof of Proposition 8: excluded labels are not mentioned when a negative ring side is written as an inner side.** (P881 has the missing sentence.)
- Old: `ring sides are only lost.`
- New: `ring sides are only lost. The exclusion of a label uses only its signs, and the signs are the true ones before and after this change, so no excluded label with damage below 3 appears either.`

**5. Section 4.4, (P-price): F0 is split over two places.** Only 3 of its 6 units surely lie on O. This is enough, since ρ ≤ 3.
- Old: `By Lemma 7 all of them lie on O.`
- New: `By Lemma 7 the charges of F1, F2 and F3 lie on O, and of the 6 units of an F0 fact at least 3 do; as ρ ≤ 3, this is enough.`

**6. Section 8, the Lean hypotheses can be filled in** (read in Priced/Statement.lean and in the reports B360, B364; it closes point 3.1 of NOTES.md).
- Old: `the image vectors independent as far as they are used`
- New: `the four image vectors of every surface tetrahedron independent, and the counting direction in no hyperplane spanned by three of them`

**7. Section 13, Lean row, says more than the reports.** B363 read the statement while (P-price) and (H) were still assumptions, and did not compare the 149 patterns. B364 compared patterns and weights, and ran the second kernel check on six files only ("I did not replay all files"). P852 may report a full replay; I could not open it.
- Old: `| Lean statement of 51.1(a) | B363, B364 | statement, hypotheses, all 149 patterns and all weights compared with the text; second kernel run passed |`
- New: `| Lean statement of 51.1(a) | B363 (at a stage where (P-price) and (H) were still assumptions), B364 (final state) | statement and hypotheses compared with the text; by B364 also all 149 patterns and all weights; second kernel check of six files by B364 |`
- If P852 reports a complete replay, add it with its source.

**8. Section 11, literature: out of date against lit/LIT.md** (a short search was made on 12-25; Google Scholar and X are missing among the places not searched).
- Old: `Searched on 2026-12-24: alphaXiv, SciSpace, OpenAlex (in part), the web and Crossref. **MathSciNet and zbMATH were not searched**, and arXiv was not searched directly. For Theorem 51.1 with its price formula, and for Theorem 51.3, no separate literature search has been made for this statement.`
- New: `Searched on 2026-12-24: alphaXiv, SciSpace, OpenAlex (in part), the web and Crossref; on 2026-12-25 again, shortly: the web, alphaXiv and Consensus for bounds on the degree, the web and OpenAlex for edges in exactly three tetrahedra. Hits were read by title. **MathSciNet, zbMATH, Google Scholar and X were not searched**, and arXiv was not searched directly. For the price formula (Lemma 3) and for Theorem 51.3 no literature search has been made.`

**9. Plain-language summary, item 2, can be exact:** V(V − 3)/4 is less than half of V(V − 1)/2.
- Old: `At most half of all edges, up to a term of order V, lie in exactly three tetrahedra`
- New: `Fewer than half of all edges lie in exactly three tetrahedra (for V ≥ 7)`

**10. For the author, no text to change.** (a) Section 10: Grünbaum and Shemer are still from memory; look them up or remove the sentence before posting. (b) A Lean window for the second certificate exists on the PC (`rounds\lean-P882-window-2026-12-25`, sources only, 22:56 PT), so "started and not finished" is right as of now.

## Derived again, line by line
- **Lemma 3 with both quoted identities (nobody had read it):** Steps 1 to 4, the table def = z/2 + (3/4)s − 3t, the values of A₁ on a simplex, 1/2 + 2A₁ − σ/2, the start 2 + [even], the probability π(L), and the final sum. CORRECT.
- **Lemma 4 (i) to (v), also (iii) and (iv) (nobody had read them):** CORRECT.
- Lemmas 1, 2, 5, 6, 7; what a hole pair shows in its stars; the six clean budgets; the split 175 = 151 − 4be + 24 + 4be; Proposition 8; k = 4.
- **Budgets with j ≥ 1 only (repair of B403):** right. j = 0 cannot occur, because N_v is a tree with V − 4 ≥ 3 tetrahedra. With my own enumeration over all sign and inner choices the least slacks for j = 1 to 4 are ≥ 0 in both certificates (8·10⁻⁷ and 9·10⁻⁷, at j = 3). For j = 0 the second certificate fails by 7.04 (a = 4, λ_v negative), as the text says. Lean's `Budget.om` also asks j ≥ 1.
- **Rule R2:** Lemmas 9 to 16, the case w = z by Lemma 10 (nobody had read it; CORRECT), all 14 hand cases with Steps 1 to 6, R1, and Theorem 51.2.
- **Section 6:** the bounds for rules (i) to (iv) (nobody had read them): q ≤ 4.8ηV², D ≤ 4ηV², at most about 2^(L+5)·4ηV² exceptions, CORRECT. The number 14, the ψ sum, 4r = N₁ + 2N₀ + 2m₀, **the count 36r** (nobody had read it: 6m₀ + 9(N₀ + N₁) ≤ 9(N₁ + 2N₀ + 2m₀), CORRECT), the end of the proof with 1/3600 and 1/600, degree 4 by hand.
- Section 7: the six relations follow from the counts, and F is a combination of them (the constant and all coefficients cancel).

## Tested by program (files here)
- `t.py`, exact: 83 random shapes with all edges present, 7 to 10 corners, 1,803 stars, no failure. The batch with 11 corners was cut off by my time limit before it gave a result; it does not count. Tested: the border of W is exactly the union of the two fans, no common inner side, k − 4 gluings, ac and bd in different fans, D the same for two directions, D as half the number of wrong tetrahedra, 2D(K) − 2D(K − v) = 1 + even, at most one x in Lemma 5.
- `bud.py`: the budgets above. `ten.py`: an exact example of my own with 10 corners, 5 missing pairs and 20 edges of degree 3, so the remark in 5.2 is right.
- The draft's four programs run and give the printed numbers (91; 2,981,160 and 0; 54 words; 230 cases without failure).
- The data files are byte for byte F1 and F2 of the PC archives. Counts 149 = 130 + 8 + 11 and 114 = 104 + 6 + 4, with 5 to 9 ring corners, are right.

## Compared with the sources
P881, P882, P692 (Theorems C, D), P695, P702, P707 (statement, relations, constants), P903 (3F), B189-B190, B191, and the reports B360, B363, B364, B402, B403, B434, B437. Hypotheses, constants and ranges of V agree. Nothing is stronger than its page. The tags agree with P1020 and with the reports. Wording: Claude and "no human has checked" are said, no result is called "new", "first" or "novel".

## Only read, or not reached
- Not run again: (P-price) by a solver, (H) by a dynamic program, the 54 sign problems, any Lean file.
- Not opened: P845 and P852 (project only). P704 only by a text search. P696 not read; section 5.3 was derived from the draft alone and compared with B191.
- Not judged: how Lean proves Lemma 5; the 134 patterns of 51.4.
