# S8: independent cold review of S1/PROOF.md (2026-12-24)
Reader: Claude (helper S8). No human has read any of this. My own additions are UNREVIEWED.

## 1. Verdict per statement
| part of S1/PROOF.md | verdict |
|---|---|
| Theorem 1, all six lines (V >= 7) | **CORRECT**, derived again; (2) and (5) follow from the others |
| general position, reflection for d < 0 | CORRECT (K, M, E3, E4, Odd, d do not change; p, q may change, but the theorem has neither) |
| 2.1, 2.2, (a), (b) | CORRECT; one sentence was missing: both ends of a new edge at v are neighbours of v |
| 2.3 (c), also with new edges, hole not connected or no ball | CORRECT: only counts of the 2-sphere links of u in K and in Q are used |
| 2.4 I <= 3M | CORRECT; V >= 7 is needed for the fifth other corner (at V = 6, M = 1: I = 4) |
| orientation convention, (d) | CORRECT; formula now written out: sign det(C_v, C_x) |
| Lemma 1 | CORRECT, also for empty J (no end points) and half-lines |
| Lemma 2, Lemma 3 | CORRECT for every sign of d |
| Lemma 4 | CORRECT, also p_e = 0 (uses k >= 3) and k = 3 |
| small table and (g) to (k), weight in (T) | CORRECT, all z and s by hand and by program |
| (S), (T), (Z), (O), (Fa), (Fb) | CORRECT; the case n_0 = 1 in (T) is right (then i_v = 0, m_v = 4, l_v = 4) |
| section 5, all coefficients | CORRECT (exact fractions, w/lp.py) |
| table of section 6 | all entries are valid upper bounds; **one was not the best**: E4 >= eps V^2, any M: 19 eps/432, not 5 eps/144. All others equal the exact optimum |
| corollary near 1/6 | CORRECT; E4 <= (144/5) delta V^2 improves to (432/19) delta V^2 |
| remark for q = 0 | CORRECT; holds for all closed oriented 3-manifolds |

Severest finding: no error, wording gaps only (list at the end of PROOF-final.md).

## 2. Own exact tests (w/chk.cpp, w/gen.py; not S1's code)
| shapes | maps checked | failures |
|---|---|---|
| all 431 with 10 corners, all edges | 134,234 | 0 |
| all 13,935 with 11 corners, all edges | 532,946 | 0 |
| 375 random, 7 to 14 corners, 367 with missing edges (up to 36) | 54,172 | 0 |
| 320 stacked, 7 to 14 corners (all have corners with 4 neighbours; M up to 45) | 56,776 | 0 |
| cyclic, 7 to 21 corners, with the maps of degree 3 to 45 | 654 | 0 |
| 10 record shapes: V = 12 (d = 11), 14 (16, twice), 15 (21), 16 (23), 18 (28), 20 (36, twice), 21 (36), 24 (55) | 364 | 0 |
| together 15,086 shapes | 779,146 | 0 of 1.74 billion single comparisons |

Tested one by one: 2.1, all sentences of 2.2, (a), (b), (c), 2.4 for each missing edge, orientation, border sign = s_t, (d), Lemmas 2 to 4 with two general u and their opposites, (e), (f), the table, (g) to (l), every partial sum, the claim in (T), (S) and (T) at each corner, six inequalities, all bounds, the map and its mirror image each time. Climbing on each of the six inequalities, on d and on d with q.
Smallest slacks: 24d in (S) 23, 24d in (Fa) and (Fb) 12, 8d in (T), (Z), (O) 4; claim Z_v 0; I = 3M occurs; bounds (1) 13, (2: E3) 46, (3) 46, (4) 30, (5) 121, (6) 138, (7) 56, (8) 362, (9) 335 (numbers as in PROOF-final).
Control: one wrong orientation sign gives thousands of failures at once.
Two stored record maps were not general (V = 16 and V = 20); moved a little, same degree (this is the reduction of section 1 in practice).
Climbing on the lists reached only d = 6 (10 corners) and 7 (11 corners), so the lists test the bookkeeping, not how close the bounds are.

## 3. Better combinations (task 3)
- **Statement with proof (PROOF-final, section 5):** for given V, M, E3, E4, Odd the largest d allowed by the six inequalities with 0 <= I <= 3M, q >= 0 is exactly the smallest of six linear forms: (S), (S)+5(T), (S)+5(Z), (S)+(O), 7(S)+5(Fa), 3(S)+5(Fb). So no better sum of these rows exists. This is the cleaned Theorem 1.
- Bounds without M follow: 56|d| <= 9V^2-33V+2E3, 416|d| <= 63V^2-249V+19 Odd, **432|d| <= 72V^2-252V-19 E4 (new)**.
- **(O) needs no hole and no convexity:** 8d <= V^2-5V-2M+Odd+5q for every closed oriented triangulated 3-manifold (full proof in PROOF-final 7.1; tested also on 7 stored spheres from the repository, 6 of them no polytopes, no failure).
- V = 5 and 6 also hold (7.3).
- S1's FLOAT evidence that counting at one corner at a time gives nothing more was read, not repeated.

## 4. Literature
Read in the parts used: Bihan 2610.29808 (Theorem A, Lemma 3.1, Theorem C: say what is claimed; condition (H), true when all maximal minors are nonzero); Bihan 2611.34336 (Theorem 2: |deg| less than half the largest number of facets; for n, k >= 3 the maximum is stated as not known); Novik and Zheng 2505.20699 (Lemma 4.1: case d = 4 credited to Perles, unpublished, even d to Bagchi and Datta; Remark 4.5: one missing edge, links at its ends); Bagchi and Datta 1207.5098 = Mathematika 59 (2013) 493-496 (credits Perles through Altshuler and Steinberg, Theorem 1). Existence checked by DOI only: Altshuler and Steinberg 1973, Lee 1991, Firsching 2017.
Nearest work: degrees of simplicial maps to the boundary of a simplex (Apolonskaya and Musin 2511.10870; Ryabichev 2512.01137; Basak, Gupta, Trivedi 2409.00907; Q. Wang, Zenodo 22249507): smallest numbers of corners or facets for given degree, no bound with edge degrees seen. The only other paper that OpenAlex lists as citing 2610.29808 is Wang and Wang 2612.11382 (number of positive roots, not degree).
**No bound in terms of edge degrees and no constant 1/6 for all shapes found.** The project's own public repository already has 1/6 for cyclic shapes only (27th addendum) and 3/16 for all shapes. Searched: alphaXiv, OpenAlex (its daily allowance ran out during the last query, on edges of degree 3), web. Not searched: MathSciNet, zbMATH. "Not found" proves nothing.

## 5. Not checked
- The 600-cell test and the linear program of S1 were not repeated. Lean: nothing done; that Lean covers 12|d| <= 2V^2-7V is taken from page P687.
- d = (V-1)(V-3)/8 with q = 0 for cyclic shapes: recomputed for odd V = 7 to 21, for general V taken from the note n4-bounds.
- My additions (bound (9), "best sums", 7.1, 7.3) have had no second reader.

## 6. Wording that is safe tonight
"Theorem 1 with proof, found and checked by AI: two separate AI readings and two separate exact test programs; not yet read by a human; only the weaker bound 12|d| <= 2V^2 - 7V is machine-checked." Write "we found no earlier bound", not "new" or "first".

## 7. Files
/home/claude/new-ways/second/S8: PROOF-final.md (text; delete its last section "Changes" before publishing), REPORT.md, NOTES.md, w/ (programs, shape files, t_*.txt results), lit/.
