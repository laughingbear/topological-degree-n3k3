# B520: report on P833 (model problem M3, whole chain), finished 07:04 UTC
**I could not break it. The chain is CORRECT given P926, after four wording repairs. No result changes. Each quoted theorem is published in a form that is strong enough.**

## (a) Verdicts
| statement | verdict |
|---|---|
| Lemmas 1*, 2*, Lemma 3 under (DIR), Theorem 6, Lemma A, Corollary 8 | CORRECT |
| Corollary 7 | CORRECT AFTER REPAIR 1 |
| Theorem 9 (all three cases) | CORRECT |
| Theorem 10 (1)-(5) | CORRECT |
| Theorem 10 (6) | CORRECT AFTER REPAIR 2 |
| Corollary 11, passage from R^5 | CORRECT AFTER REPAIR 3 |
| R1 to R4 | CORRECT (R4: add a source, repair 4) |
| Section 2(b) | CORRECT for N = 4, 6, 8, 12 |
| Section 2(a), section 6 (T6), section 7 | NOT CHECKED (outside the chain) |

**Risky points**
- *Theorem 9.* a_p - s < th <= a_p, since fewer than k elements of the block lie below p. In a box every b lies above every d - th and every a >= th, so a+b-d > 0 strictly: (DIR) holds. The two pieces are 1 to 8 apart. Cost per block and class: Cn + CnK^(1/2). Right for unequal sizes.
- *Theorem 10 (2).* Losses 30 x 3z = 0.45 c1, so c2 = c1/3 holds.
- *R4.* With b = |B|/n <= 1: E|U|^2 >= c^2n^2/(4b^2) and (c^2/8d)E#bad <= c^2n^2/(8b). Then #bad <= (c/32)|U|^2, |A1| >= |U|/2, at least (c^2/24)n^2 edges A1-B1, at least (c^5/12288)n^2 paths. No constant depends on n.
- *D.* The slice fixes all coordinates but the longest, for a and b separately, so D = 1 is no special case. The longest side is >= (cn/6)^(1/D). The hub depends on i+j, as stated.
- *P926.* 4M-1 rays, M^2 members and names match. The projected vectors add up to 0: they surround the origin and are not points of 3-space. P926 allows rays, and its rules use no half-space.

## (b) Repairs
1. Old: "**Corollary 7. M3 with (DIR): at most 4|X| + 39 (|P||Q||X|)^(1/2) members.**"
 New: "**Corollary 7. M3 with (DIR), in one chart (z_3 = 1 or -1): at most 4|X| + 39 (|P||Q||X|)^(1/2) members; for M3 itself at most twice this.**" (Theorem 9 and Corollary 8 absorb the 2.)
2. Old: "Freiman, Ruzsa: A1 and a translate of B1 lie in one 2-proper progression of bounded dimension and size <= C n, so (keeping sums) in a box of Z^D, D bounded, volume <= Cn."
 New: "Pluennecke, Freiman, Ruzsa: the union of A1 and B1 lies in one progression of bounded dimension D and volume <= C n. Choose for each element one point of the box in Z^D that gives it (the progression need not be proper)."
3. Old: "Different vectors give different rays."
 New: "Different vectors v, w give different rays. In a common member: by independence. Otherwise let v' = lambda w', lambda > 0; a member through v gives h(v) < lambda h(w), a member through w gives h(v) > lambda h(w), a contradiction."
4. Old: "the usual statement leaves this out; proof by B357"
 New: "the usual statement leaves this out; published as Theorem 3.1 of Fox and Sudakov, arXiv 0706.1920; own proof by B357"

## Quoted theorems (read through machine summaries, not by eye)
| theorem | source | used exactly? |
|---|---|---|
| Balog-Szemeredi-Gowers | [MIT 18.217 notes](https://ocw.mit.edu/courses/18-217-graph-theory-and-additive-combinatorics-fall-2019/c145c88ab6b56bf04e52b1bc51a2d592_MIT18_217F19_ch7.pdf), Thm 7.89: different sets, sizes <= n, restricted sums | yes, but it gives no density on A1 x B1 |
| that density | [Fox-Sudakov](https://arxiv.org/pdf/0706.1920), Thm 3.1: n >= 2^18 k^5 vertices, >= n^2/k edges; then >= n^2/(64k^2) edges inside and >= n^2/(2^24 k^7) paths of length 3 per pair | yes, what (6) needs |
| Pluennecke | MIT notes, Thm 7.24 | yes |
| Freiman in Z | MIT notes, Thm 7.11: not said to be proper; proper by 7.13, t-proper by [Tao-Vu](https://arxiv.org/pdf/math/0701005), Thm 1.9 | yes |
| Furstenberg-Katznelson, finite form | [arXiv 1307.4679](https://ar5iv.arxiv.org/html/1307.4679), Thm 2: t a positive integer | yes; 1978 paper not read |
| Davenport-Schinzel | [Klazar's survey](https://kam.mff.cuni.cz/~klazar/DSsurv1.pdf): 2n-1 | yes |

## (c) Extent
DERIVED AGAIN: every statement marked CORRECT in (a), except 2(b), which was only computed. ONLY READ: P926 sections 1-5 (hypotheses), P922 section 1, P829 (Lemma S), P825 3.4, P833 sections 4-5. NOT REACHED: 2(a), sections 6-7, R14 in the ledger, novelty of Theorems 6 and 9.

## (d) Tests (own programs, all exact)
| test | cases | failures | control |
|---|---|---|---|
| Lemma 1* | 2,359 points in 14,154 configurations | 0 | points west: 1,287 of 1,287 fail |
| arcs <= 2X-1; runs | 14,154 | 0 (bound reached 690 times); most runs 4 | none |
| curve program against brute force | 27,550 heights | 0 | none |
| Theorem 9, block step | 304,758 triples | 0 | wrong th: 3,288 of 277,295 fail |
| transfer (*) and s <= 2R | 109,320 | 0 | k = 3T: 44,742 of 50,931 fail |
| R4, seven inequalities | 4,214 graphs | 0 | none; WEAK: no bad pair ever occurred |
| Corollary 11, steps 1-3, complete grids | 767 (2x2), 850 (3x3) | 0 | wrong u: all fail |
| 2(b) | N = 4, 6, 8, 12 | 0 | none |
| cell values, step (5) | 10^6 | 42 values, -1 to 40 | none |

By hand only: Theorem 10 (6), the counts in (2) and (4), and the final bounds of Theorems 6 and 9.

## (e) Sentences that claim too much
- Corollary 7 for M3 itself (factor 2).
- The header's list of published theorems omits Pluennecke, Davenport-Schinzel, and Hales-Jewett (inside P926).
- Step (6) still says "a translate of B1", which R4 overrules.

Files: /home/claude/bigreview/B520 (REPORT.md, NOTES.md, programs geo, val, t9, tr, r4, c11, b).
