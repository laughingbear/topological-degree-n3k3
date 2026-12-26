# REPORT B343 (cold reader), 2026-12-25
**Not available to me:** there was no Projects tool and no local copy, so I read neither P672, P682b, P683, P677, P652 nor the ledger. For definitions I also read the attached blitz brief and COMMON.md. No author program was opened; from h4-work I used the data files and the printed outputs. My programs are in `B343/my/`.

| text | statement | verdict |
|---|---|---|
| P821 | Theorem 1 | **CORRECT AFTER REPAIR as logic, conditional** on three facts about definitions I could not read (below) |
| P821 | section 2: (CR) gives (NB); (CR-set) equals (NB) | **CORRECT** |
| h1 | Lemma 0, Remark 0' | **CORRECT** (one garbled line) |
| h1 | Lemma 1 | **WRONG as written; CORRECT AFTER REPAIR** (add "at most one common corner") |
| h1 | Lemma 3 | **CORRECT** |
| h1 | Corollary after Lemma 3 | **CORRECT AFTER REPAIR** (same added condition) |
| h2 | Lemma 1; Theorem 2 (a)(b)(c) | **CORRECT** |
| h2 | Theorem 3 (a)(b) | **CORRECT** (state r >= 7) |
| h2 | Corollary 4 | **CORRECT**, conditional on e_3 <= 1/2 (cited nowhere; fallback below); its title claims too much |
| h2 | Lemma 5 | **CORRECT** |
| h4 | Lemma 2 | **CORRECT** (uses the classical list of 3 types) |
| h4 | Prop. 3 (i), (i') | **CORRECT**, V = 15, 21, 25, 31, 41 all recomputed exactly |
| h4 | Prop. 3 (ii) | **CORRECT**, now EXACT |
| h4 | Prop. 3 (iii) | V = 19: **CORRECT**, now EXACT. V = 15: "2.07" is **only an effect of the small catalogue; the true least value is 0** |
| h5 | Theorem 1, Lemma 2a, Theorem 2, Corollary 3 | **CORRECT** (scope remark below) |

## P821
Forward derived again: d n^2 + K((d/K) n^2 + C n), with K, C1, c0 chosen before C. Fine for every d, so F_eps(n) = o(n^2).
Back: (S2) with C = n0 is right (a family has < n^2 <= n0 n members). (S1) for n < n0 is right **if** (1) a window that meets no wall satisfies (H) with rho <= C1 n and c0 = 1; (2) no member lies on a wall; (3) R1 and R3 say what the text says.
*Repair:* "at most n vectors" allows a configuration with far fewer than n0 vectors when n >= n0. Define n0 through the largest family over ALL configurations with at most n vectors; this is still o(n^2).
The way back uses only that (2C) makes everything small. So the theorem is a split of the goal, not progress; the page says so itself.
(CR-set): S must be non-empty; repeat until fewer than V0(d) corners are left: beta <= d V^2 + constant. Way back with S = all but 7: beta <= d V^2/2 for V large, and (V/2)/(V-7) <= 1 for V >= 14. Right.

## h1
**Lemma 1, counterexample to the text.** "Cross" is defined as "meet in more than a common corner". Two triangles with a common EDGE then cross, but the two faces 012, 013 of one tetrahedron have common heights (all h = 0). My test: 976 random pairs with a common edge, all have common heights. *Repair:* in the definition of "cross" add "t and t' have at most one common corner" (true in every edge-disjoint family). The proof then holds: (a) fails only when w is itself a common corner. Cases (a), (b), (c) derived again; touching positions are excluded because no 4 points lie on a plane.
Test of Lemmas 1 and 3: exact crossing test against a (float) linear program, 2012 pairs with 0 or 1 common corner: 437 crossing, none has heights; 1575 not crossing, all have heights.
Lemma 0: the words "multiply by l(x_p) - l(x_q)" should read "multiply by l(x_p)(-l(x_q))/(l(x_p) - l(x_q)) > 0". The case with all points on one side needs s large with the right sign.

## h2
All steps derived again. EXACT check with fractions over ALL parts of two grown shapes (V = 10, 11): Lemma 1, Theorem 2(a), 2(b) for K = {3}, {4,5}, {4,6}, and the formula for G with a random phi: all equal. Stable edges of degree 3 do exist (30 of 1329 and 172 of 4449, counted over parts), so the remark on edge-by-edge weights holds; I did not check its counts 399, 1561, 17 (no data given).
Corollary 4: e_3 <= 1/2 is used without proof. It follows from R71 as quoted in h4 (m_2 <= E_3): 3E_3 = m_1 + 2m_2 <= T + E_3, T = V(V-3)/2. Without R71: corners of degree 3 in the link of a corner are pairwise not joined and lie in different triangles, so E_3 <= V(V-3)/3 and e_3 < 2/3; then 3/2 becomes 5/3, and 3/4 becomes 5/6. Nothing else changes. Also take r >= max(s0, 7).
**Title:** the conclusion is about degree 4 OR 5, which is not (D4). For (D4) itself use K = {3} alone: if out_3 + 4E_4 >= eps s^2 for all large s, then sum 4e_4/(s-2) >= eps ln(V/r) - 1/4 (with e_3 <= 1/2).
Lemma 5: |D_x| = (2V-6) - (V-2) = V-4, and t_x(y) = k-2 because all edges are present; right. From memory, not looked up: edges in V-2 tetrahedra are Shemer's "universal edges" (1982), and I recall neighbourly shapes with 10 corners that have none; look there before calling the last question open. All parts I made have one, but my way of growing shapes favours that.

## h4
Lemma 2: 1399 exact random 8-corner shapes gave exactly the three rows A, B, C. That there are no others is the classical list (from memory: Grünbaum-Sreedharan 1967; the page names Altshuler-Steinberg, whose paper is on 9 corners). 10 - 3 alpha and 12 - 5 alpha are right.
Prop. 3(i): own coordinates (corners on a circle, very flat inward chains), own cyclic totals. EQUAL at V = 15, 21, 25, 31, 41. No three points on a line; hull sizes as listed, never 4; (V-1)/2 classes, one set each.
(i') Hull sums / C(V,7): V = 15: 1016/143, 971/143, 1016/143 (7.105, 6.790, 7.105); V = 21: 7.022, 6.957, 7.022; V = 25: 7.103, 6.793, 7.103. Never 7, 7, 7.
(ii), (iii) with my larger catalogue (131 types at V = 15, 316 at V = 19) and the page's six 9-corner rows: solutions with hull-4 weight exactly 0 at BOTH sizes, solved again in fractions, all weights positive. **So drop the "2.07 hint" at V = 15 and the word FLOAT.** The six 9-corner rows are far from complete: a short exact search gave 15 different rows (this only strengthens (iii)).
**Limit to state:** this excludes linear-combination proofs at V = 15 and 19 only. It does not exclude such a proof that works only for large V; the page's words "let alone E4 >= eps V^2" suggest more.

## h5
Theorem 1 (a)(b)(c) and Lemma 2a derived again by hand. Own program:
| k | rows | blocks | certificates |
|---|---|---|---|
| 6 | family | 826,830 | 0 |
| 6 | any, <= 3 zeros | 10,737,573 | 0 |
| 7 | family, 21 zeros (Fano) | 30 | 0 |
| 7 | any, 21 zeros | 22,481,940 | 0 |
| 6 | control, <= 4 zeros, >= 15 zeros | 47,595,644 | 307,988 |

This equals the page. I did not rerun its full k = 7 family list (46,104,744); Lemma 2a makes it unnecessary. Fano block: det^2 = 2^6 * 16, so |det| = 32; right.
**Scope:** the check uses only "at most 3 zeros per row", so Theorem 2 also covers edge and corner functionals mixed in. "Not covered (ii)" should name only FACET functionals; the control's certificates need rows with 4 zeros. Add to "not covered": information on signs of smaller minors (orientations). Corollary 3 excludes constant weights only, not "rank 5" as a tool.

## Restatement of something known in the ledger? (ledger not readable; judged only from what the texts cite)
- **P821:** by its own words a regrouping of R1, R3, R14, R33, R34 and P652 Prop. 4, no new content on the wall.
- **h1:** Lemmas 0 and 1 are the standard fact that lower faces project without crossing; Lemma 3 looks like a small new remark, and its use rests on L20.
- **h2:** Lemma 1 and Lemma 5 rest on P652 Prop. 1 and 2; the flow equations (Theorems 2, 3) are averaging identities that I cannot place in the ledger.
- **h4:** Lemma 2 is the classical 8-corner list, counted; Prop. 3 is a limit on methods, which I cannot place in the ledger.
- **h5:** a limit on methods, not cited as known by the text; I cannot tell whether ledger section 5 has it.

**Someone with the Projects tool must still check:** the three facts for P821 Theorem 1, R71 for e_3 <= 1/2, and these five sentences against the ledger.
