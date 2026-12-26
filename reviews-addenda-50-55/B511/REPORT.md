**Theorem 1: CORRECT (hand proof re-done, no gap). Finished. B511, 12-26, 00:12 PT.** One reader only; needs the second. (2C) is not touched: the uphill direction is a real assumption.

| Item | Verdict |
|---|---|
| Setting, S convex, D_ax concave | CORRECT (bounds can be weakened, repair 1) |
| Fact 0 | CORRECT, also a = a', mu = 0, b' changing |
| Fact 1, both halves; Fact 2 | CORRECT (general position, repair 2) |
| Lemmas 3, 4 of P984 in this setting | CORRECT, nothing else is used |
| Theorem 1 (sorted by b: C n^(7/4); sorted by a) | CORRECT |
| Theorem 2 | CORRECT |
| Theorem 3 and consequence | CORRECT AFTER REPAIR (one range condition, repair 3) |
| Corollary 4 | CORRECT, given Theorem J |
| Lemma V | CORRECT; its condition on b1 is needed |
| Lemma R | CORRECT; its condition on b1 is not used |
| Text after Lemma R ("exactly when the middle level...", "b1 rises or falls with the level") | GAP: "level" is not well defined (point 8). No theorem uses it |
| Smallest open case | CORRECT for "most members" |

## What I proved again
1. **Corner and signs.** Region R(v): the a-lines bound y1 from below, the b-lines bound y2 from below, product of slopes < 1, so there is exactly one corner y*, on some a' and some b' (both groups nonempty). (beta,1) = mu(1,a2') + nu(b1',1) with mu >= 0, nu > 0, so the minimum is attained at y* for every v. If mu = 0 it is attained along an edge that contains y*; harmless. S is the value of a linear program with right sides affine in v, so convex.
2. **Fact 0.** sigma, rho, theta, A, B, A', B' recomputed: all signs right. mu = (sigma - theta)A' gives sigma >= theta; if mu = 0 then sigma = theta and one bracket remains; if a = a' both brackets are equal. The pair (a',b') may change along the line: D_ax is continuous, piecewise affine, and every piece increases. Both brackets are triples covered by (DIR).
3. **Fact 1.** From y* along a in direction (a2,-1): x changes by c1 a2 - c2 < 0, beta y1 + y2 by beta a2 - 1 < 0. From y* along x in direction (-c2,c1): a changes by a2 c1 - c2 < 0, beta y1 + y2 by c1 - beta c2 > 0. Both halves right.
4. **Fact 2.** s_ax and s_a'x' are affine for ANY two pairs, because beta is the same number for all. This is where four different vectors become allowed. On that common line D_ax is concave, so it has at most two zeros there.
5. **Lemmas 3, 4.** Lemma 3 uses only: B_ax are graphs; Fact 1; all a_i different, all x_i different. The common b is used only for that difference, hence Theorem 2. Recounted: low case u(u - 1/8) >= 5/72 > 1/15. Lemma 4 adds only "two curves cross at most twice, so in at most 2 pieces". Convex cells of g and straight walls are NOT used (P984 needs them only in its reduction (a), (b)).
6. **Theorems 2, 3, Corollary 4.** König: matching >= M_k/(tau n). Hölder gives K^(3/4) n and K^(2/3) n. A vector has at most n members, so it is thick in at most 1/tau pieces. Corollary: after y2' = b1 y1 + y2, a becomes (1, a2/(1 - a2 b1)), the hub (c1 - b1 c2, c2), and t - a2 stays > 0; forms change by positive factors only. Same for a2 by exchange.
7. **Lemma V.** Left of y* the vector M stays active because it has the largest b1 of the small system; L_aMy(u) >= F_y(u), since hub y is a positive combination of a and M. **Lemma R:** F_x is concave because x takes its minimum over R(v) at y*. The line b1(z1) <= b1(M) is never used.
8. **"Level" has no fixed meaning when b1 varies.** Replace y1 by y1 - lambda·(height along e), adjusting p, q, w. Members, all L_abx and (DIR) stay the same, but e.grad q_b changes by lambda·b1(b). For lambda large of either sign the order by e.grad q becomes the order by b1, or its reverse. So every family with different b1 can be written with "b1 rising with the level" and also with "b1 falling". For equal b1 (P984) the order is fixed. Also, Lemma V asks only b1(upper) <= b1(M), nothing of u; so the conditions are sufficient, "exactly" is not shown. With <=, four levels are possible if the two middle b1 are equal.

## Repairs (all small)
1. The condition eps < min(c1/c2, c2/c1) forces near-bounded ratios. The proof needs only the sheet's condition: |a2| < c2/c1 and |b1| < c1/c2 for all pairs. Then |a2 b1| < 1, |a2 beta| < 1 and c1 - beta c2 > 0 follow. No fixed margin is needed, so the ratios are really free.
2. Say: a, b, x are perturbed so that no two s_ax agree identically and no two s_ax and a piece of S agree along a segment; one point per member, off all curves but its own; two charts cost a factor 2.
3. Theorem 3, consequence: the term C K tau n needs K <= n^4 (up to a constant); harmless. "At every cut" can be "at this cut".
4. Rename the last heading: "first false line" is right only for a chosen order. FLOAT examples of its failure are below.
5. "x is thick everywhere": true for most members (at most 2n - 1 + K pairs (arc, piece)), not all.

## Tests
- **T6:** first false line = the definition of member, hence Fact 1's "x(y*) >= 0 for every x"; there is no fifth coordinate, so no p, q, w, R(v), S(v). EXACT, m = 3: for 5 of the 6 triangles the function that is 0 on the triangle has both signs on the other vectors.
- **T7:** (DIR) holds with e = (0,0,-1) (value 2), Facts 0 and 1 hold, all n^2 triples are members (EXACT, n = 6: 36 of 36), and each b has one strip. First false line = Fact 2: "s_ax = s_a'x' is a line" is a plane there, and the curves meet along curves, so "at most 2 pieces" fails.
- **T8:** n^(7/4) leaves room for n^(3/2); arcs are never counted.

## Computed (t.py, t2.py, t3.py; a2, b1, c2/c1 all free, up to 95% of the allowed slopes)
- EXACT (fractions): identity of Fact 0 with signs, unique corner, minimum at y*, Fact 1 signs: 54,143 cases (8,094 with mu = 0; 12,011 with a = a'), no failure.
- FLOAT: 58 systems, n = 3 to 7, (DIR) nearly tight, 301 heights: Fact 1 never violated; 23,268 pairs of curves cross at most twice (5,046 exactly twice).
- FLOAT, Lemma V: 26,192 cases, 0 failures; without its b1 condition 5,160 failures in 30,500 cases. Lemma R: 242 cases, 0 failures (thin test).
- FLOAT, old case I (a) (order by e.grad q, both end vectors active before and after): equal b1: 0 failures in 424 systems. b1 free: 3 in 1,133. b1 rising: 2 in 1,154. b1 falling: 0 in 1,021. In the four failures I looked at (of five), the vector in the middle had the larger b1 and a short stretch (2 to 7 grid steps of 160). Not checked exactly.

**Not done:** Theorem J itself (quoted); no exact version of the case I (a) failures; no search for large families.
Files: /home/claude/blitzT/r3/B511/{REPORT.md,t.py,t2.py,t3.py,o1,o2,o3}.
