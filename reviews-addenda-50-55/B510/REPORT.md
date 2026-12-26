STATE: DONE, 23:53 PT. **Both proofs hold. B509: CORRECT (one word to add in a definition). B508 P2: CORRECT AFTER REPAIR (three small repairs). No gap, no counterexample.**
B510, cold reader. Every step proved again by hand; one exact test (`t.py`). Not (2C).

## Verdicts
| Statement | Verdict |
|---|---|
| B509 Lemma 1 (one member, one facet) | CORRECT AFTER REPAIR (A1, one word) |
| B509 shape of C, no second chart | CORRECT |
| B509 Lemmas 2 and 3 | CORRECT |
| B509 Theorem N2 (two straight groups: <= 2k+2m-4), covers tasks (1) and (2) | CORRECT |
| B509 Theorem N3 (three straight groups: <= k+l+m-3) | CORRECT |
| B509 Theorem NK (<= 2(K+K')n) | CORRECT |
| B509 case S1 (stretches, c*), example with order n changes | CORRECT (it is a reformulation, as the author says) |
| B509 negative-hub T6 and T7 examples | T7 CORRECT; T6 CORRECT given the sheet's description of P822 |
| B508 P1 (one K for all e), used by P2 | CORRECT AFTER REPAIR (B1), given P982 Theorem A |
| B508 P2 (ratio lemma) | CORRECT AFTER REPAIR (B2) |
| B508 P2 "Use": Claim F for all t_x > 0 | CORRECT AFTER REPAIR (B3), conditional on the results listed below |
| B508 P3 (signs, window) | CORRECT; STEP.md line (4) as written is WRONG (k = 0, j' = 1 needs i < 0) and P3 mends it |

## B509: what I checked
- **A1.** "Around zero" must also say that pair(a), pair(b) are linearly independent. Lemma 1 uses this in "a and b determine y". The sheet's conditions give it (1 - a2 b1 > 0), so no result changes.
- **Lemma 1.** alpha, beta are right and positive. l >= 0 on C and l(v) = 0. l = 0 exactly when a, b, x are dependent, and then the family has one member. A second member on the same facet has three terms >= 0 with sum 0, so it is the same triple.
- **Shape.** One non-dependent member gives C inner points. If C contains a line there are at most 2 facets. Otherwise one plane section sees all rays, both charts and v3 = 0 included. Points inside different edges are in strictly convex position.
- **Lemma 2.** b(L) - b'(L) depends on v alone only because the pairs are equal, and this is the only place where "straight" is used. Two copies of one vector up to scaling do no harm: neither is ever a label.
- **Lemma 3.** The shortest-distance argument also works cyclically. Removing a letter that occurs once loses at most 2 changes.
- **N2, N3.** With N >= 3 neighbours are different members and share at most one vector. N <= 2 and k = 1 are checked.
- **NK.** Deleting vectors keeps members, and classes of size 1 are covered by 2k+2m-2. The sum is 2K'n + 2Kn. So order n^2 needs at least two groups with order n directions.
- **S1.** sum r_j(r_j-1) = c* n(n-1), then Cauchy-Schwarz: right. c <= 2 for equal a2: right.

## B508 P1, P2: what I checked
- **B1, ties (P1).** "Ties broken in any way" and "a line crosses fewer than L of the (L/2)^2 parents" do not fit together. If all a_p are equal and all b_q are equal, every block rectangle is the same point, and one line meets all (L/2)^2 of them. Repair: move the p, q slightly so that all slopes in the six directions differ. Members survive, and any tie order can be reached. Apply P1, then let the shift tend to 0 along a sequence with the same blocks and the same exceptional members. "The line meets the closed rectangle" survives the limit. The rest of P1 is right: 4nL pairs, 6L^2 batches, geometric sum.
- **B2, very large R.** "e.Q_b' lies in an interval of length <= 4/R" is true only for R <= n/(2K1); the true length is <= 3/R + 2K1/n. Repair: with R* = min(R, n/(2K1)) the length is <= 4/R*, and the proof gives w(16/R*) >= (g^2/4 - o(1)) R*/16. Hence R* <= R0, and for n > 2 K1 R0 this means R <= R0. Take w non-decreasing and bounded (as in Lemma 1 of S1).
- **B3, small points.**
  - First keep one chart with at least half of the chosen members (delta c becomes delta c/2). Only then is "different active b have different Q_b" true.
  - Let E keep only triples near in all six directions. At least half are, since eps = delta c/12. Then S1 applies as stated after the cut into classes.
- **Rest of the lemma, right as written.**
  - At most one rank block straddles an end of I, so at most M0 targets are lost there.
  - Widths h in two directions at angle >= 30 degrees give diameter < 4h.
  - (b',x') fixes a, so different a give different b'.
  - Sum of deg(a)^2 >= c1^2 n^3/4 gives g n^2 pairs of hubs.
  - The hubs around x0 carry >= g c1 n^2/2 members.
  - Classes [T/2,2T]: 1 + log2(R0) suffice. The scaling by T keeps members and tameness.
- **No circle in the constants:** c, delta, then M0, K1, c1, g, R0, c2, then M, n. M0 is fixed before the classes are cut and does not change.
- **P3.** -P_a = -W_x + t_x Q_b is right, so S1 applies with positive ratios. The window gives i in [1,2M-1], j in [M,2M): complete, with different rows, columns and hubs.
- **Claim F rests on:** P982 Theorem A, S1 of P985 with its repairs and quoted theorems, and P926 for hubs of different t_x ("whatever the positions"). P926 was not in my folder. I did not prove S1 or Theorem A again.
- **Scope:** hubs with both signs positive; negative hubs are covered by B509 when a2 = b1 = 0 (at most 4n-4, any t_x). Only grad q_b or grad p_a tame, not grad w_x. No rate.

## Tests
- **T6.** B509: first false line is Lemma 1, "l >= 0 on C". Without common heights no function L is >= 0 on all vectors, so K and C say nothing about the triangles. The hypothesis of N2 fails as well (two groups bend). B508: first false line is in P1, "Theorem A bounds each batch"; it needs f and g (Lemma H). P2 itself speaks only of near triples and is never reached.
- **T7.** B509: Lemma 1 stays true one dimension up. First false line: "if C contains a line ... at most 2 facets", then "bounded convex polygon ... cyclic order". The example x_k = (-1,-1; k^2,2k,2k,1) is right: values (i-i')^2, (j-j')^2, (k+i+j)^2. B508: again P1, "Theorem A bounds each batch"; there all n^2 triples are members although an uphill direction exists.
- **Exact, fractions in R^5 (`t.py`).** 260 random cases, n = 3 to 6, three types (a2 free; t free; all straight), 3002 members. Lemma 1, strict convex position and "no u,v,u,v" for straight labels held every time.
  - Largest families for n = 3, 4, 5, 6: 5, 6, 7, 8 with two straight groups (bound 8, 12, 16, 20); 5, 6, 7, 7 with three (bound 6, 9, 12, 15).
  - The label of the third, bent group did show u,v,u,v in 2 runs.
  - B509's example: the a-label changes 8, 12, 16 times for m = 4, 6, 8, as claimed.
  - These sizes check the lemmas only; they say nothing about growth. The ratio lemma was checked by hand only.

**Weakest point:** not in these two proofs, but in what Claim F quotes (S1 step 4, and the wording of P926 for different t_x).
