STATE: DONE, 23:42 PT. **Claim F: CORRECT AFTER REPAIR** (small repairs R1 to R4; no gap, no counterexample). By-product: the limit t_x in [1/2,2] can be dropped (UNREVIEWED). One sentence of P985 goes too far (R5).
B508, cold reader. Hand reading; `chk.py` holds a few exact checks. Longer proofs: `PROOF.md`. Everything of mine is UNREVIEWED. Nothing here claims (2C).

## Line by line
| Line | Verdict |
|---|---|
| Statement | CORRECT AFTER REPAIR: n0 depends on c, w **and the share delta** |
| (1) different slopes | CORRECT AFTER REPAIR (R1) |
| (2) nearness for every e, one K | CORRECT, proved again from Theorem A |
| (3) hypothesis of S1 | CORRECT; the worry about signs vanishes (R2) |
| (4) grid | CORRECT AFTER REPAIR (R3) |
| (5) grad p_a | CORRECT |

**R1, two charts.** "Only the lower of two b with equal grad q is ever active" is true in one chart only. In the other chart the other b is the lower one: q = 0 and q' = v3 are lowest for v3 = -1 and v3 = +1. So first keep the chart with at least half of the members (delta c becomes delta c/2), then delete vectors that are not active there. The same for p. For hubs the remark is true per chart but not needed: S1 never asks that the maps differ, because (a,b) fixes the hub.
**R2, sign.** Write -P_a = -W_x + t_x Q_b. Then S1 applies word for word with ratio s = t_x > 0, maps labelled by hubs and targets -P_a. No remark about quotients is needed.
**R3, the window.** "Put k = i+j, j' = 3M-j" does not give a full grid on 0 <= k, j' < 3M (k = 0, j' = 1 needs i < 0). Take 2M <= k < 3M and M < j' <= 2M. Then 1 <= i <= 2M-1, M <= j < 2M, all triples exist, and rows, columns and hubs differ (exact check for M = 1, 2, 5, 9).
**R4, constants.** Order: chart, c, delta, w; eps; K = M0; M from P926; then n. eps = delta c/12 is more than enough: at least half of the chosen members are near in all six directions at once.

## The four questions
1. **One K for all e, ranks among ALL a and b? Yes.** The blocks cut all of P and all of Q, and the loss 6L^2 · C(n/L)^(2-d) uses only Theorem A, whose constant does not see e, t, p, q, w. So K = (C/eps)^61, and e may be chosen after the points are known (PROOF P1). I read the proof of Theorem A again without finding an error, but did not write it out again; it stands on its own two readers.
2. **Is (3) enough for S1 as stated? Yes.** Theorem B says that the line meets the rectangle spanned by two rank blocks of size K, which is what step 0 of S1 uses. Points of B outside the tame set only shorten gaps. The affine map z -> Lz + v keeps the ratios t_x; directions pull back by L^T. I went through steps 0 to 5 of S1 with hubs as maps: they use only t_x in [1/2,2] and "no two triples share two entries".
3. **Ratios outside [1/2,2].**
   - A class [T/2, 2T] becomes [1/2,2] by scaling the second coordinate (Q becomes TQ, still tame).
   - By classes alone, a fixed number is allowed, or a number growing at an unknown slow rate, since n0(c) is not explicit.
   - **Better: no limit is needed (PROOF P2, UNREVIEWED).** If two hubs with t_x' = R t_x share a fixed share of the a's, the b's of x' are squeezed into a set of diameter 16/R. A tame set forbids that for R > R0(c, w). So a fixed share of the members has t within a bounded factor. **Claim F then holds for all t_x > 0.** This lemma needs a second reader.
4. **Signs of c1, c2.**
   - The sheet asks c1c2 > 0 for all hubs. Hubs with both positive keep their members when the others are deleted, so Claim F is unaffected if the chosen share lies on positive hubs.
   - Hubs with both negative obey F_x >= 0 instead, so Theorem B is not proved for them. They need the separate linear bound (NEG.md, reader B509). Until that is read, state F for positive hubs only.
   - c1c2 < 0 is outside F.

**R5, a sentence in P985 to correct.** Its "Consequence" allows "grad q_b (or grad w_x)" tame and then says "the same" for free t_x. For free t_x only **grad q_b or grad p_a** is covered. With grad w_x tame, W_x = P_a + t_x Q_b is not a map of b that belongs to a, since t_x changes with the hub, and two hubs may have equal grad w and different t. So S1 says nothing there: OPEN, not refuted. STEP.md words this correctly.

## What Claim F rests on
- P982 Theorem A (two readers) and with it the two-wall lemma; Theorem B follows.
- P985 S1 (two readers), with the readers' repairs written in.
- Quoted theorems: Balog-Szemeredi-Gowers in Tao's form (through SL_3(R)), or only its graph lemma by B506's route; Furstenberg-Katznelson.
- Grid theorem P926, **for arbitrary positions, that is with hubs (1, t_x, w) of different t_x**. The sheet says "whatever the positions"; P926 itself was not in my folder, so the coordinator should check this wording.

It gives no rate. Slopes near curves or lines, and tight clusters, stay open.

## Tests
- **T6 (straight spheres).** First false line: **(2)**. Hubs are (1, Q^(2i), 0, 0), and e = (1,0) gives e.P_a > 0, e.Q_b > 0, e.W_x = 0. So the line misses even the full box, for every triple and every K (exact, m = 4, 8, 16, 32: 0 near out of 6, 28, 120, 496). Theorem B fails because there are no heights, so no f and g. In (1) the reason also has no meaning there, but its conclusion (different slopes) is true.
- **T7 (one dimension up).** First false line: **(2)** again. Line (1) is true. With e = minus the third gradient coordinate, e.(P_a + t_x Q_b - W_x) = 2 for all n^2 members, while e.P_a = e.Q_b = 0: no member is near (exact, n = 4, 8, 16, 32). The cause is Theorem A ("order Gamma by s"). The last line of (4), "the grid theorem forbids it", is false there too, since the example is itself a complete grid.

## Attempts to break it that failed
Repeated slopes (harmful only through the second chart, R1); negative ratios (R2); equal or nearly equal hub maps (excluded, since (a,b) fixes the hub); most b outside the tame set; tame set known only after an affine map that changes with n (harmless, K does not depend on e); ratios spread over many scales (P2).

**Done:** all lines, all four questions, T6, T7. **Left:** a second reader for PROOF P2; the wording of P926 for free t_x; the correction R5 in P985.
