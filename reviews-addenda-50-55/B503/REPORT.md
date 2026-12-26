**Theorem U (with Corollary C): CORRECT.** Two harmless constants to correct.
**Theorem A: CORRECT, with d = 1/61.** Theorem B: CORRECT AFTER REPAIR (a constant only: 6L^2 batches, not 3L^2).

B503, one cold reader, by hand; nothing from outside the folder. Every step was proved again. Both proofs rest on one quoted fact, the two-wall lemma (sheet 2.1). I re-proved it too, with "at most 10 runs": V crosses W at one height; on each side of it 6 runs would contain a1 b1 a2 b2 a3 with the b's uphill of the a's wall, in one of the two roles. So <= 5 + 5.
Scope: a2 = b1 = 0, hubs with c1, c2 > 0. Gap 1 stays open (statement (S)), Gap 2 is untouched.

## Claim A
- **Lemma H: CORRECT.** Take h = f + t_x q - w_x: concave on V, h >= F_x since q >= g and t_x > 0. (DIR) gives h > 0 on V above a and b, so h(c) > 0, but h(c) = F_x(c) <= 0. For f-walls use p + t_x g - w_x. V parallel to e is excluded by the perturbation.
- **Set-up: CORRECT.** If V(z) were crossed only after part r+1, that part (m > n members) would lie in one q-cell, which has <= n members.
- **(a) CORRECT.** 20 common parts give 10 disjoint stretches r, r+1, each with both walls, so >= 11 runs. 19·(3n)^2 = 171 n^2.
- **(b) CORRECT.** Low in r1<r2<r3<r4: the crossing belonging to r2 is after r1 and before the end of r2+1 <= r3, so between two x-points below V. 3 · n · 3n = 9n^2.
- **(c) CORRECT.** All constants checked.
  - Non-spanning walls serve <= 0.48 m members. A spanning wall is one edge of a convex cell, crossed before and after r, so it covers all heights of r, and these edges are stacked.
  - A q-cell with V(z) on its boundary cannot reach over the next spanning wall, so z is below all >= 2k spanning walls above V(z).
  - k = m/(32W_r) > 9 sqrt(n), so rounding is harmless. (x,W) serves <= 2 members, so >= m/(8W_r) hubs. The low pairs add up to about 175 n^2/eps > 9n^2.
  - The condition "W_r <= V_r" is never used and can be deleted. For R = 1 use W, V <= 3n directly.
- **(d) CORRECT.** Bad share per step: 4eps (J) + 4eps (r) + 2eps (F_r for W, V) + 2eps (members) = 12eps, and 120/130 < 1. The wall W(z) is the same at all 10 levels, and the stretches "J_i before J_(i+1)" are disjoint: >= 11 runs. M ~ c^(-6), M^10 < cn/2, so c >= C n^(-1/61).
- **Order of constants: CORRECT.** eps = 1/130, c1, C1, M (from c), then n.
- **Theorem B: CORRECT AFTER REPAIR.** At block size N = n/L a hub crosses < L parent boxes, so it has <= 4L child boxes: <= 4L^2 full batches, plus <= 2L^2 part batches (e and -e). So 6L^2, not 3L^2. The loss is still C n^2 N^(-d) and the sum over N >= K is C' n^2 K^(-d).

## Claim U
- **Lemma R: CORRECT, both mirror cases.** F_x(c) >= 0 puts c at u or to its right. A left of B: the segment b1a3 in B is right of c at u's height. B left of A: the segment from a1 to the point of A at a3's height does it. For q the same, because D_x does not change and q-cells are convex and disjoint. Ranks are the same over all of J, since two convex cells that swap sides would meet.
- **"Ranks fall, then rise": CORRECT.** The p's of one hub are different, so no inner local maximum. r >= R(b) holds against visits by all hubs, which is what is needed.
- **"S(g) stacked, sum <= n + D": CORRECT.** For g < g' in one block, g' is among g+1..g+D, so S(g) >= R(g') >= S(g').
- **Estimate E: CORRECT.** min(s, uv) <= sqrt(s) sqrt(uv), then Cauchy-Schwarz; each pair (p,q) is in <= 1 member.
- **Case I: CORRECT.** A hub is near in <= 3 + 3 coarse windows. If k windows G contain both walls there are >= k+1 runs, so k <= 9 and 81 n^2. Going to sum|P_G||Q_G| adds O(n/eta), so n must be large after eta. Order: kappa, eta, L, n.
- **Case II: CORRECT.** Small slip: sum|Q'_G| <= 2n, not n (first and last window). Only the constant in O(sqrt(eta)) n^2 changes. Case I is used L times with L fixed, and its bound is uniform over sub-families.
- **General cut: CORRECT.** Order: K, then the o(n^2) of Case II, then n.
- **Corollary C: CORRECT.** On a box that the line misses, a + t_x b - d_x keeps one sign, so e or -e is uphill for all triples. Deleting vectors keeps members. 2L^2 families, L fixed.

## The false line in the tests
- **T6, straight spheres.** (DIR) is NOT what fails. Scaled to section 1 they are p-type C_k, q-type B_j, hubs A_i with t_i = Q^(2i), w = 0, and e = (1,0) is uphill for all triples. What is missing is the height.
  - U: the first false line is "the cell {v : p(v) < p'(v) for all other p'}", so Gamma, D_x and Lemma R have no meaning.
  - A: "h >= F_x" in Lemma H (one g <= q for all hubs), and p' >= p in the two-wall lemma.
  - So U says: no heights turn order m^2 of these triangles into members. This is a true use of the theorem, not a contradiction.
- **T7, one dimension up.** (DIR) holds there too: e = minus the last coordinate gives +2 for every triple. Lemma H and the convexity of D_x stay true.
  - U: "Gamma has exactly one point at each height; time = height" is false, because heights are now a plane.
  - A: "Order Gamma by s" is false, and with it "next leaves", "between" and "runs".
- **T8.** Arcs are never counted, so the example with n^2 arcs is no obstacle; n^(3/2) < n^(2-1/61).

## Attempts to break it
Numerical check (floating point, `chk.py`, 80 random (DIR) configurations and 80 controls per seed, 3 seeds, 4 to 15 vectors per group, free ratios):

| | with (DIR) | control without (DIR) |
|---|---|---|
| Lemma R violations | 0 of about 626,000 sampled triples (many trivial) | 1,198 of about 329,000 |
| Lemma H violations | 0 (only 224 usable cases) | 40 (300 cases) |

At most 3 runs were seen, so the bound of 10 was not put under stress. This is weak evidence; the verdicts rest on the hand reading. I did not run the n^2-arc example.

Advice: A gives a rate and contains U, and B contains C, so keep A + B as the main text and U as an independent second proof.
