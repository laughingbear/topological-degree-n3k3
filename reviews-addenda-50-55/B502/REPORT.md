**Theorem U: CORRECT AFTER REPAIR** (wording and constants only, listed below). Corollary C: CORRECT.
**Theorem A: CORRECT** (only rounding to be written out). Theorem B: CORRECT AFTER REPAIR (one constant, 3L^2 -> 6L^2).

B502, cold reader, 2026-12-25. Each step proved again by hand, with signs. One reading; no counterexample found. I also re-proved the two-wall lemma; "10 runs" is right (at most 5 on each side of the point where the two wall lines meet).

## CLAIM-U
- **Lemma R: CORRECT**, both mirror cases. D_x is convex, so the chord point c is at or right of u. A left of B: the segment b1-a3 lies in B, strictly right of c. B left of A: use a1-a3' in A. For q the proof is the same word for word.
- **"Ranks fall, then rise": CORRECT.** rank(u) <= max(rank a1, rank a3) holds for every visited u between, not only for points of x; this gives r >= R(b).
- **S(g) stacked, sum <= n + D: CORRECT.** For g < g' in one block, S(g) >= R(g') >= S(g').
- **Estimate E: CORRECT.**
- **Case I: CORRECT AFTER REPAIR.** (i) X_G must be the hubs with a *near* member in G, not "what is visited in G"; else sum|X_G| <= 6n is false. (ii) The wall count says nothing if |P_G| or |Q_G| = 1; those G add at most 2n(1/eta + 1) = o(n^2), so C n^2 stands. "At most 9 different G" is right (k of them give k+1 runs).
- **Case II: CORRECT**; sum|Q'_G| <= n for "first" and again for "last", so 2n together.
- **General cut: CORRECT.** Order: K; then eta, L of Case II; then kappa', eta', L' of Case I inside each window; then n. Every o(n^2) is uniform over families.
- **Corollary C: CORRECT.** a + t_x b - d_x has one sign on a closed box that the line misses: (DIR) with e or -e. Members survive when other vectors are removed.

## CLAIM-A
- **Lemma H: CORRECT.** On V, h = f + t_x q - w_x is concave, h >= F_x > 0 above a and b, but h(c) = F_x(c) <= 0. For f-walls use p + t_x g - w_x.
- **Set-up, (a), (b): CORRECT.** A cell holds <= n < m members, so V(z) is crossed before the end of part r+1 (the last part runs to infinity). (a) 20 parts give 10 disjoint double parts, >= 11 runs. (b) With 4 low parts, the crossing from the 2nd comes before the end of the 3rd, so between x-points of the 1st and 4th.
- **(c) CORRECT, all constants redone.** Non-spanning walls serve <= m/2 members (288 c1 <= eps c). Spanning walls meet every height of r and do not cross, so they are stacked. The cell of z is convex with V(z) on its border, so no spanning wall lies between z and V(z), and z is below all walls stacked above V(z). A hub has <= 2W_r members in r. Low pairs sum to >= 175 n^2/eps > 9n^2.
- **(d) CORRECT.** Sum of F_r <= 2W_J; bad share per step 4+4+2+2 = 12 eps; 120/130 < 1. The 10 stretches are disjoint because the parts are nested. M ~ c^(-6) gives c <= C n^(-1/61). To write out: M an integer; drop < M^10 members to make parts equal.
- **Theorem B: CORRECT AFTER REPAIR.** At size N = n/L there are <= 4nL pairs (hub, child of a crossed box), and two signs in each of L^2 boxes, so <= 4L^2 + 2L^2 = 6L^2 batches, not 3L^2. The loss stays C n^2 N^(-d) and the sum is geometric.

## Tests
- **T6.** First false line, in the set-up of both: "a member is a point v where p alone gives f = min of ALL p, and F_y(v) < 0 for all other y". It needs one common height function. It is used in A as "h >= F_x" (Lemma H), in U as "p-cells convex and disjoint, D_x convex" (Lemma R). That no heights exist I took from the sheet.
- **T7.** A real test: (DIR) *holds* there with e = -v3 (the v3-part of grad(p+q-w) is -2) and all n^2 triples are members. Convexity and "h >= F_x" stay true. False line in U: "Gamma has exactly one point at each height" (no windows; u need not lie over the chord). In A: "Order Gamma by s" (no "between", no "runs").
- **T8.** Arcs are never counted, so the example with n^2 arcs is no conflict.

## Attempt to break it (`chk.py`, floating point, weak evidence)
120 random (DIR) systems with free ratios, 5 to 15 vectors per group, a quarter near the n^2-arc example (up to 91 arcs). Lemma R: 49,287 triples, 0 violations. Lemma H: 2,422 checks, 0 violations. Most runs of a wall pair: 3. With shuffled hubs H fails 19 of 2,914 times, R only 5 of 30,673, so the test has little power, above all for R. The verdicts rest on the hand proof.

A implies U with a rate; U is an independent second proof. Neither touches (S), Gap 1 without (DIR), or Gap 2.
