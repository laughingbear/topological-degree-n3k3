STATE: DONE (00:06 PT). Every item is correct, some after small repairs. One test line (T7) is WRONG. Bonus: polygons with few edges are settled (UNREVIEWED).
# Reader B513 on CLAIM.md (prover 2: slopes on curves and in clusters, no uphill direction)
Read by hand, every step proved again. Small checks: two.py (FLOAT), t7.py (EXACT), cor.py (FLOAT). Taken as given: Theorem C and the uphill theorem of P983.

| Item | Verdict |
|---|---|
| Lemma 0 | CORRECT (R1) |
| Lemma L (lens) and its affine remark | CORRECT |
| Lemma Cor | CORRECT |
| Lemma D | CORRECT |
| D1, D2 | CORRECT (D2 is only a reduction, as the author says) |
| Theorem S2', one fixed arc | CORRECT |
| S2', K fixed arcs | CORRECT AFTER REPAIR (R2, one sentence) |
| S2', curvature going to 0 | CORRECT AFTER REPAIR (R3) |
| T6 line | CORRECT |
| T7 line | WRONG, replacement below |

## What I checked
- **Lemma 0.** Between Q_b and z: at most M1 points. For fixed a, z and q lie in the preimage of one hub block. These preimages are disjoint, at most 2n/M of them hold > M/2 points of Q, and each serves at most M1 members, since (a,x) fixes b. Loss 2n^2 M1/M. The exchange of Q and D works the same way.
- **Lemma L.** w is between u and v for an open arc of directions of length exactly the angle uwv. At least theta k/pi - 1 >= theta k/(2 pi) of the k directions fall in it, because theta k/pi >= 4. The sum of the angles is <= 2 pi M. Theorem C has one constant for all e, so M_L does not depend on the affine map, even if that map is chosen after Q.
- **Lemma Cor.** Two corners in one bin that lie in each other's cones would need pi <= 4 delta. So r(r-1)/2 <= r M_L.
- **Lemma D.** sin(uvw) <= 2 rho/|uv| < delta/4, so the angle uvw is < delta/2. Points outside the cone around the direction v -> u have angle uwv > delta. Small groups (<= M_L + 1 points) consist of corners and are paid for by C k n.
- **D1.** Fewer than eps n/m groups are long, and they hold <= eps n points. Order of choice: delta, eta, M_L, m, then n.
- **S2'.** (i) c'n points with bounded crowding contain three at mutual distance >= c''. A limit map other than the identity would give two homothetic triangles in one strictly convex curve, which is impossible. (ii) The 3 x 3 determinant is bounded below. (iii) A disc of radius C'/n holds <= C C0 of the Q_b, so c n^2 <= C C0 n, false for large n. S2' needs neither the grid theorem nor any quoted sum theorem.

## Repairs
- **R1.** Theorem C is proved for blocks of size 2^r: round M1 down to a power of 2 (only constants change).
- **R2.** Say that S2' needs only c n^2 members with b on the arc; the other b may lie anywhere. This is true: Lemma L counts all of phi_a(Q), which contains the image of the arc part. The K-arc case uses exactly this.
- **R3.** (a) If kappa -> 0, the total turning is <= Lambda kappa times the length, so the arc is a graph; subtract its tangent and divide by kappa. If kappa stays away from 0, first cut into boundedly many pieces that turn by less than pi/2. (b) Choose the small general-position move after kappa, so that it is still far below 1/n after stretching. (c) The limit step: with 1/Lambda' <= h'' <= Lambda', a subsequence converges in C^1 to a strictly convex graph, and normals converge too. So (i) and the determinant in (ii) pass to the limit; the error C|psi-1|^2 needs only the bound on h''. I see no gap left there.

## Special question: the two-level example of breaker S
Lemma L is not contradicted. **The example does not satisfy the hypothesis "near in every direction".** It passed 12 fixed directions only because its second coordinate is 1e-5 tall, so those directions all see the same order. Take the direction y + tau x with tau about the height of the set (written y + kx in units of one row). Median number of points strictly between (400 sampled triples each):

| n | 100 | 400 | 1600 | 6400 |
|---|---|---|---|---|
| direction x | 0 | 0 | 0 | 0 |
| direction y + kx | 3 | 6 | 14 | 26 |
| share of triples with more than 10 between | .01 | .18 | .63 | .82 |

It grows like n^(1/2). Reason: the vertical error is a fixed part of a row, and in that direction about k points lie inside it. Lens counts (delta = .3, median): 0 at row height 1e-5, 2 at 1/k (both bounded), but 12, 23, 61, 106 at row height 1. So Lemma L's conclusion fails in the stretched frame, as it must when the hypothesis fails.
**Consequence for P985:** the warning "a fixed share of the a's need not have one ratio or one centre" is shown only for 12 fixed directions. For nearness in ALL directions, which Theorem C gives, it is open again.

## Tests
- **T6.** First false line: the input "Theorem C holds in every direction e" (no common heights, so "F_y <= L_pqy" fails). Agreed.
- **T7.** The claim names S2 (i). That is too late: **Theorem C itself is already false one dimension up**, so the first false line is the input of Lemma 0. On the sheet's complete grid, in direction v1, the line of a_i gives -2i for every b, but the hub sits at -2(i+j), so j - 1 hubs lie between. EXACT share of members with more than 4 hubs between: .25, .625, .81, .91 at n = 8, 16, 32, 64. Inside Theorem C the false line is "u2 lies between c1 and c2 on W".

## Bonus: Q on a straight-edged polygon with few edges (UNREVIEWED, mine)
**Proposition.** b1 = 0, t_x = 1, a2 free, no uphill direction assumed. If the slopes Q_b lie on K lines, a family has at most C log n (K n + K^(1/2) n^(3/2)) members. **So o(n^2) as soon as K = o(n/log^2 n).**
*Proof.* Give each b to one line; Q_i = the b's on line i, n_i = |Q_i|. Deleting vectors keeps members, so the members with b in Q_i are a family on P, Q_i, X. Take e with e.Q_b = c on line i. The sign of e.grad(p_a + s_a q_b - w_x) then compares two numbers, e.A_a + s_a c and e.D_x, whatever b is. Sort these 2n numbers (move ties apart by moving p and w only) and halve repeatedly. In each block (a's from one half, x's from the other) e or -e is uphill for all, with all of Q_i kept. P983 gives at most 2|X'| + 10(|P'| n_i |X'|)^(1/2) members per chart and block. Blocks of one level are disjoint, so a level gives <= 2n + 10 n n_i^(1/2). There are about log n levels. Sum over i, with sum of n_i^(1/2) <= (K n)^(1/2). QED (One line is Theorem B of solver 07.)
- Polygons, and the straight pieces of a general convex curve, are therefore done up to that K. A lattice Q (n^(1/2) lines) gets n^(7/4) log n without the grid theorem.
- The method stops at sets without rich lines: any n points lie on n/2 lines, and there the bound is n^2 log n. Strictly convex arcs are such sets, so S2' and the Proposition complement each other.
- T6 and T7: the first false line is the quoted theorem of P983. **It needs its own two readers.** It is not (2C): bends on one side only, equal ratios.

## Still open after this claim
Curves whose curvature is not pinched and which have no rich lines (for example many homothetic small arcs); crowding at many scales; clusters (D2 is only a first step).

Files in /home/claude/blitzT/r3/B513: REPORT.md, two.py, t7.py.
