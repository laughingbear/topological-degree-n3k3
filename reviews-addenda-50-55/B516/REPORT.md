STATE: DONE. All items correct (three small repairs, those of B513). The T7 line of the claim is WRONG, as B513 says. The bonus proposition is CORRECT.
# Reader B516 on CLAIM.md and on B513's proposition
Verdict on CLAIM.md formed before B513-REPORT.md was opened. Every step proved again by hand. Taken as given: Theorem C and the uphill theorem of P983. `chk.py` (FLOAT, plus the T7 share, EXACT) is a sanity check only.

| Item | Verdict |
|---|---|
| Lemma 0 | CORRECT AFTER REPAIR (R1, rounding only) |
| Lemma L and the affine remark | CORRECT |
| Lemma Cor | CORRECT |
| Lemma D | CORRECT |
| D1, D2 | CORRECT (D2 is only a reduction) |
| S2', one fixed arc | CORRECT |
| S2', K fixed arcs | CORRECT AFTER REPAIR (R2) |
| S2', curvature going to 0 | CORRECT AFTER REPAIR (R3) |
| T6 line | CORRECT |
| T7 line | WRONG (replacement below) |
| **Bonus: Q on K lines** | **CORRECT** (small additions below) |

## What I checked
- **Lemma 0.** M1 = M^(2/3)/4 gives M1^(-1/2) = 2M^(-1/3) and M1 + M/2 <= M. For fixed a, z and q lie in the preimage of one hub block; at most 2n/M such intervals hold more than M/2 points of Q, and each costs at most M1 members, since (a,x) fixes b. The same holds with Q and D exchanged.
- **Lemma L.** The directions that put w between u and v form one open arc, as long as the angle uwv. As theta k/pi > 4, at least theta k/(2 pi) of the k directions lie in it. The constant of Theorem C is the same for every e, so the directions may be chosen after the affine map, and that map may depend on n.
- **Lemma Cor.** Two corners in one bin, each in the other's cone, would need pi <= 4 delta. So one of them is exceptional for the other, and r <= 2M_L + 1.
- **Lemma D.** sin(uvw) <= 2 rho/|uv| < delta/4, so the angle uvw is < delta/2. As b is not a corner, the cone around the direction v -> u misses more than M_L points; each has angle uwv > delta. This contradicts Lemma L.
- **D1.** Order of choice: delta, eta, M_L, m, eps, then n. Fewer than eps n/m groups are long. No circular choice.
- **S2'.** (i) Bounded crowding gives three points at mutual distance >= c''. A limit map other than the identity would put two different homothetic triangles into one strictly convex curve; impossible. (ii) At most two tangents pass through a point or have a given direction, so the three forms are independent, with a uniform bound, and |psi - 1| <= C/n. (iii) (b,x) fixes a', and each x serves at most C C0 of the b. So c n^2 <= C n, false for large n. No grid theorem and no sum theorem is used.
- **Repairs of B513.** All three are right and sufficient.
  - R1: round M1 down to a power of 2.
  - R2: S2' needs only c n^2 members with b on the arc. Quick proof: delete the other b's; the members that are left stay members.
  - R3: shear and stretch, cut into pieces of small turning, make the small move after kappa is known, pass to the limit in C^1. The error C|psi - 1|^2 needs only the bound on h''.
- **One remark on wording.** S2' does not contain S2 of P985. S2 needs nearness in six directions at one fixed M0. S2' needs it in all directions, with a loss that goes to 0 as M grows. Theorem C gives this, so for families S2' is the stronger statement. The hypothesis should say so.

## Bonus proposition: Q on K lines, at most C log n (K n + K^(1/2) n^(3/2)) members
**CORRECT.** Steps:
1. Give each b to one line and delete the other b's. The members left are a family on P, Q_i, X.
2. Take e across line i, so e.Q_b = c for all b of Q_i. The sign of e.grad(p_a + s_a q_b - w_x) is then the sign of (e.A_a + s_a c) - e.D_x, for all these b at once.
3. Sort these at most 2n numbers and halve repeatedly. Each pair (a,x) is separated in exactly one block. A block gives two boxes (a low and x high; a high and x low). In each box e or -e is uphill for ALL triples, which is (DIR').
4. All ratios are equal, so P983 gives N <= 2|X'| - 1 and at most 2|X'| + 10(|P'| n_i |X'|)^(1/2) members per chart.
5. On one level the P' are disjoint and so are the X'. Cauchy-Schwarz gives 2n + 10 n n_i^(1/2) per level, with about log n levels.
6. The sum of n_i^(1/2) is at most (K n)^(1/2). This is the bound.

Additions, none of them serious:
- Ties between the 2n numbers are broken by moving p and w only. Inside a box (DIR') is an open condition, so the further small move that P983 needs may also move Q.
- Two charts give a factor 2. The slopes are the same in both, so "Q on K lines" does not depend on the chart.
- Only s_a > 0 is used, not s_a in [1/2,2].
- The consequences are right: o(n^2) for K = o(n/log^2 n), and n^(7/4) log n for a lattice. For K of order n the bound says nothing.
- It uses P983 only: no Theorem C, no sums, no grid theorem.

## Attempts to break it (all failed)
- Lemmas L, Cor, D on random, curved, very flat and clustered sets: 4761 lens cases, 4761 cases for D and 240 sets for Cor, no violation (FLOAT). This tests the plane geometry only, not Theorem C.
- Groups with few points (all are corners, paid for by C k n); hubs that coincide with image points (not counted in the lens); an affine map that depends on n; crowding below 1/n (only the bound C0 is used).

## Tests
- **T6.** First false line: the input "Theorem C holds in every direction e" (no common heights, so "F_y <= L_pqy" fails). For the bonus: the quoted theorem of P983, at the same line.
- **T7.** The claim names S2 (i); that is too late. **Theorem C is already false one dimension up**, so the input of Lemma 0 is the first false line. In direction v1 the line of a_i gives -2i for every b, but the hub is at -2(i+j), with j - 1 hubs between. With i, j = 1..n the share of members with more than 4 hubs between is .375, .688, .844, .922 at n = 8, 16, 32, 64 (EXACT). B513's .25, .625, .81, .91 fit the numbering j = 0..n-1; there is no conflict. Inside P983 the false line is "u2 lies between c1 and c2 on W". For the bonus it is the same line.

## Scope
Not (2C). Everything here has b1 = 0 and equal ratios. Still open: curves with unpinched curvature and no rich lines, crowding at many scales, clusters. I did not check B513's table on the two-level example of breaker S.

**Readers now:** the lens lemma and S2' have two (B513, B516), with R1 to R3 and the new T7 line written in. The bonus was written by B513 and has one reader (me), so it needs one more.

Files: /home/claude/blitzT/r3/B516/REPORT.md, /home/claude/blitzT/r3/B516/chk.py
