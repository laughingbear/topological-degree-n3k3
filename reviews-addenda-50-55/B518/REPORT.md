**K: CORRECT AFTER REPAIR (one hypothesis on the directions; false example without it). K2: CORRECT (small wording repairs; one closing remark is a GAP). Corollary for families: CORRECT, given Theorem C of P983.**
B518, cold reader, finished 12-26. Every step proved again by hand; one small exact computation (t.py). This does not touch curves that are straight in part, the two-sided bends, or (2C).

| Item | Verdict |
|---|---|
| K step 1 (ranks to distance) | CORRECT, once the directions are fixed AFTER the affine map (R1) |
| K step 2 (quotients, compactness) | CORRECT |
| K step 3 (shared mass) | CORRECT |
| K step 4 (no atom) | CORRECT |
| K step 5 (geometry) | CORRECT, two words to add (R2) |
| Closed strictly convex curve | CORRECT, no smoothness needed |
| Curvature going to 0 | WRONG for two directions fixed before the map; CORRECT for families |
| "Contains S2" | CORRECT (gap >= 1/(Kn) on a fixed arc gives a limit without atoms) |
| Clusters along a curve | CORRECT AFTER REPAIR (R3) |
| K2 (1), (2), (3) | CORRECT |
| K2, both consequences for g -> infinity | CORRECT (R4) |
| "The step can be repeated" | GAP, but not needed (R5) |
| "Only one-scale survivors: lines, area, strange measures" | Not proved as worded (R6) |

## Theorem K
**Step 1.** Uses only that Q lies in the unit disc up to o(n) points; extra points narrow the boxes. Loss O(M0 n^2/K).
**Step 2.** The n diagonal pairs a = a' cost only n^2 out of c1^2 n^3. For fixed (a,a'): b' gives x, x gives b, so b -> b' is one-to-one. Shifts are bounded because psi(Q_b) is near Q_b'.
**Step 3.** The pair measures have mass >= c' and marginals <= mu_n, and lie within C r_n of the graph of psi_n. On a compact product all of this passes to the limit. Repeated points do no harm.
**Step 4, the count of a's.** Right. With a' fixed, (b,b') gives x (from a',b'), then a (from b,x), so each pair is used by one a. Each a uses >= c'n pairs, and there are at most n * n sup mu_n(ball) pairs. sup_z mu_n(ball(z,2Cr)) passes to the limit with radius 3Cr. Without atoms sup_z mu(ball(z,r)) -> 0 by compactness. So every set of full L-measure is uncountable.
**Step 5.**
- *"psi(A_j) contains I for uncountably many psi" is justified.* Each psi in the support has some j, k with infinitely many common points of psi(A_j) and A_k. Both arcs then agree near an accumulation point, so they share a piece I with rational end parameters. There are countably many (j,k,I) and uncountably many psi, so one triple serves uncountably many. No measurability is needed.
- An uncountable set in a separable metric space contains one of its own limit points: this gives psi_i -> psi_0, all in the set.
- theta_i carries J into A_j. After scaling, u + t z vanishes at one point at most; elsewhere the chord direction tends to the tangent, as A_j has no double points. If t = 0 the paths are parallel lines, otherwise lines through one centre. So a piece of J is straight, and A_j is straight by analyticity.

**Closed strictly convex curve.** I proved the "at most 2 points" statement for ratio not 1 (translates: standard, from memory). Three common points give two homothetic triangles q, p on one strictly convex curve, q smaller. Write the centre in barycentric coordinates of p. If all are >= 0, q lies in p. If two are negative, one q_i lies behind a corner of p. If one is negative, one q_i lies in the trapezoid of the four other points. Each case contradicts strict convexity.

## Repairs
- **R1 (needed).** Say: *near in two directions at angle >= 30 degrees, measured after the affine map.* "Affine maps change nothing" is not true for two directions fixed beforehand. **Example (exact fractions, t.py):** Q_b = (t, 2^-n t^2), D on the line y = 0, random s_a, directions (1,0) and (1,2). The density is .292, .283, .292 at n = 30, 60, 120. In standard position (t, t^2) with directions (1,0), (0,1) the same rule gives .034, .017, .008. So the sentence on curvature n^-1 or n^-1/2 needs nearness in the pulled-back directions. **Families have it:** Theorem C holds for every e with one constant, so e may depend on n.
- **R2.** "Analytic arc" must mean non-zero speed, or remove the critical points: they are countably many, so of mu-mass 0. Cut open or infinite arcs (spiral) into countably many compact ones.
- **R3.** With clusters of at most C n/m points, mu need not equal the limit of the centres; it is <= C times that limit, which is enough. The diameters must tend to 0 after the affine map: for a flat arc (t, k t^2) that means diameter/k -> 0.
- **R4.** For K inside clusters, the hypothesis must be: every weak limit of the rescaled clusters is as in K. One common affine map is really needed, because Theorem C loses C n^2/M^(1/2) for each direction, and these losses cannot be added over m different directions.
- **R5.** After one cut only nearness in distance (d/g) is left, not in rank, so K2 cannot be applied to its own output. Apply it directly to the finest clusters of the original system instead; it assumes nothing about the centres. This needs a common d and g on that level.
- **R6.** Smooth curves that are not analytic are neither excluded by K nor listed as survivors.

## Theorem K2
**(1)** The box of a good b lies inside the cluster's interval. So the box of its hub meets an interval of length <= 2d, at most 2M0 hubs lie outside it, and at most O(M0 g/K + M0) hubs have wide boxes. Total loss O(M0 n^2/K + M0 n^2/g), so g >= C M0/c is needed, as the text says. Dropping small (a,i) is then superfluous but harmless.
**(2)** (b,b') gives x from a0, then a. Correct.
**(3)** psi_a(cluster i) with its error has diameter <= 5d and meets O(C^2) clusters. Loss O(C^2 c6 n^2). A pair with >= c2 g^2 triples remains. The number of a's is at most C^2 g/c6 (text: C g/c6). c2 depends only on c, C, M0.
**Consequences.** Move the two clusters into the unit disc by a common scaling and separate shifts: the psi_a stay homotheties, with error C/g. That is step 1 of K and formula (1) of S1. Only cluster i needs a shape, since the quotients act on it alone. The S1 grid is a grid of the family, because b' and x correspond one-to-one through a0.

## Two easy gains (mine, UNREVIEWED)
- **Mixed measures.** Let B1 be any set of b's whose own counting measure (divided by n) has a limit as in K. Then only o(n^2) near triples have b in B1, whatever the other slopes do: the other points only narrow the boxes, so K applies to B1 alone.
- **Analyticity is not needed.** Let mu be carried by countably many C^1 arcs, and let every set of points whose tangents all pass through one centre (or are parallel) have mass 0. Then K holds. *Proof.* Keep finitely many arcs with mass >= 1 - c'/4; E_psi = {z on them with psi(z) on them} has mass >= c'/2. L^1(mu) is separable, so choose psi_i -> psi_0 with E_i -> E_0 in measure, and almost everywhere along a subsequence. For almost all z in E_0, psi_i(z) and psi_0(z) lie on one arc for infinitely many i. So the tangent at psi_0(z) has the direction of one fixed field u + t z. By step 3, psi_0(E_0) has mass >= c'/2: contradiction. This covers all C^2 arcs with curvature > 0 and settles most of R6.

## Comparison
- **S2:** contained in K, with two directions instead of six and no lower bound on distances.
- **S2' (bounded crowding):** its text is not in my folder or in material/, so I cannot compare statements. If it bounds the number of points in each C/n-ball on a curved arc, K contains it, because K allows any crowding without atoms. K gives no rate, since it is a compactness proof; S2's method might give one.
- **S1:** neither contains the other (S1 treats plane-filling slopes and gives a grid).

## Tests
- **T6.** K and K2 speak only of points in the plane and stay true. The first false line is in the corollary, "Theorem C gives nearness in both directions"; inside it, "f <= p_a - a2 g everywhere, so H(u2) >= F_y(u2)". Without common heights there is no smallest f or g.
- **T7.** The first false line is the same sentence; inside it, "u2 lies between c_1 and c_2 on W", since Gamma is a surface. Exact: grad w - grad p - grad q = (-2j, -2i, 2), which would have to be nearly 0 in rank and never is 0. Steps 2 to 5 of K do not use dimension 2, and the T7 slopes lie on one line, so K would not apply to them anyway.

## Not checked
Remarks (a) and (b) of "What this leaves" (their computed numbers and the use of theorem B of s07), S1 itself, and the grid theorem. Weakest point: only R1; no gap remains in the two proofs.
