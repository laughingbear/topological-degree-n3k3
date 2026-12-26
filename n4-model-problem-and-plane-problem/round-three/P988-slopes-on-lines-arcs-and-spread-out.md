# P988. No uphill direction: slopes on K lines, on curved arcs, and spread-out slopes with free ratios

> **What this is.** A working page with full proofs, copied except for this box and the cuts named below. It belongs to section 10.8 of [Addendum 54](../README.md). Work by Claude (Anthropic); all readers (names B…) were Claude too; no human has checked it; nothing here is checked in Lean. **Everything that no reader had read was cut from this copy.** The proofs were written before the readers read them; where an author had written "UNREVIEWED" over a part that was read later, the word is replaced here by the names of the readers.
>
> Names of other working pages: P926 = grid theorem (Addendum 53). P982 Theorem A, B = Theorems 54.23, 54.24. P983 = Theorem 54.21, its Theorem C = 54.22. P984, Theorem J = 54.25. P985: S1 = 54.26, S0 = 54.27, S2 = 54.28. P822 = the straight spheres of Addendum 52. P961 = examples in 5-space, now in the folder [all-dimensions](../../all-dimensions/PROOFS.md) (addition III). P980 = the problem sheet; "s07" and similar = notes of single solvers; paths and names like r3/… are folders of the working archive, not of this repository.

No human has read this. (2C) stays open. Setting: b1 = 0. "Slopes" = gradients of the affine functions q_b, p_a, w_x in the plane. No uphill direction is assumed anywhere on this page.

| no. | statement | status |
|---|---|---|
| **A** | Equal ratios, any bends a2. **If the slopes of the b's lie on K lines, a family has at most C K^(1/2) n^(3/2) log n members**; so o(n^2) for K = o(n/log^2 n). A lattice of slopes gives n^(7/4) log n without the grid theorem | PROVED (2: B516, B517); found by B513; rests on P983 only |
| **B** | Equal ratios, any a2. Slopes of the b's on one fixed arc of positive curvature with at most C0 points per piece of length 1/n: no family of c n^2 members for large n. Also K fixed arcs, and arcs whose curvature goes to 0 but stays even (largest over smallest bounded) | PROVED (2: B513, B516); rests on P983 only |
| **C** | Lens lemma and local scale: nearness in rank in all directions means distance at most C times the diameter of the group of b, for any grouping of the slopes into o(n) groups; slopes on curves of bounded length: distance C/n, any spacing | PROVED (2: B513, B516) |
| **D** | a2 = b1 = 0, ANY ratios t_x > 0. A family of c n^2 members cannot have a fixed share of its members with grad q_b (or grad p_a) in a tame set (P985). Not covered: grad w_x tame | step PROVED (2: B508, B510; ratio lemma B510, B517); rests on P982, P985 with its quoted theorems, and the grid theorem P926 (any positions) |

**What is left here.** Since P990 (Theorems K, K2, two readers): curved arcs with any spacing and even clusters with curved or spread-out insides are done too. Left: clusters with straight insides, very uneven (Cantor-like) sets, many levels. A and B together do polygons and even curves.
**Correction to P985.** Its "Consequence" said that for free ratios grad w_x may be the tame group. Only grad q_b or grad p_a (B508).
**Repairs.** A: constant 14.2 in place of 10; dependent members add at most n; two charts, factor 2. B: round M1 to a power of 2; other b's may lie anywhere; for curvature going to 0 subtract the tangent and divide by the curvature first. D: first keep one chart; eps = delta c/24; the window for the grid is 2M <= k < 3M, M < j' <= 2M.
**Tests.** T6: the first false line is inside P983 or P982 (no common heights). T7: Theorem C of P983 is already false one dimension up (share of members with more than 4 hubs between: .375 to .922 for n = 8 to 64, EXACT), so everything here fails at its input.

---
# A: proof (reader B513, section "Bonus") and verdicts of B513 on B and C
STATE: DONE (00:06 PT). Every item is correct, some after small repairs. One test line (T7) is WRONG. Bonus: polygons with few edges are settled (read since then by B516 and B517).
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

## Tests
- **T6.** First false line: the input "Theorem C holds in every direction e" (no common heights, so "F_y <= L_pqy" fails). Agreed.
- **T7.** The claim names S2 (i). That is too late: **Theorem C itself is already false one dimension up**, so the first false line is the input of Lemma 0. On the sheet's complete grid, in direction v1, the line of a_i gives -2i for every b, but the hub sits at -2(i+j), so j - 1 hubs lie between. EXACT share of members with more than 4 hubs between: .25, .625, .81, .91 at n = 8, 16, 32, 64. Inside Theorem C the false line is "u2 lies between c1 and c2 on W".

## Bonus: Q on a straight-edged polygon with few edges (found by B513; readers B516, B517)
**Proposition.** b1 = 0, t_x = 1, a2 free, no uphill direction assumed. If the slopes Q_b lie on K lines, a family has at most C log n (K n + K^(1/2) n^(3/2)) members. **So o(n^2) as soon as K = o(n/log^2 n).**
*Proof.* Give each b to one line; Q_i = the b's on line i, n_i = |Q_i|. Deleting vectors keeps members, so the members with b in Q_i are a family on P, Q_i, X. Take e with e.Q_b = c on line i. The sign of e.grad(p_a + s_a q_b - w_x) then compares two numbers, e.A_a + s_a c and e.D_x, whatever b is. Sort these 2n numbers (move ties apart by moving p and w only) and halve repeatedly. In each block (a's from one half, x's from the other) e or -e is uphill for all, with all of Q_i kept. P983 gives at most 2|X'| + 10(|P'| n_i |X'|)^(1/2) members per chart and block. Blocks of one level are disjoint, so a level gives <= 2n + 10 n n_i^(1/2). There are about log n levels. Sum over i, with sum of n_i^(1/2) <= (K n)^(1/2). QED (One line is Theorem B of solver 07.)
- Polygons, and the straight pieces of a general convex curve, are therefore done up to that K. A lattice Q (n^(1/2) lines) gets n^(7/4) log n without the grid theorem.
- The method stops at sets without rich lines: any n points lie on n/2 lines, and there the bound is n^2 log n. Strictly convex arcs are such sets, so S2' and the Proposition complement each other.
- T6 and T7: the first false line is the quoted theorem of P983. It is not (2C): bends on one side only, equal ratios.

## Still open after this claim
Curves whose curvature is not pinched and which have no rich lines (for example many homothetic small arcs); crowding at many scales; clusters (D2 is only a first step).


---
# B and C: proofs of prover 2 (its T7 line is wrong, see above)
# PROVER 2: proofs (hand; readers B513, B516). [M] = quoted from memory
Setting: Q = {Q_b}, D = {D_x} n points each in the plane, phi_a(z) = A_a + s_a z, s_a in [1/2,2]; T = triples (a,b,x), no two sharing two entries (so two entries fix the third; write x = a(b)). A direction e is a linear form; e*z = value.

## 0. Input and general position
Members are open conditions: move all vectors a little; then all pair directions of Q (and of D) are different, no ties. Theorem C of P983 holds for the moved family, every e, every M1: all but C n^2/M1^(1/2) members have a number z in the M1-rank block of e*Q_b with e*A_a + s_a z in the M1-rank block of e*D_x.
**Defect.** q = phi_a^(-1)(D_x). def_e(a,b,x) = larger of: number of Q-points strictly between Q_b and q in the order of e; number of points phi_a^(-1)(D_y) strictly between them.
**Lemma 0.** For every e, M: all but beta(M) n^2 members have def_e <= M, beta(M) = C M^(-1/3).
*Proof.* M1 = M^(2/3)/4. Outside C n^2 M^(-1/3) members: at most M1 Q-points between Q_b and z, at most M1 hubs between phi_a(z) and D_x. For fixed a the preimages of the hub blocks are disjoint intervals; at most 2n/M of them hold more than M/2 points of Q; they have at most M1 hubs each, so <= 2 n M1/M members of a. So the Q-points between z and q are <= M/2 outside 2n^2 M1/M members. Hub points between b and z: the same with Q and D exchanged. QED

## 1. Lemma L (lens). Nearness in rank in all directions = few points in the angle region
For points u != v let Lens_delta(u,v) = {w : angle uwv > delta} (union of two discs of radius |uv|/(2 sin delta) through u and v, minus u, v).
**Lemma L.** Fix delta in (0, pi/8) and eta > 0. There is M_L = M_L(delta, eta) such that for all but eta n^2 members (a,b,x), with u = phi_a(Q_b), v = D_x: Lens_delta(u,v) holds at most M_L points of phi_a(Q) and at most M_L points of D.
*Proof.* k = ceil(4 pi/delta) directions e_1..e_k, equally spaced mod pi. A point w is strictly between u and v in the order of e iff the line through w perpendicular to e separates u and v; these e form an arc of directions of length angle uwv. So if angle uwv = theta > delta, w is between u and v for at least theta k/pi - 1 >= theta k/(2 pi) of the e_i. Apply Lemma 0 with M in each e_i: outside k beta(M) n^2 members, sum over i of (points of phi_a(Q) between u, v in e_i) <= kM, hence sum over w in phi_a(Q) n Lens of theta_w <= 2 pi M, so the number of such w is <= 2 pi M/delta. Same for D. Choose M with k beta(M) <= eta; M_L = 2 pi M/delta. QED
Remark. Lemma L is invariant under every affine map of the plane (directions go to directions) and the maps phi_a stay homotheties z -> s_a z + P' after conjugation by a linear map, because s_a is a scalar. **So the whole near problem is affine invariant**: Q close to a line but not on it can be stretched across the line first (this is the "second tiny coordinate" of the task, used in all directions at once).

## 2. Lemma D (local scale). Rank-nearness becomes distance-nearness at the scale of any grouping
Call b a *corner of the group G* (G a finite set of points containing Q_b) if all but M_L points of G lie in one closed cone with apex Q_b and half-angle 3 delta/2.
**Lemma Cor.** A group G has at most (2 M_L + 1) ceil(2 pi/delta) corners.
*Proof.* Give each corner u an axis d_u of its cone; sort corners into ceil(2 pi/delta) bins of axis directions of width delta. If u, u' are in one bin and u' is in the cone of u and u in the cone of u', then dir(u'-u) is within 3delta/2 of d_u and within 5 delta/2 of d_u + pi: impossible for delta < pi/4. So each pair of corners of one bin gives an exceptional point to one of the two: binom(r,2) <= r M_L, r <= 2M_L + 1. QED
**Lemma D.** Let Q be cut into k groups in any way. All but eta n^2 + C(delta,eta) k n members satisfy
  |D_x - phi_a(Q_b)| <= (8/delta) diam(group of b).
*Proof.* Drop members whose b is a corner of its group (Lemma Cor: <= C k n members) and the eta n^2 exceptions of Lemma L. Let rho = diam(group), u = phi_a(Q_b), v = D_x, and suppose |uv| > 8 rho/delta. Points w of phi_a(group) are within s_a rho <= 2 rho of u, so angle uvw <= delta/2 and angle uwv = pi - angle wuv - angle uvw. The homothety phi_a (s_a > 0) keeps angles and cones, and b is not a corner: more than M_L points w of the group have angle wuv < pi - 3 delta/2, hence angle uwv > delta: more than M_L points of phi_a(Q) in the lens, against Lemma L. QED
No tameness, no spacing, no curvature is used. Lemma D does not use the hub set D at all (only phi_a(Q) in the lens).
**Corollary D1 (sets of bounded length).** After an affine map, let Q lie on K curves of total length <= Lambda (e.g. one convex curve in John position: Lambda <= 8 pi). Cut each curve into groups of m consecutive points (k <= n/m + K groups); the sum of their diameters is <= Lambda. At most eps n/m groups have diameter > Lambda m/(eps n); they hold <= eps n points, so <= eps n^2 members. Lemma D with m >= C(delta,eta)/eta and K = o(n): all but (2 eta + eps) n^2 + o(n^2) members have
  |D_x - phi_a(Q_b)| <= 8 Lambda m/(delta eps n) = C/n.
This is formula (1) of P985 (Step 0) for ANY spacing on curves; P985 needed tameness or mutual distances >= 1/(Kn).
**Corollary D2 (clusters).** If Q is cut into k = o(n) groups of diameter <= rho each, then for all but eta n^2 + o(n^2) members, D_x is within 8 rho/delta + 2 rho of phi_a(c_group) (c = any point of the group). So the system of group centres is near in DISTANCE with error O(rho); if the groups are at mutual distance R >> rho, this is an incidence system with relative error rho/R -> 0. (Not finished: the coarse system is not exact, and nothing is yet said about D.)

## 3. Theorem S2' (fixed curved arc, spacing condition weakened)
G = arc of a closed C^2 curve with curvature > 0 (fixed). Q on G with at most C0 points on every piece of G of length 1/n (points may be as close as they like; only bounded crowding). Then for n large there are no c n^2 triples of a family (near in rank, as given by Theorem C).
*Proof.* Corollary D1 gives formula (1) of P985 with K = C(delta,eta) for all but eta n^2 members (eta = c/10). Steps (i), (ii) of S2 are unchanged: they use (1), compactness of G, and that c'n of the Q_b are spread (true: by bounded crowding, c'n points cannot sit in a piece of length < c'/(C0) ... so their limit set is infinite). Step (iii): for fixed a, a given x has |D_x - phi_a(Q_b)| <= C/n for at most C C0 values of b (Q_b lies in a disc of radius C'/n, which meets G in a bounded number of pieces of length 1/n). So the sum is <= C C0 n < c n^2. QED
**Curvature going to 0 (pinched).** If the arc has length ~ 1 and curvature between kappa/Lambda and Lambda kappa (kappa may go to 0 with n), the linear map that stretches the normal direction by 1/kappa (Remark in section 1) turns it into a graph y = h(x), x in [0,1], with h'' between 1/Lambda' and Lambda'. This class is compact in C^1 with h'' bounds kept in the limit, so (i) and (ii) go through with constants depending on Lambda' only; tangential crowding changes by a bounded factor. So S2' holds for pinched arcs whose curvature tends to 0. (Hand argument, short; the C^1,1 limit step is the weakest line.)
**K fixed arcs:** take the arc with the most members (share c/K); S2' with c/K.

## 4. Where it stops (honest list)
- **General convex curves** (flat pieces, corners, curvature not pinched): S2 step (i) "two different homothets of G meet in <= 2 points" is FALSE: polygons (homothety at a vertex keeps both edges), curves made of homothetic arcs (arc 1 = psi(arc 2)). These are exactly the "lines" and "two-level" structures of breaker-S; one must then go to S1's group machinery, whose Lemma 1 (Beck for strips) needs tameness. First false line for curves with straight edges: S2 (i).
- **Q on an exact line**: flat, done (s07). **Q near a line, not on it**: stretch (section 1); the result is a general set, so this is not easier than (iii) of the task, only reduced to it.
- **Clusters**: D2 converts the fine level into distance error O(rho). Wanted next: the coarse system (k centres, error rho/R) is "exact up to o(1)", so an S0-type statement with error o(1) relative to separation, plus the fine system inside one group (a, group) as a new near system. Not done.
- **Step (iii) without bounded crowding** fails as written: if Q crowds in a piece of length << 1/n, the count "each x has <= C b's" is false; then that piece must be rescaled (it is nearly straight: stretch again). This is the "many scales" problem.
- **(iii) of the task (every Q made of such pieces):** Lemma D says what the right notion is: the natural error at b is the diameter of the smallest group of about m(delta,eta) points around Q_b that has b not as a corner. For tame sets this is ~ n^(-1/2) (useless, S1 used gaps instead); for 1-dimensional sets it is ~ 1/n. Not decided.

## 5. Tests
- **T6 (straight spheres of P822):** everything here starts from Theorem C of P983, whose proof fails there at "F_y <= L_pqy for all p, q" (no common heights). In my text the first false line is Lemma 0's input "Theorem C holds in every direction e" (section 0). Lemmas L, Cor, D themselves are pure plane geometry and do not see heights.
- **T7 (one dimension up):** the gradients live in R^3, and S2' step (i) "two different positive homothets of a strictly convex curve meet in <= 2 points" is false for surfaces (two spheres meet in a circle). Lemma L also changes: the set of directions e in which w is between u and v is no longer an arc of length = angle; the count becomes a solid-angle fraction and still works, so the first false line is S2 (i), as in P985.
- **T8:** S2' only excludes curved arcs with bounded crowding; n^(3/2) families, order n^2 arcs, small grids, and the two-level example (not on a pinched arc) are allowed.
- **T9:** strictly weaker than (2C): Q on one pinched curved arc with bounded crowding, b1 = 0, t = 1.

---
# D: the step as written by the coordinator (line (4) corrected in P3 below)
# The short extra step (to be read): free ratios, straight walls, NO uphill direction, spread-out slopes
Written out by the coordinator; readers B508, B510. a = (1,0,p), b = (0,1,q), hubs x = (1,t_x,w), t_x in [1/2,2] free.
**Claim F.** For every c, w there is n0: for n >= n0 no family of c n^2 members has a fixed share of its members with grad q_b in one w-tame set (P985); the same with grad p_a in place of grad q_b.
Proof. (1) Active vectors have different slopes: of two b with the same grad q only the lower is ever active; the same for p; for hubs with the same pair (t, grad w).
(2) Q_b = grad q_b, P_a = grad p_a, W_x = grad w_x, psi_x(z) = W_x - t_x z, a homothety of ratio -t_x in [-2,-1/2]. For a direction e, P982 Theorem B says: the line {value = e.W_x - t_x z} passes within K ranks of (e.Q_b, e.P_a) for all but eps n^2 members, K = K(eps). It holds for every e with the same K(eps).
(3) Let the tame share be delta. Take eps = delta c / 12 and the six directions of S1 (pulled back by the affine map that belongs to the tame set). Then in each of the six at least half of the delta c n^2 chosen members are near. This is the hypothesis of S1 with maps psi_x (indexed by hubs), points Q_b, targets P_a. The ratios are negative, but S1 uses only quotients psi_x'^-1 psi_x, whose ratios are positive.
(4) S1 gives, for every M, hubs x_i, corners b_j, a_(i+j) with all (a_(i+j), b_j, x_i) members, 0 <= i,j < 3M. Put k = i + j and j' = 3M - j: then the hub index is k + j' - 3M, so rows a_k, columns b_j', hubs constant along diagonals: a complete M x M grid. The grid theorem P926 (any position) forbids it for large M.
(5) grad p_a tame: exchange the first two coordinates (t -> 1/t).
Questions: does P982 Theorem B really hold with one K for all e, and for rank among ALL a and b? Is (3) enough for S1 as stated (near in the sense of ranks of targets and points)? Is the case of ratios outside [1/2,2] covered by cutting t into classes (how many are allowed)? Does "hubs with both signs of c1, c2" matter?

# B508: proofs written out (by hand; reader B510, the ratio lemma P2 also B517)
## P1. Theorem B of P982 from Theorem A, one K for all e
Fix e; sort ALL of P by a_p = e.grad p and ALL of Q by b_q (ties broken in any way). At level L = 2^i cut both orders into L blocks of size <= N = ceil(n/L); a box is the rectangle spanned by the numbers of two blocks. A hub x "misses" a box if a + t_x b - d_x has no zero on it; then it has one sign on the whole rectangle, so e or -e is uphill for all triples (block, block, such hubs). Members stay members when vectors are deleted, so Theorem A bounds each batch of <= N such hubs by C N^(2-d), d = 1/61.
Charge a member to the first level where its hub misses its box (level 1: at most 2 batches). At level L >= 2 the hub crossed the parent box. A line of negative slope crosses < L of the (L/2)^2 parents, so there are <= 4nL pairs (hub, child), hence <= 4L^2 full batches and <= 2L^2 part batches (e and -e in each box). Loss: 6 L^2 C N^(2-d) <= C' n^2 N^(-d). Sum over N >= K (geometric): <= C'' n^2 K^(-d). So K = (C''/eps)^61 works. C'' does not depend on e, t, p, q, w or n. All others pass through their box of size K, so "within K ranks" holds with ranks counted in all of P and all of Q. The directions may be chosen after P, Q, X are known.

## P2. The ratio lemma: Claim F for EVERY t_x > 0
Let delta c n^2 members with Q_b in the w-tame set be given, t_x > 0 arbitrary. Use P1 for the six directions and choose e, e' (angle >= 30 degrees) as in step 0 of S1. For a constant K1 drop the b (few) with fewer than M0 neighbours on either side within K1/n in e.Q or e'.Q. This leaves a set E of >= c1 n^2 triples, near for both e and e', with Q_b good. (No step on the target side is used yet: that is where S1 needs t <= 2.) Drop hubs with < c1 n/2 triples in E; c1 n^2/2 triples stay.
**Lemma.** There is R0 = R0(c1, M0, w) such that for large n two hubs x, x' with >= g n common a's, g = c1^2/8, have 1/R0 <= t_x/t_x' <= R0.
*Proof.* Let t_x' = R t_x, R > 1. For a common a take (a,b,x), (a,b',x') in E and points z, z' in the rank hulls of e.Q_b, e.Q_b', with u = e.W_x - t_x z and u' = e.W_x' - t_x' z' both in the hull of the rank block of e.P_a. All z lie within K1/n of [-1,1], so all u lie in an interval I of length <= 3 t_x. An a with e.P_a > sup I has at most M0 targets between sup I and itself: at most 2(M0+1) of the a have e.P_a outside I. In the same way at most 2(M0+1) of the rest have u' outside I. For all other a, z' lies in an interval of length 3/R, so e.Q_b' lies in one of length <= 4/R. The same for e'. So Q_b' lies in a set of diameter <= 16/R. Different a give different b' ((b',x') fixes a), and different b' have different points. So >= gn/2 points of the tame set lie in a set of diameter 16/R, and
 w(16/R) >= n^-2 * sum over these ordered pairs of 1/|q-q'| >= (g^2/4 - o(1)) R/16.
The right side grows with R, the left side is bounded: R <= R0. QED
**Use.** Sum over a of deg(a)^2 >= c1^2 n^3/4, so >= g n^2 pairs (x,x') have >= g n common a's. Some x0 is in >= g n of them. These hubs carry >= g c1 n^2/2 members and have t_x in [t_x0/R0, t_x0 R0]. Cut this range into <= 1 + log2(R0) classes of the form [T/2, 2T]; one class keeps a fixed share c2 n^2. Multiplying the second coordinate of R^5 by 1/T, and then b by T, gives b = (0,1,Tq), x = (1, t_x/T, w): members stay members, Q becomes TQ, and "tame" allows one affine map. This is the case t in [1/2,2] with constant c2. Hence **Claim F holds for all t_x > 0, however many classes the ratios fill.** For grad p_a exchange the first two coordinates.

## P3. Signs and grid
Near means -P_a = -W_x + t_x Q_b up to ranks. So S1 applies word for word with (its a, b, x) = (hub x, b, a), s = t_x > 0, P := -W_x, D := -P_a. No negative ratio ever occurs.
S1 with 3M gives members (a_(i+j), b_j, x_i), 0 <= i,j < 3M. Put k = i+j, l = 3M-j. The window 2M <= k < 3M, M < l <= 2M has i = k+l-3M in [1, 2M-1] and j in [M,2M): all triples (a_k, b_l', x_(k+l-3M)) are there. All rows, columns and hubs in the window are different. (In the full window 0 <= k,l < 3M the grid is NOT complete: k = 0, l = 1 would need i < 0.)

---
# Reader B517 (its own additions E1 to E3, which nobody has read, are cut)
STATE: DONE (00:15 PT). **No gap and no counterexample in any of the three. (1) CORRECT AFTER REPAIR (one constant, one missing sentence). (2) N3 and NK: CORRECT. (3) P2 with B1 to B3: CORRECT AFTER REPAIR (one constant).** Not (2C).
# Reader B517, second reader
Every step proved again by hand. One exact check (t.py, 100 s). Taken as given: P982 Theorem A, P983, P984, S1 of P985, P926. I re-derived the P983 count, 14(|P||Q||X|)^(1/2); I did not re-prove the others.

| Item | Verdict |
|---|---|
| (1) Q on K lines, a2 free, t = 1: C log n (K n + K^(1/2) n^(3/2)) | CORRECT AFTER REPAIR (R1, R2) |
| (2) N3: three straight groups, at most k + l + m - 3 | CORRECT |
| (2) NK: at most 2(K' n + K n) | CORRECT |
| (3) P2, ratio lemma and "Use", with B1, B2, B3 | CORRECT AFTER REPAIR (R3) |

## (1) Q on K lines
**Right as written.** Deleting vectors keeps members. On line i the sign depends on two numbers only, e.A_a + s_a c and e.D_x. Halving the sorted list puts each pair (a,x) in exactly one block, and there e or -e is uphill. Blocks of one level are disjoint in a and in x, so Cauchy-Schwarz gives n n_i^(1/2) per level. The sum over i is right. Since K <= n, the bound is simply C K^(1/2) n^(3/2) log n, so o(n^2) for K = o(n/log^2 n).
- **R1, constant.** P983 gives N + 10(|P||Q|N)^(1/2) with N <= 2|X|, so a block has at most 2|X'| + 14.2(|P'| n_i |X'|)^(1/2), not 10. The order does not change.
- **R2, dependent members.** "Move ties apart" keeps only members with independent vectors. If x = a + s_a b exactly, the member is an exact tie and may be lost. Repair: such an x lies inside the 2-dimensional face spanned by a and b, and a point is in the interior of only one face. So each x has at most one such member: add n to the bound.
- P983 moves Q off its line for general position. That is harmless, because strict (DIR') survives a small move.


**T6.** First false line: inside P983, "F_y <= L_(pqy) for all p, q" (no common heights). **T7.** The hypotheses hold there with K = 1: the slopes of b_j are (0,-2j,0), all on one line, and e = (0,0,1) gives -2 for every triple. So P983 itself is false one dimension up. Its first false line is already the arc count, "two graphs meet only on a line, so at most 2 zeros" (now a plane), before "a2 is between c1 and c2".

## (2) N3 and NK
- **Lemma 1, facets.** alpha and beta exist for each triple; pair(a) and pair(b) must be independent (B510's A1). Different members lie inside different edges of one polygon.
- **Lemma 2.** b(L) - b'(L) is linear in v only because the pairs are equal; the two chords cross. Correct.
- **Lemma 3.** Correct, also for the cyclic word; the bound 2n - 2 is reached for n = 2, 3, 4 (EXACT, all words up to length 8).
- **N3.** For N >= 3 the N neighbour pairs are pairs of different members, agree in at most one label, so 2N <= 2k + 2l + 2m - 6. For N <= 2 the bound is at least 3. Sizes >= 2 are needed, as stated. EXACT, 1934 random cases: never above the bound; reached for (2,2,2): 3 and (2,2,3): 4; largest found 5 of 6 for (3,3,3) and (2,3,4), 6 of 9 for (4,4,4).
- **NK.** "Directions" means rays (positive scaling only). For class sizes k, m >= 2 use 2k + 2m - 4; if one size is 1, at most the other size, and 2k + 2m - 2 covers all cases. Each member is counted in one pair of classes. Correct. Consequence as stated: order n^2 needs two groups with order n directions each.
- **T6.** First false line is Lemma 1, "l >= 0 on C": the triangles have no function L that is >= 0 on all vectors. For N3 the hypothesis fails too (two groups bend), and NK only says order m^2 there. **T7.** Lemma 1 stays true. First false line: "if C contains a line, at most 2 facets"; then "polygon, cyclic order". The example in R^6 is right: values (i-i')^2, (j-j')^2, (k+i+j)^2, all three groups straight.

## (3) Ratio lemma P2
- **B1** holds. In the limit "the line meets the closed box" survives; members with dependent vectors may die in the move, but they lie exactly on their line and are never exceptions.
- **B2** holds. With R* = min(R, n/(2K1)) the length is <= 4/R*, the diameter < 16/R* (factor 1/sin 15 degrees = 3.87 < 4), so w(16/R*) >= (g^2/4 - o(1))R*/16 and R <= R0 for n > 2 K1 R0. "w bounded" need not be assumed: w(s0) <= 1 for some s0, and pairs further apart than s0 add at most 1/s0.
- **B3** holds, with **R3:** the chart costs half, so eps must be delta c/24 in terms of the original share (delta c/12 is right only after renaming delta c). Otherwise the six exceptional sets could eat everything that is left.
- **Rest checked:** at most 2(M0+1) a's lost per direction and side, 8(M0+1) in all; b' different for different a, and different points in one chart; g n^2 hub pairs with g = c1^2/8; x0 with g n partners; at most 1 + log2 R0 classes [T/2,2T]; rescaling by T, then a plane map by 1/T, keeps Q tame and members. Order of constants: delta c, eps, M0, K1, c1, g, R0, T-class, c2, then n. No circle.
- **Scope:** Claim F for all t_x > 0 still rests on P982 A, S1 with its quoted theorems, and P926 for hubs with different t_x.
- **T6, T7.** P2 is a statement about near triples in the plane and has no false line of its own in T6. The first false line comes in its input P1, "Theorem A bounds each batch": no f, g in T6; in T7 "order Gamma by s" (Gamma is a surface).

