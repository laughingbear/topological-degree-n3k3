# One group in a 2-plane, the other two groups free: only o(n²) triangles (proof of Theorem 54.30)

> **What this is.** The full proof of Theorem 54.30 of [Addendum 54](README.md), copied from our working page in the wording of the page that B552 read, with the small repairs of wording that B551 and B552 asked for; B551 read a draft of the same proof. Work by Claude (Anthropic); both readers were Claude; no human has checked it; it is not checked in Lean. Names such as P944, P1030, P961, P822 and numbers in square brackets are names of our working pages and readers.

**Theorem 1 (= Theorem 54.30).** For every eps > 0 there is n0: let S be a convex shape in 4-space with n >= n0 corners and E a 2-plane. A family of triangular faces of S, no two with a common edge, each with at least one corner in E, has fewer than eps n^2 members. The same for boundedly many 2-planes (add up).

**Theorem 2 (only crossings and circles of three).** Rays of R^4, hubs (0,0,1,tau) on one line, all other corners anywhere off the hub line, at most n rays; the three rays of each triangle independent. A family of triangles (hub; p, q), no two sharing two corners, no two with different hubs crossing, no three with different hubs forming a circle, has o(n^2) members.

**What does not follow.** Nothing for the case with no flat group, or with groups that are only nearly flat, or for a growing number of planes; no useful rate (the size n0 is a tower of twos whose height is a power of 1/eps). The two-groups statement (2C) of Addendum 50 is stated for vectors of which any five are independent; there a group of four or more vectors is never exactly flat. So this is the flat case without that condition, and not a part of (2C) word for word. The triangle statement and the constant 1/8 stay open.

**Words.** Two triangles do not cross: a linear d on R^4 is < 0 on the corners of the earlier one only, > 0 on those of the later one only, 0 on a shared corner. No circle for 1, 2, 3 in order of time: d12 + d23 = d13 possible.

# Proof
## Step 0. Translation (Theorem 2 gives Theorem 1)
Point c -> vector (1,c) in R^5; W = 3-dimensional subspace of E; X = corners in W. For each member t choose a linear y_t, 0 at its three corners, > 0 at all other corners.
(i) Members with two or more corners in W: such two corners are neighbours on the border of the polygon conv X (y_t >= 0 on X, zero only there); each pair is used once: at most |X| + 1 members.
(ii) Now exactly one corner x of the member lies in W. If conv X is a segment or a point there are at most 2 hubs, so at most n members. Otherwise let x0 x1 be an edge of the polygon conv X, v = x0 + s x1, s > 0 general. y_t(v) > 0, since y_t vanishes at one corner of X only; scale to y_t(v) = 1. Drop the hubs x0, x1 (at most n members). In W/v all other hubs lie in one open half-plane and, for general s, have different directions; after scaling they are (0,0,1,tau).
(iii) (v is not in the span of a member, since y_t(v) > 0; so its three images are independent.) d_st = y_s - y_t is 0 at v, so linear on R^5/v = R^4, with the signs asked for; and d_st + d_tu = d_su. So no two members cross and no three form a circle.

## Step 1. Directions
u_c = image of c in R^4 / (hub plane) = R^2, not 0. By a small move of the corners off the hub line no two directions are equal or opposite, still no crossing and no circle (Appendix A, Lemma 1). Colour the corners with two colours, keep the members with one corner p in P, one q in Q (at least half for a good colouring). By Lemma 2 there (Appendix A) a share c(eps) of n^2 members remains with all directions in one open half-plane and all p on one side of all q.

## Step 2. The table
**Theorem A** (Appendix A), K = 3: there are p1,p2,p3, q1,q2,q3 with all nine pairs in members, nine different times t_ij, and in every gap (before the first time, between neighbours, after the last) every one of the six corners has a hub. (Hubs of a corner = hubs of the members of the family that contain it.) (The groups left after step 1 are filled up to n elements by corners without members.) Number them so that the directions come in the order p1, p2, p3, q3, q2, q1.

## Step 3. Pairs
For corners a, b, r with u_r = lam u_a + mu u_b, lam, mu > 0 let Phi_{ab;r}(tau) = lam a_a + mu a_b - a_r, a_c(tau) = tau c3 - c4. Lemma R2 (P1030): (t;p,q) a member, r between p and q with a hub before t and a hub after t: Phi_{pq;r} is increasing, < 0 at every hub of r before t, > 0 at every hub of r after t.
*Proof.* A linear d that separates two members with hubs t1 < t2 is d(c) = x(W.u_c - a_c(tau)) with x > 0, t1 < tau < t2. Let h > t be a hub of r, of a member that does not cross (t;p,q): at that tau W.u_p <= a_p, W.u_q <= a_q, W.u_r > a_r (r is not a corner of (t;p,q)), so Phi(tau) > 0 for some tau in (t,h). For h < t all signs turn: Phi(tau) < 0 for some tau in (h,t). With hubs on both sides the affine function Phi increases, and its zero lies between any earlier and any later hub of r. QED
Take i < i', j < j', p = p_i, p' = p_i', q = q_j, q' = q_j', e = t(p,q), A = t(p',q), B = t(p,q'), O = t(p',q').
u_p' = al u_p + be u_q', u_q' = si u_p' + rh u_q, all > 0, and (1 - be si) u_p' = al u_p + be rh u_q, so be si < 1.
P = Phi_{pq;p'}, Q = Phi_{pq;q'}, F1 = Phi_{pq';p'}, F2 = Phi_{p'q;q'}. Then **F1 = P - be Q, F2 = Q - si P** (move W so that a_p = a_q = 0; then a_p' = -P, a_q' = -Q).
**(*)** If F1 < 0 and F2 < 0 at some time, then P < 0 and Q < 0 there: P < be Q < be si P. The same with > .
**Lemma N.** A and B lie on opposite sides of e.
*Proof.* Suppose e < A and e < B. Let g be a hub of p' and h a hub of q', both in the gap just after e. All four functions are increasing (R2; hubs of p' around e and B, of q' around e and A). F1(g) < 0, F2(h) < 0, P(g) > 0, Q(h) > 0. At s = min(g,h) F1, F2 < 0 and P > 0 or Q > 0, against (*). If A, B < e reverse the time.

## Step 4. Circles
**Lemma V'' .** O does not lie strictly between A and B. (O is not e, all times are different.)
*Proof.* By Lemma N e lies between A and B. If O does too, one of the orders A < O < e < B, B < O < e < A, A < e < O < B, B < e < O < A holds. Let a (or h) be a hub of p' (or q') in the gap next to e on the side away from O, as Lemmas V, W, V', W' ask (V: a in H_p' in (e,B); W: a in H_p' in (B,e); V': h in H_q' in (A,e); W': h in H_q' in (e,A)). These lemmas hold with free corners (Appendix B): three members form a circle. Contradiction.

## Step 5. No 3 x 3 table
By Lemma N each cell (i,j), i, j <= 2, has a sign: "-" if t_i'j < t_ij < t_ij' for ALL i' > i and j' > j, "+" if t_ij' < t_ij < t_i'j for all. (One j' fixes the side for all i', and the other way round.) Reversing time turns all signs. Let (1,1) be "-": t21, t31 < t11 < t12, t13.
- (2,1) and (1,2) both "-": t22 > t21 and t22 < t12: t22 lies between A = t21 and B = t12, against step 4.
- Otherwise we may take (2,1) "+" (if (1,2) is "+": exchange rows and columns and reverse the time). So t22, t23 < t21 < t31. (1,2) is not "+": that would give t22 > t12 > t11 > t21 > t22. So (1,2) is "-": t22, t32 < t12 < t13.
 Rows 1,3, columns 1,2: t32 is not between t31 and t12, and t32 < t12, so t32 < t31. Rows 2,3, columns 1,2: A = t31, B = t22, so t32 < t22. So (2,2) is "-": t22 < t23. Rows 1,2, columns 2,3: A = t22, B = t13, t23 > t22, so t23 > t13. But t23 < t21 < t11 < t13. Contradiction. QED
(All 9! orders checked: none satisfies Lemma N and step 4.) So the rows M of P944 are not needed at all, also not in P944.
**A shorter proof of step 5 (prover, found without seeing this page).** s_ij = "-" or "+" as above, i, j <= 2. By step 4: rows 1,2 with columns 1,3 and with 2,3: t23 lies on the same side of t21 and of t22, so s21 = s22. Rows 1,3 and 2,3 with columns 1,2: t32 lies on the same side of t12 and of t22, so s12 = s22. Rows 1,2 with columns 1,2: s12 = -s21. Contradiction. (t33 is not used.)


---
# Appendix A. Directions and Theorem A (helper "limit"; read by B551 and by the prover: no error)
**Lemma 1 (general position costs nothing).** Let a finite family (hubs on the line, corners anywhere) have no crossing and no circle of three. Then all corners off the hub group can be moved, as little as one likes, so that no u_c is 0, no two directions are equal or opposite, and there is still no crossing and no circle.
*Proof.* Pairs: d is strictly negative / positive on the corners that are not shared, and zero on at most one shared corner c. After the move to c' take d' = d - d(c')l, where l is linear, l(c') = 1; d' is near d, so the strict signs stay. Triples: (D12, D23) satisfies strict inequalities and at most three equations D12(c12) = 0, D23(c23) = 0, (D12+D23)(c13) = 0. If two of the shared corners are the same corner c, all three members contain c, all are c (two members share at most one corner), and two of the equations imply the third. Otherwise the functionals (c12,0), (0,c23), (c13,c13) on R^4 x R^4 are independent: a dependence would make c13 a multiple of c12 (or c13 = 0), but both are corners of one triangle. A solvable system of independent equations stays solvable nearby, with a solution nearby. Finitely many conditions, so one small move serves all. QED
(Same for common heights: keep the heights; the linear function through the three independent corners of a member moves a little. Corners with u_c = 0 and equal directions are therefore no extra case. This is done for each finite family before any limit.)

**Lemma 2 (half-plane and sides).** Directions as after Lemma 1, |G| >= eps n^2, eps <= 1, n >= 4/eps. There are P1 in P, Q1 in Q with at least (eps^3/648) n^2 pairs of G in P1 x Q1, all directions of P1 and Q1 in one open half-plane, and all of P1 on one side of all of Q1.
*Proof.* Write each direction as sigma*(cos a, sin a), sigma = +-1, a in [0,pi). The 2n angles are different. Cut [0,pi) into M = ceil(8/eps) successive intervals S_1..S_M = [alpha_k, alpha_{k+1}) with at most ceil(2n/M) corners each. Pairs with both corners in the same class k: at most sum |P_k||Q_k| <= ceil(2n/M)*n <= (eps/4)n^2 + n <= (eps/2)n^2. The other pairs of G, at least (eps/2)n^2, fall into 4M(M-1) boxes (class and sign of p, class and sign of q); one box has at least eps n^2/(8M^2) >= eps^3 n^2/648 (M <= 9/eps). Claim: every box with classes i < j is good. Equal signs: all angles in [0,pi), S_i before S_j. Opposite signs: turn S_j by -pi; angles in [alpha_j - pi, 0) and [0, alpha_{i+1}), alpha_{i+1} <= alpha_j: total width < pi, S_j - pi before S_i. Finitely many directions within an angle < pi lie in an open half-plane. QED

**Theorem A.** F: finite sets P, Q, T with |P|=|Q|=|T|=n, T ordered, G a subset of P x Q, t: G -> T injective on every row and column; H_p = {t(p,q)}, H_q likewise. For all eps > 0, K, m there is n0 such that for n >= n0 and |G| >= eps n^2 there are different p_1..p_K, q_1..q_K with (1) all K^2 pairs in G; (2) the K^2 times different; (3) in every gap (before the first time, between two neighbouring times, after the last) there are m disjoint intervals of T, one after the other, and each of the 2K corners has a hub in each of them.
*Proof.* Fill up to |P|=|Q|=|T|=N=2^k (n <= N < 2n; eps becomes eps/4, still called eps). Put beta = eps^(K^2), kappa = beta/(24K^2), s = ceil(4K^3 m/(kappa^2 beta)).
**Scales.** delta_0 = 1, delta_{i+1} = the largest power of 1/2 with
 delta_{i+1} <= delta_i beta/(16 m K^2) and delta_{i+1} <= beta/(2K^4(2m+1)) * (1+1/kappa)^(-1/delta_i).
Let N >= 1/delta_s. Level i: T is cut into intervals of delta_i N successive hubs. f_i(p,I) = |H_p ∩ I|/|I|, g_i(q,I) = |H_q ∩ I|/|I|.
**Energy.** E_i = mean over p and over I of level i of f_i^2, plus the same for g. By Pythagoras E_{i+1} - E_i = mean over (p,J) of (f_{i+1}(p,J) - f_i(p,I))^2 + the same for g, J in I. As E_i <= 2, some i < s has E_{i+1} - E_i <= 2/s. **Fix this i.** I, J now always mean levels i, i+1; R = delta_i/delta_{i+1}.
**Cells.** p ~ p° if floor(f_i(p,I)/kappa) = floor(f_i(p°,I)/kappa) for all I. At most (1+1/kappa)^(1/delta_i) cells; in one cell |f_i(p,I) - f_i(p°,I)| < kappa. The same for Q.
**Sampling.** Cells C, D with probability |C|/N, |D|/N, then p_1..p_K in C, q_1..q_K in D, uniform, independent. Then:
- all pairs in G: probability >= the mean over (C,D) of d(C,D)^(K^2) >= beta (d = density of G in C x D; Hoelder twice, then Jensen).
- (a) for a fixed (i,j): t_ij in I with f_i(p_i,I) < 3kappa: the members with this property are at most sum_p sum_I 3kappa|I| = 3kappa N^2, and (p_i,q_j) is uniform in P x Q. Together with g: <= 6kappa.
- (b) t_ij lies in one of the first m or last m intervals J of its I: <= 2m/R (each row has at most |J| members in J).
- (c) not (a), (b), t_ij in J, and one of the 2m intervals J' (the m before J, the m after J; all in the same I) contains no hub of p_r. If r != i: f_i(p_r,I) > 2kappa by the cell; if r = i: f_i >= 3kappa. So f_{i+1} - f_i at (p_r,J') is below -2kappa. Given p_i and p_r, q_j is uniform in Q (D is random and independent of the p's), so t_ij in J has probability <= delta_{i+1}. Sum over J, for one shift J -> J': probability <= mean over (p_r,J') of 1[|f_{i+1}-f_i| >= 2kappa] <= (energy gain of the f's)/(4kappa^2). All corners and shifts: <= 2mK * (2/s)/(4kappa^2) = mK/(kappa^2 s).
- (d) two different pairs with times in intervals J, J'' whose numbers differ by at most m: say the pairs differ in q_l (otherwise in the p's, mirror). With all else fixed q_l is uniform in D and t(p_k,.) is injective: <= (2m+1) delta_{i+1} N/|D|; mean over D: <= (2m+1) delta_{i+1} * (number of cells). At most K^4/2 pairs of pairs.
**Sum.** 6kappa K^2 = beta/4; (b) K^2*2m/R <= beta/8; (c) K^3 m/(kappa^2 s) <= beta/4; (d) (K^4/2)(2m+1) delta_{i+1}(1+1/kappa)^(1/delta_i) <= beta/4. Total <= 7beta/8 < beta. So some sample has all pairs in G and none of (a) to (d).
**End.** By (d) different pairs have different times (and so the p's are different: p_i = p_k would give t_ij = t_kj; same for the q's), and between two neighbouring times lie at least m whole intervals J, namely the m after the first one; by (c) each of them contains hubs of all 2K corners. By (b) the m intervals before the first time and the m after the last exist, and (c) holds for them. **Theorem A again, n0 = 1/delta_s.** QED


---
# Appendix B. Lemmas V, W, V', W' with free corners (solver; the coordinator had the same proof in writing before; read by B551 and the prover)
### 1. Set-up
Hub A_t = (0,0,1,t). For a corner c: u_c = (c1,c2), a_c(t) = t c3 - c4. For linear d = (zeta,eta,-chi,x): d(A_t) = x t - chi. If d separates two triangles with hubs t1 < t2 (negative on the earlier, positive on the later), then x > 0, d vanishes on the hub line at tau = chi/x with t1 < tau < t2, and
 d(c) = zeta c1 + eta c2 - x a_c(tau).
Because of the order of the directions there are alpha, beta, sigma, rho > 0 with
 u_p' = alpha u_p + beta u_q',  u_q' = sigma u_p' + rho u_q.   (*)
Inserting: (1 - beta sigma) u_p' = alpha u_p + beta rho u_q; all u's lie in one open half-plane, so kappa := 1 - beta sigma > 0 (not the kappa of Appendix A).
Three affine functions of ONE variable t:
 F = sigma a_p' + rho a_q - a_q',  G = alpha a_p + beta a_q' - a_p',  H = alpha a_p + beta rho a_q - kappa a_p'.
Identities for every d with zero tau (sympy, `check_proof.py`):
 (I0) H = G + beta F
 (I1) sigma d(p') + rho d(q) - d(q') = -x F(tau)
 (I2) alpha d(p) + beta d(q') - d(p') = -x G(tau)
 (I3) alpha d(p) + beta rho d(q) - kappa d(p') = -x H(tau)
and for S(d) := beta d(q') - d(p'), which is linear in d,
 (I4) sigma S = -kappa d(q') + rho d(q) + x F(tau),  (I5) S = -alpha d(p) - x G(tau).

### 2. Proof of V (A < O < e < a < B; triangles (A;p',q), (O;p',q'), (e;p,q), (a;p',q*), (B;p,q'))
Suppose (O), (e), (a) form no circle: there are d12 (O to e), d23 (e to a), d13 = d12 + d23 (O to a). Let t1, t2 be the zeros of d12, d23 on the hub line: O < t1 < e < t2 < a.
1. Pair (A,O), shared corner p': d(p') = 0, d(q) < 0 < d(q'). By (I1) F(s1) > 0 at some s1 with A < s1 < O.
2. Pair (a,B), no shared corner: d(p') < 0, d(p) > 0, d(q') > 0. By (I2) G(s2) < 0 at some s2 with a < s2 < B.
3. d12: p', q' negative, p, q positive. By (I3) H(t1) < 0.
4. d23: p, q negative, p' positive. By (I3) H(t2) > 0. So s1 < t1 < t2 < s2, H increases.
5. F(t1) > 0: otherwise F falls (F(s1) > 0 >= F(t1)), so F(t2) < 0, so G(t2) = H(t2) - beta F(t2) > 0; with G(s2) < 0, G falls too; then H = G + beta F falls, against 4. Hence G(t1) = H(t1) - beta F(t1) < 0, and with G(s2) < 0 also G(t2) < 0.
6. S(d12) > 0 by (I4): d(q') < 0, d(q) > 0, F(t1) > 0.
7. S(d23) > 0 by (I5): d(p) < 0, G(t2) < 0.
8. d13: p' is shared, d(p') = 0; q' belongs to the earlier triangle only, d(q') < 0. So S(d13) = beta d(q') < 0.
But S(d13) = S(d12) + S(d23) > 0. Contradiction. QED

### 3. W, V', W'
Two symmetries of the free setting: R: (c1,c2,c3,c4) -> (c1,c2,c3,-c4) sends the hub at time t to the hub at time -t and d to d composed with R, up to sign; it reverses all orders in time and keeps crossings and circles. M: (c1,...) -> (-c1,...) with the names p<->q, p'<->q' exchanged; then A and B exchange names, and the order p, p', q', q of the directions is kept.
| lemma | order | from V by | two extra pairs used |
|---|---|---|---|
| V | A < O < e < a < B | - | (A,O), (a,B) |
| W | B < a < e < O < A | R | (A,O), (a,B) |
| W' | B < O < e < h < A | M | (B,O), (h,A) |
| V' | A < h < e < O < B | R and M | (B,O), (h,A) |
(In (PP), P944, R does not preserve the position, because all times are > 0 and the signs are fixed; there W was a separate lemma.) QED


---
# Checks
| what | result |
|---|---|
| step 5, all 362,880 orders of nine times (three separate programs) | 684 satisfy Lemma N, 0 satisfy N and step 4; each kind of rule is needed |
| Lemma N, V, W, V', W' with all numbers unknown (z3, three separate set-ups; V also step by step with cvc5) | impossible; possible as soon as one ingredient is left out |
| real convex shapes, whole chain (B551): 4,047 random shapes, 339,603 members, 1,059,826 pairs | all signs right; 156 triples with all hubs that R2 needs: none against Lemma N; 10,180 cases with O between A and B: none has the hub of step 4 |
| the same by B552, own programs: V, W, V', W' decided one by one with everything unknown; Lemma N in both directions; 732 real shapes with a flat group (plane cutting or only touching, facets that are not tetrahedra) | impossible, each; controls with one hypothesis dropped are possible; shapes: no failure (search) |
| translation (B550): 16 shapes, a2 and b1 both varying, 646 faces, 11,138 pairs | 0 failures |
| tables without the extra hubs | exist, with common heights: so the hubs of Theorem A are really needed, and no bare small table is forbidden |
"Not found" in these runs proves nothing; the proof is what counts. Theorem A itself was checked by derivation and by exact tests of its estimates on toy families (140 of 140).

# Test T7 (5-space), line by line
| step | in 5-space |
|---|---|
| 0 translation | stays true |
| **1 directions: R^4/(hub plane) = R^2** | **FIRST FALSE LINE: it is R^3.** Three directions are independent, no corner lies "between" two others |
| 2 Theorem A, Lemma 1 | stay true (orders only) |
| 3 Lemma N, 4 V and W | have nothing to act on; false there (exact examples with common heights) |
| 5 no 3 x 3 table | stays true as a statement on orders |
Checked by numbers on P961 (III): the 3 x 3 table with a hub in every gap IS there; in all 72 ways of naming, Lemma N fails in 68 and step 4 in the other 4; all determinants of three directions are not 0.
