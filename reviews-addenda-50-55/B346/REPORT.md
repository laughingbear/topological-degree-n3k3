# B346, cold reader: THEOREM-F2.md and PROOFS-helper7.md (2026-12-25)

| Statement | Verdict |
|---|---|
| Theorem F'' , both forms | CORRECT AFTER REPAIR (R1: undefined "general position"; the bounds stand unchanged) |
| "What L is" | CORRECT (same convention as R1) |
| Consequence (a) | CORRECT |
| Consequence (b) | CORRECT AFTER REPAIR (R2, one hypothesis to state) |
| Consequence (c) | CORRECT AFTER REPAIR (R3, one missing reason) |
| Helper 7, Theorem 1 | CORRECT |
| Helper 7, Theorem 2 and its consequence | CORRECT AFTER REPAIR (R4: one sentence is false; the bound stands with the same constants) |
| Helper 7, Theorem 3 | CORRECT (even 3n - 1) |
| Theorem 1 + F'': order sharp for one level at each x, in R^5, general position | YES (section 3) |

Derived again: every step of all the above. Not checked: "contains Theorem F' (R55, P688)". I had no access to those pages.

## 1. Theorem F''
**Confirmed.** On E the normal of {y(z) >= 0} is the image z* of z in R^5/W, whatever rho is. A corner y determines its zero set, so different faces of T with one rho give different corners. The reason is the definition of a face (y > 0 elsewhere), not "general position". Open normal cones of different corners are disjoint, also for unbounded Pi. The pair is counted once: the cone is shorter than a half-turn, so the positive sense fixes which vector is first; mr pairs, no extra factor 2. In the A, B form the vector of A can be first or last, hence 2r|A|. Rounding r up gives exactly the stated constants. The proof works for every choice of witnesses, so also for the least L.

**R1.** X has many vectors in W, so "general position" must be defined. If it means "any 5 vectors, at most 3 of them from X, are independent" and |X| >= 3, then W + z + z' = R^5 and z*, z'* are neither parallel nor opposite. If |X| <= 2, W is not fixed by X and z*, z'* can be parallel or opposite. Shortest repair: assume W + z + z' = R^5 for all z, z' in Z.
*Better repair: no such assumption is needed, only "no vector of Z in W".* Order Z cyclically by the direction of z*, ties in one fixed order. Reach := number of labels strictly between z and z'.
- Not parallel: the closed normal cones of different corners share at most an end direction u. Then both corners end one edge e. Only one label is tight on e (a third tight vector is not allowed at a face), so the two arcs stop at the same label and share no label.
- Same direction: the witness lies on an edge e where exactly z, z' are tight. No other face of T at this rho ends on e, and no other arc contains u. Count the labels between z and z' inside the tie.
- Opposite: Pi lies in one line on which z and z' are both 0 everywhere, so this is the only face of T at this rho. Take either side.

So the reaches at one rho still add up to at most m, and at most r pairs have a given first vector and reach <= r - 1. The rest is unchanged. The same works for B-reach.
"No vector of Z in W" is needed for the proof as written (z* = 0 otherwise). Vectors of W used by no face as z may be put into X or left out.

**What L is.** The restriction to W is one-to-one on the witnesses of a face when W + z + z' = R^5, so they give an open interval (in the parallel case it can be one point). Different x never share a rho. Piercing number = largest number of pairwise disjoint intervals, points included.

**R2 for (b).** State: no vector of Z lies in any W_i. Give each x to one W_i and apply the counting to X_i, Z. Then Kmr + m(sum L_i)/r gives the stated bound.

**R3 for (c).** F'' gives sum L_x >= c n^2. To get "order n vectors x" one also needs L_x = O(n). This holds because the faces at x are edges of a planar graph (the link of x), so at most 3n of them. (Or: no two members of T share {x, z}.) The text does not say this.

## 2. Helper 7
**Theorem 1.** All identities confirmed: p_l - p_i = (l-i)(l-i-2ej)/(2l), q_j(v_ij) = -t_ij^2, hub value -(T-t)^2, lam_r(V_r' - V_r) = (r'-r)^2, and the values 1/(2i), 2j-1 of c.d. The copies do not disturb each other for large R. No (p,q), (p,x), (q,x) repeats. In all copies f = t_ij at hub x_ij: one level. For "all n", unused p's and q's with very large constants fill up the sizes.

**R4, Theorem 2.** False sentence: "as (ii) is excluded, Pi has inner points". Example: p = s, q = -2s, hubs (t,h) = (1,0) and (1/4,1), point s = 0. F_x = -s has gradient not 0, F_x' = -1 < 0, so (p,q,x) is a member, not of type (i) or (ii); yet {f >= 0, g >= 0} is the line s = 0. (ii) excludes only grad p = -t_x grad q, not other opposite gradients.
*Repair.* If grad p, grad q are opposite, Pi is a line near v, so by convexity Pi lies in the line {p = alpha} = {q = beta}. A second member (p',q',x) at this level has its point v' on this line, so p(v') = alpha = p'(v'), and likewise q(v') = q'(v'). As v' is strictly inside its cells, p = p' and q = q'. So this member is alone at its level. Take either half-turn as its arc: every label is counted at most once there, and the claim "at most two" and 4n/G hold.

The rest is right: 3n left out; equal directions (arc of one direction, labels inside the tie); at most two arcs for each direction; at most 2G partners for each p; total 5n + 4 sqrt(2) n sqrt(K). In the consequence, K_x <= n because (p,x) is used once.

**Theorem 3.** Confirmed. {phi in the inside of I_x} is at most two intervals; the overlap is around an inner point; at most n + 2n - 1 pairs (p,x). Concavity of g is not used.

## 3. Is F'' with one level for each x sharp in order? YES
With a's and k copies: |X| = a^2, m = 2ka, |T| = ka^2, L = a^2. F'' gives 2m a + m = 4ka^2 + 2ka = (4 + 2/a)|T|. So 2m|X|^(1/2) + m is sharp up to the factor 4 + 2/a for all these sizes, not only for k = a. (This says nothing about larger L.)

*Passage to R^5* (the text does not write it out; proof): p -> (1,0,p), q -> (0,1,q), x -> (1,t,0,0,h). A member at eta gives y = (-f, -g, eta, 1): 0 on its three vectors, on the others p' - f > 0, q' - g > 0, -F_x' > 0. The function y1 + y2 is positive on all vectors, so they lie in an open half-space. X lies in W = {coordinates 3, 4 = 0}, no p or q does, and y|W = (-f, -g, 1) depends only on the level.
*Small move.* The hubs are proportional to (2T, 1, T^2), so any three are already independent; they may stay, or move inside W. The images of p_i, q_j in R^5/W are independent (their determinant is a nonzero multiple of e^2 j/i). So for fixed y|W = rho_x the equations y(p) = y(q) = 0 have exactly one solution, which changes continuously. The strict inequalities survive a small move of all p, q in R^5, and ALL faces at x keep the SAME rho_x, so L stays a^2. A generic such move gives general position in the sense of R1. The converse part of the (PP) reduction is not needed.

## 4. Exact programs (own, fractions; own.py, ties.py, own.out; the author's program was not opened)
- Theorem 1 for (a,k) = (1,1), (2,2), (3,3), (4,4), also (2,1), (3,1), (1,4), (2,7): all k a^2 members hold, no pair repeats. After a random small move in R^5 all survive with one common restriction for each x. Full test of general position (R1) for (1,1), (2,2), (2,1): yes.
- F'' on 159 random configurations in R^5 (m = 4 to 13, |X| = 3 to 9; lifted points around a line, (PP) form, random; 2 of them had no face of the type) and on the moved families (2,2), (3,3), (2,1), (3,1) with all their faces: least L by piercing for up to five choices of T each, every common witness built, disjoint cones and reach sum <= m tested, bound tested. No failure; largest |T|/bound = 0.426. Only the first form was tested on these.
- R1 and R4: 20000 random planes with many equal and opposite directions (2770 faces with equal, 931 with opposite directions): in every case each label is counted at most once, and an opposite pair is alone at its level.
