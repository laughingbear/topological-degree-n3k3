**Corollary 11: CORRECT, conditional on P926 and P922 as quoted in TASK.md (the missing passage R^5 -> R^4 is written out below). Theorem 9: CORRECT after a small repair (move first, then cut). Theorem 10: CORRECT (needs the edge form of BSG; short proof below). Corollary 8: CORRECT after a small repair (cut first, then move).**
Reader B356, cold, alone. I did not see P926 or P922. I tried to break each step and found no gap and no counterexample.

## 1. Plane picture, lemmas, Theorem 6, Lemma A, Cor. 7, 8
- **Picture: CORRECT.** A functional (alpha,beta,z) is >= 0 on all vectors and 0 at p,q,x iff alpha = -f(z), beta = -g(z), p and q attain the minima, F_x = 0 >= F_y. z = 0 is impossible. For independent corners z runs in an open cone of the plane z.(w-p-q) = 0, so for generic coordinates z_3 != 0 can be reached. Lost: members with w = p+q; such a hub has only this member, so at most |X|. Two charts: factor 2; grad p, a_p, b_q, d_x are the same in both.
- **Lemmas 1*, 2*, mirror: CORRECT.** c lies between a and a' on W, so p'-p >= 0 there; the strict sign comes from growth to the east. In 2*, H(a2) >= F_y(a2) = 0 against H < 0 at c1, c2. A horizontal W meets Gamma once, so nothing to show. Dividing by t_x keeps (DIR) and affine hubs.
- **Lemma 3 under (DIR): CORRECT.** Each horizontal line meets Gamma exactly once (F grows with slope bounded below). A word of 6 runs contains ababa and babab, so 5 + 5 = 10.
- **Theorem 6: CORRECT.** Arcs are disjoint intervals of Gamma, so r arcs that contain "a before b" give (ab)^r, r <= 5. Constant 2*sqrt(180) = 26.9.
- **Lemma A: CORRECT.** {F_x >= 0} is convex. A segment in common needs p+q-w_x proportional to w_x-w_y, which a small move excludes.
- **Cor. 7: CORRECT.** 2N <= 4|X|, 27*sqrt(2) < 39.
- **Cor. 8: CORRECT AFTER REPAIR.** A general small move would destroy the flat group. So choose the numbers without ties by moves inside the plane, cut into boxes, and only then move inside each box ((DIR) in a finite box is open). Sums: P or Q flat, 4|X| + C n^(3/2) for each step; X flat, stop at 2^I ~ n^(1/2), rest n^2/2^I.

## 2. Theorem 9: CORRECT AFTER REPAIR
- **Repair.** "No equalities a+b = d" fails for every e if some non-member triple has w = p+q. Drop members with dependent corners (<= n), move all vectors slightly (strict independent members survive), then choose e.
- **Block.** Fewer than k <= K/2+1 elements of B lie below p, but D_p >= K elements lie in (a_p-s, a_p), so th > a_p-s. Thus the whole block is on one side.
- **List.** Between d_x-th and b_q lie only b' in (b_q-s, b_q) and d' in (d_x, d_x+s) (uses th <= a_p): r < 4K.
- **Pieces.** Size max(1,[R/4]); the two numbers are in different pieces at bounded distance, also for R < 4 and r = 0. In a box a'+b'-d' >= th+b'-d' > 0.
- **Case D_x.** th < d_x+s; between lie only a' in (a_p-s, a_p) and b' in (b_q-s, b_q). R <= K^(1/2): pairs of pieces, C(n/R)R^2 = CnR. R > K^(1/2): C(n/R)*4k <= CnK^(1/2).
- **Sum.** C(n/K) blocks * C log K classes * CnK^(1/2) = C log K K^(-1/2) n^2; the dyadic sum converges to C log L L^(-1/2) n^2. Members stay strict members in a sub-configuration. K > n does not occur.

## 3. Theorem 10: CORRECT
- **(2)** For a fixed corner and a block at most 2zT+2 members fail. 6 choices * 5 values of T * 3z n^2 = 0.45 c1 n^2; the ends cost <= 6 T_5 n. So |M2| >= c1 n^2/3 for large n.
- **(3) all six cases.** D_p <= L gives a(p_(l-L-1)) <= a(p_l)-s_l < a(p_l); D_q the same; D_x <= L gives d(x_l) < d(x_l)+s_l <= d(x_(l+L+1)).

| moved -> other (fixed) | value | order | window |
|---|---|---|---|
| p -> x (q) | d = b_q + (a_l-s_l) | same | l >= L+2 |
| p -> q (x) | b = d_x - (a_l-s_l) | reversed | l >= L+2 |
| q -> x (p) | d = a_p + (b_l-s_l) | same | l >= L+2 |
| q -> p (x) | a = d_x - (b_l-s_l) | reversed | l >= L+2 |
| x -> p (q) | a = (d_l+s_l) - b_q | same | l <= N-L-1 |
| x -> q (p) | b = (d_l+s_l) - a_p | same | l <= N-L-1 |

  In each case the members with |l-h| >= L+2 are strictly on the right side, all values lie in an interval of length |I| <= 2R_T(u), and at least zT-2L-2 >= T_i of them are on each side. They are different, since two members never share two corners. s <= |I| comes from the L+1 neighbours of u in I. (Take T_i rounded up.)
- **(4)** Sum of deg^2 counts paths p_0 - q - p, so p_0 exists. R_(T_4)(q) >= r/2, R_(T_5)(p or x) >= r/4, s <= 2R_(T_1)(p) <= 4R_(T_2)(q) <= 8r. The count H = 2T_5 is right.
- **(5)** i(p)+i(q)-i(x) lies strictly between -2 and 41: at most 42 values (43 is safe). Independent choice in the cells keeps a member with probability >= H^(-3).
- **(6) BSG with edges** is not the usual textbook statement, but it follows quickly. Let alpha be the density of S. By the common-neighbour lemma there is A' = N(b_0), all degrees >= alpha|B|/2, in which most pairs have >= c n common neighbours. Let A1 in A' (|A1| >= 3/4|A'|) be the points well joined to all but a share alpha/8 of A', and B1 the b with >= alpha|A'|/4 neighbours in A'. Then e(A1,B1) >= alpha|A'||B|/8 >= c n^2, and each pair of A1 x B1 has >= c n^2 paths of length 3, so |A1+B1| <= Cn.
- **Freiman, Ruzsa.** |A1+A1||B1| <= |A1+B1|^2 (Ruzsa triangle), the same for B1. So U = A1 u B1 has |U+U| <= Cn and lies in ONE 2-proper progression of bounded rank and size <= Cn. This is known, and no translate is needed. The common step for A and B comes from this.
- **Furstenberg-Katznelson** for {0..M0-1}^2 in a dense subset of [N]^2, t >= 1: known form. The slice has density >= |S|/V^2 >= c6, and N >= V^(1/D) -> infinity.
- **Hub.** The step t in the box is a whole number tau != 0; a = a_0+i tau, b = b_0+j tau, so the cell number of the hub is a_0+b_0-k+(i+j)tau. It depends on i+j only and differs for different i+j. The p_i are different, so are the q_j. All M0^2 pairs lie in S, so all are members of M at the same time.

## 4. Corollary 11: CORRECT (conditional); the full passage
Suppose families with >= c n^2 members exist for arbitrarily large n. Drop dependent members, move slightly.
1. **Direction.** Let u = (1,-1,0). A member function has l_m(u) = alpha-beta, not 0 after a small move of v or of the vectors. At least half of the members have l_m(u) > 0, or at least half have l_m(-u) > 0. Keep that half, take u with that sign, and apply Theorem 10 with c/2 and M0 = M.
2. **Quotient.** R^5/u = R^4 by (s,t,z) -> (s+t,z): the images are (1,p), (1,q), (2,w), that is **the points p, q, w/2 of R^3**. So the version of P926 for points is enough. (For the version with rays of R^4, u = sum of all vectors works without halving, but then the rays need not lie in a half-space.)
3. **Independence.** If x1 v_p + x2 v_q + x3 v_x = lambda u, apply l_m: lambda l_m(u) = 0, so lambda = 0, and then all x_i = 0. The triangles are real.
4. **Heights.** Scale l_m(u) = 1 and write v = (v', h(v)), l_m(v) = h(v)+lambda_m(v'). Then h(v) >= -lambda_m(v') for all vectors, with equality exactly at the corners of m: common heights. If y lies in two of the cones, the cheapest way to write y from the v' uses only corners of both, so the cones meet in a common face only. Hence there is no crossing, and different vectors have different rays.
5. **P922:** no three members overlap in a circle. The family rule gives no common edge.
6. **Names.** b_i = p_i, c_k = q_(M-1-k), a_(i-k) = x_(i+M-1-k). The index i-k runs over 2M-1 values; 4M-1 points in all. This is the grid that P926 excludes. Contradiction.

## 5. Consequences
- **Follows:** M3 has o(n^2) members for all finite P, Q, X, flat or not. No useful rate: Furstenberg-Katznelson and the M of P926 give none here.
- **Does not follow:** any power n^(2-delta), n^(3/2) for M3, anything on (2C), (LOW*), 1/8, or hubs with t_x not constant (Lemma A and Theorem 9 both use t_x = 1).
- **T6 (P822):** first line that fails: "p'-p >= 0 at a and a', F_y(b) <= 0" (Lemma 1*). There a, a', b are seen by different functions, so there is no common f and no Gamma. Then Cor. 7 and Theorem 9 have no basis. Theorem 10's conclusion (a grid) is true there anyway; the contradiction in Cor. 11 fails a second time, because P922 needs common heights. No conflict.

## 6. Tests (test.py, floating numbers, seed 1; all finished)
- 14,282 random and tangent configurations with 3 to 7 members in each group under (DIR): Lemma 1* at 35,487 points, 0 failures (largest value -1.7e-6). 83,942 wall pairs, at most 4 runs. So five runs never occurred, and Lemma 2* was only tested in that weak sense. Arcs <= 2|X|-1 always, and equality occurs.
- Theorem 9, block step (blocks of P and of X): 13,271 cases, 0 failures, largest distance of pieces 8.
- Transfer, all six cases, in the sharp form ">= k-2L-2 on each side within |I|": 9,132 cases on artificial additive data, 0 failures.
- The curve was sampled at 3,000 heights, so very short arcs can be missed. The asymptotic steps (2), (4) to (6) were checked by hand only.

## 7. Wording to repair
Order "move, then choose e" (Theorem 9) and "cut, then move" (Cor. 8); the edge form of BSG with its proof; T_i rounded up; the passage of section 4 in place of the three-line "Reason". The remark "arbitrary points in convex position" is not needed: P926 for arbitrary points of R^3 is what is used.
