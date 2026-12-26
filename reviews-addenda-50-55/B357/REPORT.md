**Verdict: Corollary 11 CORRECT, given P926 and P922 as quoted. Theorem 9 CORRECT. Theorem 10 CORRECT AFTER REPAIR (rounding, and a short proof for one quoted form). Corollary 8 CORRECT AFTER REPAIR (one line).**
B357, second reader, 2026-12-25. Every step proved again by hand; no gap and no counterexample found. P926 and P922 not read.

## 1. Plane picture to Corollary 8
- **Picture: CORRECT AFTER REPAIR.** l = (-f(z), -g(z), z), and l(1,1,w) = -F. Two charts z3 = +-1; the better one keeps half. *R1:* small moves keep a strict face only if its three vectors are independent. They are dependent iff w = p+q, and then x has only this member. Drop these, at most |X|. Needed for general position, for ties in Theorem 9, and in Cor. 11.
- **Lemmas 1\*, 2\*, mirror: CORRECT** for affine hubs. The mirror needs only t_y > 0.
- **Lemma 3 under (DIR): CORRECT.** max F_x has eastward slope >= delta > 0, so Gamma is a graph over the height; at most 5 + 5 runs.
- **Theorem 6: CORRECT.** r arcs with "a before b" give (ab)^r, so r <= 5; 2(180)^(1/2) < 27.
- **Lemma A, Cor. 7: CORRECT.** A segment in common needs p+q-w_x parallel to w_x-w_y; small moves exclude it. 27 * 2^(1/2) < 39.
- **Cor. 8: CORRECT AFTER REPAIR.** The counts hold for a flat P, Q or X. *R2:* general moves destroy the flat group, so cut into boxes first and move inside each box ((DIR) is an open condition).

## 2. Theorem 9: CORRECT
- **One side.** The D_p >= K elements in (a_p-s, a_p) are the direct predecessors of p. Fewer than K/2 elements of B lie below p, so all of B is above a_p-s = d_x-b_q.
- **List.** Between d_x-th and b_q lie only b's from (b_q-s, b_q) and d's from (d_x, d_x+s): r < 4K. The two entries lie in different pieces at bounded distance (r = 0: a class of its own), so a+b-d > 0 in the whole box.
- **Sums.** O(1) boxes for each piece; Cauchy gives C n K^(1/2) for each block and class; C n/K blocks, C log K classes.
- **D_x.** Between th-b_q and a_p lie only a's from (a_p-s, a_p) and th-b' with b' from (b_q-s, b_q). For R <= K^(1/2), (p,q) fixes the member: C n R. For R > K^(1/2): C(n/R)K. Both are <= C n K^(1/2).
- The dyadic sum converges to C log L L^(-1/2). Sub-configurations keep members. For s < 0 use -e. Ties disappear after R1 and a small move.

## 3. Theorem 10
- **(2) CORRECT.** For one fixed corner and one block only the lowest and highest [zT]+1 partners fail. The 30 choices cost 90zn^2 = 0.45 c1 n^2, the ends O(T_5 n). *R3:* round the T_i up.
- **(3) CORRECT in all six cases** (p_l etc. ordered in the block I):
  - p moved: a(p_l)-s_l lies in [a(p_(l-L-1)), a(p_l)) and equals d(x_l)-b_q (q fixed, same order) or d_x-b(q_l) (x fixed, reversed).
  - q moved: the same with a, b exchanged and D_q.
  - x moved: d(x_l)+s_l lies in (d(x_l), d(x_(l+L+1))] and equals a(p_l)+b_q (q fixed) or a_p+b(q_l) (p fixed), same order.
  - Always >= zT-2L-5 >= zT/2 different partners on each side within |I| <= 2R_T(u), and s <= |I|.
- **(4) CORRECT.** R_(T3)(p_0) <= 2R_(T4)(q) <= 4R_(T5)(p or x); s <= 2R_(T1)(p) <= 4R_(T2)(q) <= 8r.
- **(5) CORRECT.** At most 42 values; the random choice keeps a share >= H^(-3), and H depends on c only.
- **(6) CORRECT, forms known.** Freiman-Ruzsa is applied to A1 u B1 (Pluennecke). Furstenberg-Katznelson is used for [M0]^2 in [N]^2; t < 0 gives the same set.
  - *R4, BSG with density on A1 x B1* (usual statements omit it). Let |S| >= cn^2, A0 = {deg >= cn/2}, d = c^3/256, U = N(b0) n A0 for random b0; a pair is bad if it has < dn common neighbours. The mean of |U|^2 - (c^2/8d)#bad is >= c^2n^2/8, so some |U| >= cn/3 has <= (8d/c^2)|U|^2 bad pairs. A1 = those a in U with <= (c/16)|U| bad partners, |A1| >= |U|/2. B1 = those b with >= (c/4)|A1| neighbours in A1, |B1| >= cn/4. Then a in A1 and b in B1 are joined by >= c'n^2 paths a b' a' b, and a+b = (a+b')-(a'+b')+(a'+b) gives |A1+B1| <= Cn.
  - *Hub.* The numbers are const+i·te and const+j·te with te not 0. The hub is x(sum-k), so it depends on i+j only. All p_i, all q_j, all x_(i+j) are different, and all M0^2 triples are members of the one family at the same time.

## 4. Corollary 11: CORRECT given P926
V = the 4M-1 grid vectors, l_m = the function of member m.
1. **Direction.** u = sum of V, so l_m(u) > 0 for all m; scale to 1. pi: R^5 -> R^5/u = R^4, and v = pi(v) + t(v)u in a fixed complement.
2. **Heights.** With H_m = -l_m on the complement: t(v) >= H_m(pi v), equality exactly at the corners of m. One t serves all members.
3. **Independence.** sum c_i pi(v_i) = 0 gives sum c_i v_i = bu; l_m gives b = 0, and R1 gives c = 0. Different vectors give different rays: in one member by independence, else v-kv' = bu (k > 0) with members at v and at v' gives b < 0 and b > 0.
4. **No crossing.** A common point y of m, m' has sum c_i t(v_i) = H_m(y) <= sum c'_j t(v'_j) and the reverse, so equality, and y lies in a common face. The family rule excludes common edges.
5. **No circle.** P922. Direct: m' behind m from o gives H_m'(o) >= H_m(o), strict outside common faces.
6. **Names.** b_i = p_i, c_k = q_(M-1-k), a_s = x_(s+M-1): (p_i, q_j, x_(i+j)) becomes a_(i-k) b_i c_k, P926's pattern on 4M-1 rays.

P926 holds for every choice of rays, so nothing about convex position is left to check. Hence o(n^2).

## 5. Consequences
- **Follows:** families in M3 (t_x = 1, any p, q, w, no flat group) have o(n^2) members. This rests on P926, which is computer-assisted.
- **Does not follow:** a rate or an exponent < 2; general t_x (Lemma A and the additive sign both fail); (2C), as no reduction to M3 is given; (LOW\*).
- **T6:** the P822 spheres have no common f and g. First line that fails: Lemma 1\*, "p'-p >= 0 at a and a'"; with it go Theorems 6 and 9, and also step 2 above. Their grids contain circles, which P926 allows.

## 6. Tests (floating point, secondary; t1.py, t2.py)
| test | size | result |
|---|---|---|
| Lemma 1\*, (DIR), affine hubs | 840,233 points, 9,817 configurations | 0 failures; control (b west): fails at all 737,814 |
| runs of a wall pair | same | at most 4 |
| Lemma A, t = 1 | same, about 70 % of them | 0 violations, bound reached |
| step (3), six cases | 1,028,913 | 0 failures |
| Theorem 9 block step | 50,400 | 0 failures |

Lemma 2\* was tested only through the runs. Curves were sampled at 6,001 heights, so very short cells can be missed. Steps (4) to (6) were checked by hand only.
