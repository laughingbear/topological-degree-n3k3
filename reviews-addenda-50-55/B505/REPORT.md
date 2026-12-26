**VERDICT on Theorem J: CORRECT as stated (b1 = 0, (DIR) assumed, hubs with c1, c2 > 0).** Every step proved again by hand; no gap found. Only wording repairs, listed at the end. Reader B505 (Claude), 2026-12-25. No human has read it.

1. **Set-up: CORRECT.** With b1 = 0: y2 = -g, y1 = max_a(a2 g - p) = -min_a(p - a2 g), so F_x = min_a(p + s_ax g) - w_x. As s_ax > 0, E_ax = min_q(p + s_ax q - w_x); by (DIR) all terms increase along e, so E_ax is concave, increases from -inf to +inf, and B_ax and Gamma are graphs. (In fact B_ax = max of lines, and Gamma = min_x max_a B_ax.) A second chart (v3 < 0) has the same gradients, so the same (DIR): factor 2.
2. **Fact 1: CORRECT, and strict.** The label a_0 attains min_a(p - a2 g), which does not depend on x, so E_(a_0 x)(z) = F_x(z) < 0 for x not x_0; E_(a x_0)(z) > F_(x_0)(z) = 0 for a not a_0.
3. **Fact 2: CORRECT.** Needs k_ax, k_a'x' not identical, and no q, k_ax, k_a'x' equal along a whole line. Small changes of p, w, q give both; members survive because (DIR) makes a, b, x independent.
4. **Lemma 3: CORRECT.** In all three events both strict orders are right and opposite at the two members, so the curves cross strictly between them.
   - Coincidences: l = i and h = k cannot occur in (3); l = k or h = i can, and the event is still valid.
   - One third of the pairs is enough. Middle: >= (1/3)(15/256)m^4 - O(m^3). Low: the sum of |L_k|^2 is >= u^2 m^3, the loss is (u/8)m^3, and u(u - 1/8) >= 5/72 > 1/15. High: the same by rows.
   - m_0 is large (the slack is only 1/360) but absolute.
   - "Same q" is used only to make the a_i, and the x_i, all different.
5. **Lemma 4: CORRECT.** Given the slot's q, a_i fixes z_i and x_k fixes z_k, so a named event occurs at most once per slot (at most twice if order is ignored). It occurs in <= 2 pieces, because a crossing lies strictly inside one X-interval, and in <= B slots of each. Hölder: (2n)^(3/4)(n^4 B)^(1/4) and (2n)^(2/3)(n^3 B)^(1/3). Slots with m < m_0 give O(n). **Corollary: CORRECT** (pieces = stretches, B = 1).
6. **Three-level lemma: CORRECT.** s_ay is the same number at z1, z2 and u, because label a and hub y are fixed. (DIR) is used for (a,q_i,y) and (a,q,y).
7. **Return rule with bent f: CORRECT.** Only C_q convex, F_x concave and increasing, and F_x <= 0 on Gamma are used. The rule's version for p is lost, but Theorem J does not use it.
8. **Case II: CORRECT.** <= 2n slots; heavy pieces hold <= 2|E|/C members; the rest C beta^(1/4) n^2 = C c^(1/4) eps n^2, as B^(1/3) n^(5/3) = beta^(1/3) n^2 is smaller.
9. **Case I: CORRECT.**
   - (a) Interior in J supplies the c' or b' of the return rule in both cases. No inner rank above both neighbours means: falls, then rises.
   - (b) q in Q_k is interior in J, so C_q has points at all heights used. The upper members lie strictly above C_q, the lower member strictly below the chord. Hence <= 2 values of k. t_k <= 3h_k(|P_k||Q_k|)^(1/2) + 6n and the Cauchy-Schwarz step are right.
   - (c) The earlier member b of y and m2 are both in T, so rank b < rank m2; right.
   - (d) Right.
   - Sizes: K ~ eps^-4, eps_2 ~ eps^5, R ~ eps^-10, |T'| >= c eps^15 n^2, so eps <= C n^(-1/60). The side condition n >= C R/eps_2 ~ eps^-15 costs only n^(-1/15).
10. **Sub-families: CORRECT.** Gamma, f, g, F_x stay those of the whole system; Facts 1 and 2 speak of single points and curves.
11. **T6: CORRECT, wording.** Without a common g the curves B_ax are not defined, so Fact 1 has no meaning there, rather than being "false".
12. **T7: CORRECT.** That example does satisfy (DIR) (e = minus the third axis, value 2), and Fact 1 holds there. The cells of the q's lie over disjoint slabs, so even "each q in one stretch" holds there with n^2 members. The false line is exactly "one pair of B's crosses over <= 2 pieces": the crossing is a curve that runs through many slabs. The test is passed at the right place.

**Numerical test** (test.py, floating, 45 s; 951 random systems with (DIR), bent walls and free ratios, n = 5 to 9, 10895 members found on a grid):
| Checked | Cases | Violations |
|---|---|---|
| Fact 1 | 134852 | 0 |
| Fact 2, pairs of curves | 1406910 | 0 (most crossings seen: 2) |
| Lemma 3, events (1) / (2) / (3) | 7582 / 7136 / 44583 | 0 |
| Three-level lemma | 10303 | 0 |
| Return rule | 116 | 0 |

The test covers the local facts only. The slots were too small for the Low and High kinds, and the counts and the reduction were checked by hand only.

**Repairs (wording only).**
- (i) Say that hubs have c1, c2 > 0. For c1, c2 < 0 the inequality turns round (Gamma = {min F_x = 0}); the sheet quotes "linear" for that class as UNREVIEWED, and I did not check it with a2 not 0.
- (ii) Write "general position" out as in item 3, plus: no member lies on a B_ax that is not its own, and all e.grad q are different.
- (iii) In (b), pieces with t_k <= 6n are covered by the 6n term; in the others all three thirds are non-empty, which the argument needs.
- (iv) "p" in P_k, in labels and in "pair (p,x)" means the vector a = (a2,p).
- (v) T6: "not defined" instead of "false".

**Not covered:** (DIR) and b1 = 0 stay real assumptions; (2C) is not touched.
