**VERDICT ON THEOREM J: CORRECT as stated (b1 = 0, s_ax > 0, (DIR) assumed). I re-proved every step and found no gap; the remarks below are wording repairs only.** (Reader B504, cold, one AI reader; not a human check.)

**Set-up: CORRECT.** At a member y2 = -g, y1 = max_a(a2 g - p), so F_x = min_a(p + (t_x - a2) g) - w_x = min_a E_ax. As s_ax > 0, E_ax = min_q(p + s_ax q - w_x): concave, and by (DIR) strictly increasing along Y with slope bounded below, so B_ax is a graph over all X. The same holds for F_x and max F_x.
 *Add in writing:* (R1) a member is an open arc of Gamma, not one point. Choose one point per member, off all other curves B and with different X. Then every "on or below/above" is strict except z_i on its own B_(a_i x_i). (R2) The second chart (v3 = -1) has the same gradients, so the same (DIR); it costs a factor 2.

**Fact 1: CORRECT.** The minimising a in F_x does not depend on x, so E_(a0 x)(z) = F_x(z) <= 0; and E_(a x0) >= F_x0 = 0. **Fact 2: CORRECT.** It includes a = a' or x = x'. It needs the general position that k_ax, k_a'x' differ and that no three of the relevant lines coincide on a segment (otherwise the concave function could vanish on an interval).

**Lemma 3: CORRECT.** All three order changes check with signs; the crossing lies strictly between the two members, so inside I. Within a cell all a are different and all x are different (linear family), so different indices are different vectors.
 Counts: middle >= (1/3)(15/256)m^4 - O(m^3). Low: failures <= 2dm|L_k| + O(m), and Cauchy-Schwarz gives u(u - 1/8)m^3 >= (5/72)m^3 > m^3/15 at u = 1/3 (increasing in u). High is the same by rows. "One kind holds for a third of the pairs" is enough, by pigeonhole on the m^2 - m pairs i != k. Coincidences l = k, h = i etc. cost one power of m only; (i,i') and (i',i) are the same event, a factor 2.

**Lemma 4: CORRECT.** In a fixed slot (q,k), a_i fixes the member z_i, so a named quadruple or triple is at most a bounded number of events there. Its two curves are fixed by the names, have <= 2 common points, hence serve <= 2 pieces and <= 2B slots. So sum m^4 <= C n^4 B, sum m^3 <= C n^3 B. Hoelder over 2n slots: n B^(1/4) n^(3/4) and n B^(1/3) n^(2/3), as claimed. Slots with m < m_0 give C n. **Corollary: CORRECT** (one slot per q, B = 1). "Visits" may be read as "the members of the family with this q are consecutive".

**Three-level lemma: CORRECT.** It uses s > 0, (DIR), and E affine; q_1 != q_2 is harmless.

**Reduction: CORRECT.**
- *Case II:* bad pieces <= 2/beta, members <= 2|E|/(beta K); the rest is C beta^(1/4) n^2 + C beta^(1/3) n^2 + Cn. Fine for c small, then C large.
- *(a)* Return rule re-proved here for bent f-walls. Its inputs are: C_q convex (b1 = 0), F_x concave (s > 0), F_x increasing, F_x <= 0 on Gamma. No local maximum of q-rank along a hub, so it falls, then rises.
- *(b)* Correct. q in the middle third is interior in J, so C_q reaches all three heights; the p-members lie above C_q, the lower member below it. Hence <= 2 pieces per pair, sum|P_k||Q_k| <= 2n^2, and the rest is 6 lam^(1/2) n^2 + 6nR. *Add:* (R3) a piece with an empty lower third has t_k <= 6n, so set P_k, Q_k empty there.
- *(c)* Correct: b, m2 are on a rising hub, and m1 lies between them. *(d)* Correct.
- *Sizes:* |S| ~ eps^5 n^2, lam ~ eps^10, R ~ eps^(-10), |T'| >= c eps^15 n^2 <= C n^(7/4), so eps <= C n^(-1/60). The side condition n < CR/eps_2 gives the smaller n^(-1/15).
- *Sub-families:* fine. Gamma, B_ax, C_q are always those of the whole system; only the list of members shrinks, and "interior" is used with respect to E in (a), (b) and to T in (c).

**T6: ACCEPTED, by argument only.** Without heights there is no common g and no F_x, so the hypotheses and Fact 1 are not available. I did not compute the straight spheres.
**T7: CORRECT, and sharper than written.** There (DIR) does hold: in the chart v = (1,i,j,ij) the last component of grad(p + q - w) is -2 for every triple. Facts 1 and the order changes of Lemma 3 stay true. Each q has one convex region with n members, so the corollary would give n^(7/4) against the true n^2. The false line is exactly "two B's meet in <= 2 points, so over <= 2 pieces": the B's are surfaces and meet along curves.

**Scope (not an error).** s_ax > 0 excludes hubs with t_x < 0; the sheet allows c1c2 < 0. Hubs with c1, c2 both negative are also outside the scaling (1, t_x, w_x). A summary should say "t_x > 0, c1, c2 > 0". (DIR) and b1 = 0 remain real assumptions; (2C) is not touched.

**Test (test.py, floating, 40 s).** 4304 random systems with (DIR), bent f-walls, 3 to 8 vectors per group. Labels computed directly from f, g, F agree with those from the B_ax; Fact 1: 0 violations. 2,291,376 pairs of curves: 0, 1 or 2 crossings, never more. Events (1)/(2)/(3): 39/54/4 seen, all with the crossing inside the cell. Return rule: 122 cases, 0 violations. Three-level lemma: only 2 cases, 0 violations, so this test says little about it. Cells had at most 4 members, so the asymptotic counts rest on the proof, not on the test.
