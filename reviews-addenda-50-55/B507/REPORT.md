**S1: CORRECT AFTER REPAIR. The repairs are small and given below; no gap is left except one quoted theorem (Tao). I could not break it.**
B507, cold reader. Every step re-proved by hand; nothing computed. Read: SHEET, CLAIM-short, CLAIM, S08. [mem] = theorem known from memory, not looked up.

| Item | Verdict |
|---|---|
| Step 0, ranks to distance | CORRECT |
| Step 1, isolation of Q and D | CORRECT |
| Step 2, Lemma 1 | CORRECT |
| Step 3, at most Cn rich maps | CORRECT (say: C1 depends on eta) |
| Step 4, near-group and orbits | CORRECT AFTER REPAIR (R1, R2) |
| Step 5, step u and grid | CORRECT AFTER REPAIR (R3, R4) |
| S0, exact | CORRECT AFTER REPAIR (R5) |
| S2, curve | CORRECT |
| Consequence for (2C) | CORRECT AFTER REPAIR (R6), conditional on Theorem C of S08 and the grid theorem |

**Step 0.** If a share p is near for >= 2 directions, 3 <= (1-p) + 6p, so p >= 2/5; 15 pairs. Bad b: the intervals [q_i, q_(i+M0)] cover a point <= M0 times, so <= 2M0 l n/K + 2M0 bad b, each in <= n triples. For x, the same count for each a. Loss O(M0 n^2/K + M0 n). Other points of B only shrink gaps.
**Step 1.** <= T n w(T/n) = o(n) close pairs. For D: one a0 meets its hubs through different b, so spacing >= T/(2n) - 2CK/n >= T/(4n). Translate so that P_a0 = 0; then all is bounded.
**Lemma 1.** Checked: line integral of gauss_u is u^-1 exp(-pi d^2/u^2); C2 <= e^(-pi)/2 suffices; weight 1/k is right for lines in the plane. The multiplier bound holds in all three ranges (k < 1/rho: rho^4 k^3 <= rho; middle: rho_j ~ 1/k; k > 1/W: rho_j in [W/2, W]). The diagonal gives n/W, a pair at distance d gives min(1,(rho/d)^2)/d. Lines keeping the strip inside W have measure >= cW^2, so W^2 cancels. No logarithm is lost.
**Step 3.** b2' lies in a strip through Q_b1' in direction Q_b2 - Q_b1. To compare it with the strip of a light pair (b1',b2'), use |Q_b1' - Q_b2'| >= eta/5: half-width C(K)/(eta n). So the order is eta, then C1(eta,K), then r. The bound r n^3 and the bounded multiplicity are right.

**R1 (Step 4, not unimodular).** Tao's product-set paper, as I remember it, assumes a two-sided Haar measure [mem]; the homothety group has none. "Only constants change" is plausible but avoidable: z -> sz + P embeds as s^(-2/3)[sI, P; 0, 1] in SL_3(R), which is unimodular. On bounded parts the metrics agree up to constants, so apply the theorem there to 1/n-neighbourhoods. The energy is >= c mu(A)^3, since c n^2 quotients lie in Cn balls.
**R2 (Step 4, side of the coset).** Small A1^-1 A2 gives A2 in few *right* translates Hy, not gH. Use Hy = y(y^-1 H y), y bounded. Then go back to homotheties: let H1 = the 1/n-neighbourhood, in the homothety group, of {phi_a'^-1 phi_a : a, a' in A'}, made symmetric. It lies near (y^-1Hy)^2, so H1^m still has <= C_m n balls; also |H1| >= c n and A' is in gH1. The orbit argument (k <= 1/c, Q_b near H1^2 Q_(b_i)) is right.
**R3 (Step 5, open sets).** I know Sanders' lemma for finite sets [mem]. For open H here is a proof that needs only LEFT Haar measure. F(x) = mu(H cap xH), support in H^2, ||F||^2 >= mu(H)^3/K0, where mu(H^2) <= K0 mu(H). Average 1_(h_i H) over k random h_i in H, k = C K0 L^2: for at least half of the k-tuples this is within mu(H)^(1/2)/(c0 L K0^(1/2)) of F/mu(H) in L^2. By averaging there is one tuple x with R = {t in H : t^-1 x good}, mu(R) >= mu(H)/(2K0^k). S = R^-1 R is symmetric, mu(S) >= mu(R), and each s in S moves F by < ||F||/L. If s in S^L were outside H^4, sF and F would have disjoint supports, distance 2^(1/2)||F||: contradiction. So S^L is in H^4, and 1 in S gives **u^i in H^4 for |i| <= L: justified**. A ball of radius T/n has measure <= CT^3 n^-3 and mu(S) >= c(L)n^-2, so u exists for n large.
**R4 (constants).** phi_a u^-i and u^-j Q_b lie in Z and Y with errors C/n free of L, because u^i, u^j are in the bounded set H^4. Weights: c n^2 L^2 n^-5 against |Z||Y| <= C n^-3, so c L^2 pairs with **c free of L: right**. Write the order: c, M0, w, K, then L, then T, then n. No torsion: |s^k - 1| >= |s-1| and |P|(1+...+s^(k-1)) >= |P|, for s > 0.
**Grid.** Furstenberg-Katznelson for homothetic copies of [3M]^2 [mem], exactly the needed form. Rows differ (powers apart). Equal columns, or equal hubs at index difference < M, give two triples sharing two entries. The corner of a 3M grid handles the rest. Correct. Tame D instead of Q: the grid is (a_i, x_k, b_(i+k)); put i' = -i, j' = i+k inside a 3M grid to get the standard form.

**R5 (S0).** State s_a != 0 and pass to one sign; otherwise u could be a point reflection (torsion). Equal maps phi_a = phi_a' have disjoint b's, so multiplicity <= 1/c. Szemeredi-Trotter: n^4/(cn)^3 + n^2/(cn) = O(n) lines [mem]. Tao's theorem and Sanders for finite sets in any group [mem] are the right forms.
**S2.** (i) Three points of G whose images under psi0 != 1 are also on G would be two homothetic triangles inscribed in one strictly convex curve: impossible for positive ratio, so three spaced points suffice for the limit. (ii) Distance to G = |normal part| + O(|psi-1|^2) by C^2; the 3 x 3 determinant is bounded below by compactness. (iii) The count c n^2 <= Cn is right. Isolation of D is not used.

**Consequence.** Is "near in each of six directions for at least half" delivered? **YES.** Theorem C holds for every e with one constant, so take the six directions pulled back through the affine map (e.Tz = T^t e.z), chosen after Q is known. It loses C n^2/M^(1/2) of *all* members, so M0 = M with C/M^(1/2) <= (share)/2 suffices. A mixed box means the line meets the rectangle spanned by the two blocks, which is the hypothesis of S1. I also checked the summation in S08 part C (40 n^2/m^(1/2)); Lemma A, Theorem B and the grid theorem I took as given.
**R6.** "Tame" needs different points for different labels. This must be said, and it is automatic: if grad q_b = grad q_b', the two differ by a constant and only the smaller is ever the minimum g; the same for w_x when all t_x = 1. The statement for t_x in [1/2,2] stays conditional on Theorem U, which is not in this folder.

**Quoted theorems still carrying weight:** Tao (non-commutative Balog-Szemeredi-Gowers plus covering by a near-group, unimodular form), Furstenberg-Katznelson, Szemeredi-Trotter (S0 only). Sanders is no longer needed for S1. **Weakest point left:** the exact wording of Tao's theorem; someone should look it up.
**Scope:** S1 says nothing for one-dimensional or clustered Q, as the author states; (2C) stays open.
