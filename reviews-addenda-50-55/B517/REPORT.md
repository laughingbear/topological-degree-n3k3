STATE: DONE (00:15 PT). **No gap and no counterexample in any of the three. (1) CORRECT AFTER REPAIR (one constant, one missing sentence), and it extends to more cases. (2) N3 and NK: CORRECT. (3) P2 with B1 to B3: CORRECT AFTER REPAIR (one constant).** Not (2C).
# Reader B517, second reader
Every step proved again by hand. One exact check (t.py, 100 s). Taken as given: P982 Theorem A, P983, P984, S1 of P985, P926. I re-derived the P983 count, 14(|P||Q||X|)^(1/2); I did not re-prove the others.

| Item | Verdict |
|---|---|
| (1) Q on K lines, a2 free, t = 1: C log n (K n + K^(1/2) n^(3/2)) | CORRECT AFTER REPAIR (R1, R2) |
| (1) extensions E1 to E3 below | new, UNREVIEWED, mine |
| (2) N3: three straight groups, at most k + l + m - 3 | CORRECT |
| (2) NK: at most 2(K' n + K n) | CORRECT |
| (3) P2, ratio lemma and "Use", with B1, B2, B3 | CORRECT AFTER REPAIR (R3) |

## (1) Q on K lines
**Right as written.** Deleting vectors keeps members. On line i the sign depends on two numbers only, e.A_a + s_a c and e.D_x. Halving the sorted list puts each pair (a,x) in exactly one block, and there e or -e is uphill. Blocks of one level are disjoint in a and in x, so Cauchy-Schwarz gives n n_i^(1/2) per level. The sum over i is right. Since K <= n, the bound is simply C K^(1/2) n^(3/2) log n, so o(n^2) for K = o(n/log^2 n).
- **R1, constant.** P983 gives N + 10(|P||Q|N)^(1/2) with N <= 2|X|, so a block has at most 2|X'| + 14.2(|P'| n_i |X'|)^(1/2), not 10. The order does not change.
- **R2, dependent members.** "Move ties apart" keeps only members with independent vectors. If x = a + s_a b exactly, the member is an exact tie and may be lost. Repair: such an x lies inside the 2-dimensional face spanned by a and b, and a point is in the interior of only one face. So each x has at most one such member: add n to the bound.
- P983 moves Q off its line for general position. That is harmless, because strict (DIR') survives a small move.

**Your questions.** The method works exactly when the group on the lines is a *straight* group (all pairs equal), because then the sign compares two numbers.
- **E1, hub slopes D_x on K lines (a2 free, t = 1): YES, same bound.** With e.D_x = c the sign is that of e.Q_b - (c - e.A_a)/s_a. The hubs of line i, x_i in number, are now not split, so 2x_i recurs in every block. For blocks of m >= x_i^(1/2) vectors these terms add up to C n x_i^(1/2); for smaller blocks use the trivial bound m^2, again C n x_i^(1/2) in all. Total C K^(1/2) n^(3/2) log n.
- **E2, free ratios t_x > 0, a2 = b1 = 0, Q (or P) on K lines: YES with P982, but only for small K.** Compare e.P_a with e.D_x - t_x c. For one line with n_i points:
  - blocks of m >= n_i give C m^(2-d) each, d = 1/61, in all C n^(2-d);
  - for blocks of m < n_i cut Q_i into batches of m, or use m^2: in all C n n_i^(61/62).
  - Sum: **C (K n^(2-1/61) + K^(1/62) n^(2-1/62)) + n**, so o(n^2) for K = o(n^(1/61)).
  - The loss against t = 1 is real for this method: P982 has no good form for groups of very different sizes. A bound like |P||X||Q|^(-d') would not be enough; |P||Q|^(1-d') with |P| = |X| would give all K <= n^(1-eps).
- **E3, a2 AND t_x both free, b1 = 0, Q on K lines: YES with P984.** Compare e.A_a - a2 c with e.D_x - t_x c. Same count with d = 1/60: C (K n^(2-1/60) + K^(1/61) n^(2-1/61)) + n. Needs t_x > a2 for all pairs.
- **NO by this method:** free ratios with the *hub* slopes on lines, or a2 free with the *a* slopes on lines. The sign is then that of (e.P_a - c) + t_x e.Q_b, or c + s_a e.Q_b - e.D_x. That depends on all three vectors, like a multiplication table, so no single sorted list decides it. Open, not false.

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

**Weakest point:** E2 and E3 are new and have no reader. Nothing else here is weaker than the pages it quotes.
Files: /home/claude/blitzT/r3/B517/REPORT.md, t.py.
