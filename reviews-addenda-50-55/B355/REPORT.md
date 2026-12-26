**Theorem 4: CORRECT.** In signs (+) every family has at most 2|X| + 27 (|P||Q||X|)^(1/2) members. I tried to break it by hand and by program and found no error.
**Theorem 5: CORRECT** (at most C n^(3/2) log n for (PP)). Two half-sentences should be added (items 4, 5).

Reader B355, 2026-12-25, second cold reader. B354 not opened. An AI reading, not a human one.

| item | verdict | how |
|---|---|---|
| 1. Facts from P829 | CORRECT | Derived again. F_x grows along v1 with slope >= a positive constant, so G is one graph v1 = min_x gamma_x(v2), gamma_x convex. In a cell the upward direction is (-N2,N1), N = p+tq: f changes by t(p2q1-p1q2) > 0, g by q2p1-q1p2 < 0. On G max_x F_x = 0, so g = min_x (h_x-f)/t_x = pi(f), pi concave and falling. The hub is fixed by the level, so one arc per hub, on the graph of gamma_x |
| 2. Lemma 1 (A), (B) | CORRECT | All signs derived again. The proof uses only f <= p', g <= q everywhere, with equality at the named points. It never uses that a cell is met in one piece, so repeated visits do no harm. W is not horizontal (a' is higher than a). f(a) < f(b) < f(a') is strict because f grows strictly on G |
| Lemma 2 | CORRECT | pi-L is concave, > 0 at f(b1), f(b2), <= 0 at f(a2) between them |
| Lemma 2' | CORRECT | Written out: v2 -> -v2, f'=g, g'=f, t'=1/t, h'=h/t gives F' = F/t, so the same members, signs (+), east kept, order reversed, pi' = inverse of pi (concave, falling). The word b a b a b becomes the word of Lemma 2. Checked exactly on 30 configurations |
| Lemma 3 | CORRECT AFTER REPAIR (wording) | "Crossing of G with W" must mean: G goes from cell p to cell p* or back (there f = p = p*). A meeting of G with the line {p=p*} inside another cell does not count, and Theorem 4 does not need it. Parallel W, V: 5 runs in all. At the height where they meet G has one point, and general position keeps it off W n V |
| 3. Theorem 4 | CORRECT | p_i, q_i are distinct inside a hub (else (p,x) or (q,x) is repeated). k steps give at least k crossings, each wall at most 2 of them (line against convex graph), so abs(F_x), abs(G_x) >= k/2. F_x-crossings all come before G_x-crossings, so "ab" lies inside the hub; hub arcs are disjoint, so r hubs give (ab)^r, 2r <= 10. Two convex cells share at most one edge: at most 3abs(P), 3abs(Q) walls. 4*5*9 = 180, 2*sqrt(180) = 26.84 < 27. m = 1, 2: k = 0, paid by 2abs(X) |
| 4. General position | CORRECT AFTER REPAIR (one sentence) | Members are not literally open conditions, because F_x(v) = 0. In (+) grad F_x is not 0, so after a small move a zero of F_x lies near v and the strict conditions hold there. Lines {p=p*}, {q=q*} are made non-parallel by moving gradients; corners and crossing points leave G by moving the h_x |
| 5. Theorem 5 | CORRECT | See below |
| P825 3.4, M3 with B in one plane | CORRECT | See below |
| 6. Programs | no failure | See below |
| 7. Consistency | no contradiction | See below |

**Item 5.** Take out gradient 0 (at most 2n members) and make all directions different up to sign. If p + t_x q = 0 at a member, then F_x <= 0 everywhere and x has only this member, so h_x can be moved for it alone (as in P829; say so here). Step i has 2^(i-1) parents, 2 orders, 4 sign choices = 4*2^i configurations, and each p and q is in at most 2. Two disjoint arcs of lines give C n D = C n (-D) = {0}, hence signs (+), also at step 1. Cauchy: sum (|P_c||Q_c|)^(1/2) <= 2(|P||Q|)^(1/2), so a step costs at most 8*2^i|X| + 54(|P||Q||X|)^(1/2). The rest is at most |P|(|Q|/2^I + 1), since a pair (p,q) is used once. With 2^I ~ n^(1/2) the first terms and the rest are O(n^(3/2)) and only the 54-term is paid log n times. A program confirmed on 200 random sets that each pair is separated at most once, the two uses, the signs and the rest.

**M3.** With a = (1,0,p), a' = (0,1,p'), b = (1,1,w) (the form of P680, Theorem 2.1, after a linear change) the map of P825 3.4 gives hubs (1, 1+eps w1, 0, w2, 0), t > 0. Strict faces with independent vectors survive; faces with eta_3 = 0 are moved off it; one sign of eta_3 keeps at least half. So M3 with the hub set B in one plane has at most C n^(3/2) log n members (C doubled). Only B may be the flat set in this argument. The general M3 is not covered.

**Item 6.** Own exact tracer of G (trace.py), written before I opened other folders.
- 900 random and tangent-type data sets (3-20 pieces, 3-30 hubs): M+, "at most twice in one hub" and the inequality q(z) < q(b) behind (A) never failed; most runs 4; largest greedy family / (|P||Q||X|)^(1/2) = 0.43. (B) is immediate from g <= q and was not tested separately. There were few checks of (A) here (94); the stored examples and the LP data give more.
- 5481 data sets with pi hugging the images of many points: most runs 5.
- TRACK33 and all 34 .txt examples in h10-build/p3: signs (+), most runs 5, most hubs with "ab" for one wall pair 2.
- Search for many runs (lp.py): fix the word, the points and the t_x at random, solve an LP for f, g and the hubs, verify exactly with trace.py. Above the meeting height with V east: a b a, b a b, a b a b, b a b a, b a b a b were feasible in EVERY try; a b a b a in 0 of 989. Below, W east: a b a b a feasible in every try, b a b a b in 0 of 838. This is exactly Lemma 2 / 2', which are therefore sharp.
- **Most runs ever found: 6** (e.g. "abababb"). The 7 mixed words with 7 or more runs that I tried failed in 586 to 910 random tries each, so 10 is probably not sharp. That would only improve the constant; not proved.
- My first version of lp.py allowed p = p* and gave meaningless "infeasible" answers; those are discarded, the numbers above are from the corrected program.
- The bound with constant 27 is too weak to be tested at these sizes. The tests support the lemmas, not the constant.

**Item 7.**
- *P822 spheres.* grad p_k = (1,R_k)/c_k, grad q_j = (1,-P_j)/b_j, t_i = a_i, so signs (+) hold. Hub i passes wall (k,k+1) before wall (j,j+1) exactly if i <= j-k. So the word of this wall pair is (ba)^s(ab)^r with r+s of order m: Lemma 3 and "r <= 5" fail. The first line that fails is "p'(a') >= f(a'), q(a) >= g(a)" in Lemma 1, i.e. f = min P and g = min Q. In a fan a corner is active only locally, and no heights make it the minimum everywhere. So convexity enters exactly there, and in the concavity of pi. (By hand from P822 sections 2 and 6, no program.)
- *Lower bound.* a^3 members on a^2 + a^2 + a^2 is below 2a^2 + 27a^3. No conflict; Theorem 5 is sharp up to the constant and the log. (I did not check whether that family has signs (+).)
- *Full tables.* If all s^2 pairs (p,q) are used, Theorem 4 only asks for |X| >= about s^2/740; the same for the other two tables. None of the stored examples comes near this. It does say that a full s x s table with O(s) of the third kind is impossible for large s.

**Not checked:** Theorem H, Theorem K-aff and the rest of P829 / P830 (not needed here); novelty; whether (PP) is linked to (2C) / (LOW*) as the project pages say.

Files (in /home/claude/blitzC/B355): trace.py, lp.py, ex.py, big.py, halv.py, lp_*.log, ex_*.txt.
