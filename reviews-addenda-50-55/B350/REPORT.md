# REPORT B350 (cold reader, 2026-12-25)
**Verdict.** Gluing (a), Lemma H, Lemma V, the order rule, the Z claim and TRACK33 all hold. Three things need repair: one count in Lemma S, the sentence "Use for tracks" after Lemma V, and gluing (b), which does not keep signs (+) in general.
Own programs, fractions only, written before opening any program of the authors: code/b350.py, run.py, run2.py. For each configuration they list ALL members as intervals of v2 on G and check that these fill the whole line.

| statement | verdict | how | repair |
|---|---|---|---|
| 1. Gluing (a), P3-9; lambda_+ superadditive | CORRECT, but only sketched | full proof below. Exact: TRACK33 with itself (18 of 18 members kept, still edge-disjoint); 60 random pairs (sizes 1 to 5): all 572 members kept, in the order C1 then C2, signs (+) | state the hub map and the order in which d, d', c, c', L are chosen (below) |
| Gluing (b), P3-9 (sharing p, q and hub; not in my task, looked at briefly) | GAP: signs (+) can be lost | hand; example below the table | use only with a sign check in each case |
| 2. Lemma H | CORRECT | derived again, by hand only | "gradients not parallel" is needed for the f-walls and the g-walls (else a wall lies in one level); put it in the statement |
| Lemma S (sub-tracks) | CORRECT AFTER REPAIR | by hand | "exactly K + span(s) g-pieces" is wrong with gaps: K = 2, shifts 0, 5 use 4 q's, not 7. The number is the size of {k + s_x}: at most K + span(s), equal iff neighbouring shifts differ by at most K. The rest is right |
| Lemma V (a), (b) | CORRECT | derived again; no failure in about 1400 (a) and 1300 (b) checks on random configurations, nor on TRACK33, T2 and the glued ones | general position is not needed for "not equal": equal slopes give q = q2 at the second point, which lies in the OPEN cell of q2 |
| Order rule (c) | CORRECT | signs derived again: sigma = sign det(a,b) = -tau; 44 cases occurred in the random runs, all agree | none |
| "Use for tracks" after Lemma V | reason WRONG, conclusion right | shift up, then the same shift down: q and q' change places and so do p and p', so (c) gives the SAME condition (opposite angle orders) both times and excludes nothing | the exclusion comes from (a): q, then q2, then q on one wall needs q.delta > q2.delta > q.delta. The time order is fixed by the gradients (sign of sigma det(a,b)), not by the angle orders alone |
| Remark N | plain sense: right | T(2,2) has 4 triples on 7 points; two hubs with shift difference d < K0 give such a copy | "(7,4) open" not looked up by me either |
| Remark G | plain sense: right | own count with N pieces of f: W_P = W_Q = N(N-1), N = 3, 4, 5, 7, 8, 9. E = (N-1)^2 (seen for reversal first, N = 4); with Z first E is larger by 1 | say which part comes first |
| Example T2 | CORRECT | own program: same word, six members, R^5 | none |
| 3. P3-12, P3-14: Z with its reversal | CORRECT | hand proof below. Exact, N = 4, reversal first: V_p = V_q = 30, as the author has. Z first: 18, 31, 48, 94, 123, 156 for N = 3, 4, 5, 7, 8, 9 | the sizes 2N+2 belong to Z with N pieces of f; Z as written in P829 has N+1, so the glued size is 2N+3 |
| Local bound: M at most the sum over x of 1 + min(V_p(x), V_q(x)) | CORRECT | at one hub the members of a family have different p and different q | none |
| 4. TRACK33 | CORRECT | all nine (p_k, q_(k+x), x) are members, signs (+), edge-disjoint; each passes the R^5 test with y = (-p(v), -q(v), v1, v2, 1): 0 on its three vectors, > 0 on the other 8. The word along G (21 cells) and the order p2 < p0 < p1 agree with T3 | none |

**Not checked:** the block files B8, B9 (so "at least 32k for size 9k" is right only if B9 is), P3-14 for N = 16, 24 by program, the claims on (K,R) = (2,4), (2,5), (2,6), and the first part of PROOFS3. In the random runs, draws with parallel gradients, equal t or failing the "fills the line" check were skipped, and the last kind was not counted.

**Why (b) can lose the signs.** Let e(a) be the direction with angle a. Both parts have p-directions 10, 80 and q-directions -80, -10 (degrees). The last cell of C1 is (80, -10), the first of C2 is (10, -80); suitable lengths give this. The map on gradients must send e(10) to A e(80) and e(-80) to B e(-10), with A, B > 0. Then e(80) goes to A cos70 e(80) + B sin70 e(170), and e(-10) goes to A cos20 e(80) + B sin20 e(-10). Signs (+) in some coordinates need the first below 100 degrees (as -q has 100 and 170), so B/A < tan^2(20), and the second below 10 degrees, so A/B < tan^2(20). Both together are impossible.

## Clean statement and proof for 1
**Gluing Lemma.** Let C1 = (P1,Q1,X1), C2 = (P2,Q2,X2) be configurations with signs (+) in the same coordinates, none of the groups empty. There is a (+) configuration C with |P1|+|P2| pieces of f, |Q1|+|Q2| of g and |X1|+|X2| hubs in which every member of C1 and every member of C2 (renamed) is a member. On the curve G of C chosen points of the members of C1 come first, in their old order, then those of C2 in their old order.
**Construction.** p_2, q_2 are second coordinates of gradients. Choose in this order:
- d with 0 < d < min p_2 over P1;
- d' > max |q_2| over Q1, and d' > d/t for all t in X1;
- c > 0 with c max p_2 < d over P2;
- c' > 0 with c' min |q_2| > d' over Q2, and t (c/c') d' < d for all t in X2;
- L > 0, large, at the end.

With V = (0,L) replace each p of P2, q of Q2, hub (t,h) of X2 by
p*(v) = c p(v-V) + dL,  q*(v) = c' q(v-V) - d'L,  t* = t c/c',  h* = c h + dL - t* d' L.
C is C1 together with these. Gradients are only multiplied by c, c' > 0, so the signs stay (+), and t* > 0.
**Proof.** For each member of C1 choose one point v, for each member of C2 one point w, and use v and V + w in C. These are finitely many fixed points; O(1) means bounded independently of L.
*(1) At v (from C1).* Every p* = L(d - c p_2) + O(1) and every q* = L(c'|q_2| - d') + O(1) tend to +infinity. So no new piece is smallest: f(v) = f1(v), g(v) = g1(v), and the same p, q are strictly smallest. The hubs of X1 have their old values. A new hub has f1(v) + t* g1(v) - h* = O(1) - L(d - t* d'), which tends to -infinity, since t* d' = t (c/c') d' < d.
*(2) At V + w (from C2).* p*(V+w) = c p(w) + dL and q*(V+w) = c' q(w) - d'L. An old p has p(V+w) - dL = L(p_2 - d) + O(1), tending to +infinity; an old q has q(V+w) + d'L = L(d' - |q_2|) + O(1), tending to +infinity. So f = c f2(w) + dL, g = c' g2(w) - d'L, and the same pieces are strictly smallest. For a new hub, f + t* g - h* = c (f2(w) + t g2(w) - h): same sign, same zero. An old hub has f + t g - h = L(d - t d') + O(1), tending to -infinity, since d' > d/t.
All these are finitely many strict inequalities, so one L serves for all. *Order:* the points lie on G, a graph over v2 (Lemma M+), and for large L every V + w is higher than every v. QED
**Corollary.** Families F1, F2 give a family of size |F1| + |F2|: members from different parts share no piece and no hub. So lambda_+(P1+P2, Q1+Q2, X1+X2) >= lambda_+(P1,Q1,X1) + lambda_+(P2,Q2,X2).
**Limits.** Only the members are kept, not their whole level ranges (an unbounded range is cut), and new members can appear between the parts.

## Hand proof for 3
*Reversal.* f°(v1,v2) = g(v1,-v2), g°(v1,v2) = f(v1,-v2), t° = 1/t, h° = h/t. Gradients of f° are (q1,-q2), both > 0; those of g° are (p1,-p2), so > 0 and < 0: **signs (+) hold**. F°_x(v1,v2) = F_x(v1,-v2)/t_x, so (p,q,x) is a member iff (q,p,x) is one of the reversal. G is run backwards, and V_p, V_q change places.
*Z has signs (+).* Its gradients are p = (eps s, -1) with |s| <= N/2, and q = (-1, m) with 1/2 <= m <= N + 3/2. Take e.gradient and d.gradient as new coordinates, e = (-(N+2), -1), d = (1, -eps N). Then e.p = 1 - (N+2) eps s > 0, e.q = N + 2 - m > 0, d.p = eps (s + N) > 0, d.q = -1 - eps N m < 0, for eps <= N^-3, N >= 3.
*Count.* At each of the N hubs of Z the curve crosses the strips there and back (P829, end), so p changes at least 2(N-1) times and V_p(Z) >= 2N(N-1). By the Gluing Lemma the member points of both parts keep their order, so in the glued configuration V_p and V_q are both at least 2N(N-1), with n = 2N + 2 or 2N + 3: order n^2, ratio to n^2 tending to at least 1/2. The author's four values are 2N^2 - N + 2 for N = 4, 8, 16, 24. QED
