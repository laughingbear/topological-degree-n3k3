# REPORT B348 (cold reader, 2026-12-25)
**Main answer: no part of (PP) is lost. lambda_+(n) = o(n^2) gives lambda(n) = o(n^2).** Theorem R holds after one real repair (many q with parallel gradients) and two small ones. I found no error that changes a result.

| statement | verdict | how checked | repair |
|---|---|---|---|
| Lemma S | CORRECT | derived; exact test | - |
| Theorem R | CORRECT AFTER REPAIR | derived; exact test | R1, R2, R3 |
| Lemma M+ (i)-(iii) | CORRECT | derived; exact test | wording M1 |
| Remark after R, "New form" | CORRECT AFTER REPAIR (wording) | derived | M2 |
| Theorem K-aff, k lines | CORRECT AFTER REPAIR, given Theorem H | derived; hub move tested | A1, A2, A3 |
| Theorem K-aff, k = 1 | CORRECT AFTER REPAIR, given Theorem H | derived | A4 |
| Theorem K, Steps 1, 2 | CORRECT | derived; exact test | - |
| Forest claim | CORRECT; its aside "union of paths" is WRONG | derived | clean proof below |
| Theorem A1 | CORRECT | derived; exact, N = 12, 18, 24, 36 | small numbers |
| Construction Z | CORRECT AFTER REPAIR (eps must be stated) | hand proof; exact, N = 4, 5, 8, 12 | proof below |

Theorem H was used as given, not checked. In PROOFS-helper11 I only read E2-E4, Lemma W, K', Fact N, Lemmas O, P, L and the 4 x 3 block: no verdict on them.

## 1. REDUCTION.md
**Theorem R.**
- **R1 (needed).** The text moves the gradients only so that no p is parallel to a q. The cut into sectors with at most n/K q's needs more: no two q's parallel or opposite. Example: gradients (j,0), j = 1..n. Every sector pair holds all of them or none, so (1) fails as written. Repair: move all gradients so that all directions differ pairwise, also up to sign. Strict members survive (R2).
- **R2.** "Strict members survive" is false if only the pieces move and p + t_x q = 0 (F_x is constant near v; example in code/gap.py). Such a hub has only this one member: D_x = {F_x = 0} there, f = const - t_x g is affine on it, so p and q are fixed. Repair: move h_x too, so that F_x(v) = 0 again. If p + t_x q is not 0, a nearby v does it.
- **R3 (count).** n/K need not be whole. For K <= n cut after every floor(n/K) q's: fewer than 2K+1 blocks, so at most 2K+1 lines (2 axes, one of them the start) and 4K+2 <= 4K+4 sectors. For K > n the bound is trivial, as lambda <= n^2 and lambda_+ >= 1. The lines must also avoid the gradients of the p's (possible: finitely many).
- Count (1): right, even n^2/K, since |Q_i| + |Q_-i| <= n/K and the |P_i| add up to at most n.
- Separations (2): the closed cones lie in disjoint open sectors (plus 0), each narrower than a half-plane. If no d existed, a non-trivial sum c + (-d') = 0 with c in C, d' in D would give c = d' in C and D, so 0. The same for -D. One-ray cones are covered; if P_i or Q_j is empty there is nothing to count.
- d, e independent: right (needs both groups non-empty). New gradient coordinates (e.p, d.p) = (+,+) and (e.q, d.q) = (+,-). Hubs do not change.
- "If and only if": lambda_+ <= lambda, and limsup lambda/n^2 <= 2/K for every K. Right.
- Exact test: 60 random configurations, 816 members, 747 sector pairs. d and e always existed and were independent, every member was kept by Lemma S, and the level ranges of ALL members of each pair (all hubs together) were pairwise disjoint. In all 60 full configurations some ranges overlapped, so the test can see a difference.

**Lemma M+.** Derived: p.(-G2,G1) = t(p2 q1 - p1 q2) > 0 and q.(-G2,G1) = q2 p1 - q1 p2 < 0. On a piece of G along a wall the same holds with either neighbour p. f runs through all levels, since G has finitely many pieces, each with positive speed.
- **M1.** (iii) speaks of the open ranges; closed ranges of neighbours may share an end.
- **M2.** "New form": the n convex functions are not free; gamma_x must be the zero curve of f + t_x g - h_x for the same f, g. The curve may also pass cells that are not in the family. In the Remark, (+) is the SIGN position of P822, not its coordinates: "the hard case is the P822 case and nothing else" says too much.

**Theorem K-aff.**
- **A1.** As in R1: q's on a line through 0 are all parallel. Move the k lines a little off 0 and the q's inside their lines, so that all directions differ (of q's with equal gradient only the lowest has a cell). Or treat lines through 0 with Theorem K.
- **A2 (the plane in Theorem H).** Any plane may be brought to {first coordinate 0}. Take z = one of the q's and map (s,u,w) -> (s,u,w - u z): a stays, b = (0,1,q - z), x = (1,t,w - t z). With m = 1 - l.z > 0 put c' = c/m, l' = l/m. Then t = c' + l'.w', c' + l'.p = (c + l.p)/m > 0, and l'.q' < 1 if and only if l.q < 1. Then a linear map of R^3 (l changes by the inverse transpose). Faces and pairs are kept.
- **A3.** For gradients of f on lines: exchange f and g, with t -> 1/t, h -> h/t.
- Move of the hubs: right. l.w = t_x, l.p = d.p/eps > 0, l.q < 0; members survive (hubs with p + t_x q = 0 as in R2). Test: 26 configurations, 230 members, none lost at eps = 10^-9; the conditions and A2 hold exactly.
- Here S_j = -S_i is allowed: only C and D have to meet in 0 alone.
- Sum: at most (4K+4)^2 k triples (i,j,line), sum |P_i||Q_j^l| <= n^2. Cauchy: 4(4K+4)(2k n^3)^(1/2) + 19(4K+4)^2 k n + n^2/K, plus 2n for gradient 0. So the term 19|X| is summed correctly, and k = o(n) gives o(n^2) (first n, then K to infinity).
- **A4 (k = 1).** The halving says nothing about p's whose direction is outside cone(Q). After A1 the Q-directions fill less than a half-turn. Cut the rest of the circle into at most 3 sectors narrower than a half-plane; each is separated from all of Q by one d: 3 more uses of Theorem H, C(n^(3/2) + n). The p's inside cone(Q) go through the halving. Step i: sum over s of (|X||P_s||Q|/2^i)^(1/2) <= (|X||P||Q|)^(1/2). Terms 19 * 2^i |X| add up to C n^(3/2). Rest at most n(n^(1/2) + 1). Total C n^(3/2) log n.

## 2. PROOFS-helper11.md
**Theorem K.** Step 1 is Lemma S. Step 2: the J_x depend on the hubs only, so they are the same for g_i; {psi in J_x} is an open interval minus a closed one, at most two open intervals. Total |Q| + 2k|X| - k. Test: 80 configurations, 1127 members, largest ratio 0.8125.

**Forest claim, clean proof.** Two systems of pairwise disjoint open intervals, N in all. Give each overlapping pair (I,J) to the one with the larger left end (tie: to I). If Y gets the pair, its partner starts at or before the left end of Y and ends after it, so it contains all points just to the right of that end. Two partners of Y would overlap, so Y gets at most one pair. The interval that starts first (tie: the J) gets none. So at most N - 1 pairs. QED
The author's proof (cycle, smallest right end) is also right. The aside "in fact a union of paths" is wrong: one long J over five short I's is a star. It is not used.

**Theorem A1.** Checks (i)-(v) derived again: sigma = 31/35, 4/35; chi_k - sigma_k R_k = R_k(s_k - sigma_k) = -24/35 R_k, +24/35 R_k, never 0; w(s) is unique. Own program (own polygons close to the regular one): d_x at inner hubs 2 to 3 (N = 12), 3 (18), 3 to 4 (24), 5 (36), always >= V(N). Small: arcsin(4/5) - arcsin(1/5) = 0.7259, not 0.7266, so 0.1155 N, not 0.1156 N; "0.115 N" stays. For regular N = 2 mod 4 the vertical c_i come in a pair (top AND bottom); both are outside the window, harmless.

## 3. Construction Z: proof for all N >= 4, with 0 < eps <= N^-3
Put phi(0) = psi(0) = 0. Sizes: N+1 pieces of f, N+2 of g (k = -1..N), N hubs, so n = N + 2.
(a) On the curve put u = f, so y = phi(x) - u and x = psi(phi(x) - u) - pi(u). As |psi' phi'| <= (N+3/2)(N/2)eps < 1, there is exactly one x(u) for each u. So **every level occurs once on the curve, and all level ranges are pairwise disjoint**, for all hubs together.
(b) With phi = 0: x0(u) = psi(-u) - pi(u). Adding slopes, psi(-m) = pi(m) = -m(m+1)/2 and psi(-(m+1/2)) - pi(m+1/2) = 1/4. So on [j, j+1] x0 rises from 0 to 1/4 with slope 1/2 and falls back with slope -1/2.
(c) For x near [0,1/4], |phi| <= eps (N/2)(1/4 + 1/(4N)), so |x(u) - x0(u)| <= (N+3/2)(N+1)/(8N^3) < 1/(4N) for N >= 4 (exactly: (1 + 3/(2N))(1 + 1/N) < 2). So on the hub interval [j,j+1] the curve starts left of the wall 1/(4N), passes the wall (N-1)/(4N), and comes back.
(d) The band changes where y = -(j+1/2): q_(j-1) before, q_j after. x(u) rises in band j-1 and falls in band j (x' has the sign of (j+1) minus the slope of the band, = +1/2, -1/2). So the change is at the top, and the curve meets each of the N strips between the walls 0, 1/(4N), ..., 1/4 once with q_(j-1) and once with q_j, each for an open interval of levels inside (j, j+1). A point in open cells with f inside the ring is a member. So **every hub has at least 2N members with pairwise disjoint ranges**. (The curve can pass a little over x = 0 or 1/4: this only adds members.) QED
**Needed:** state eps. With eps = 1/N or 1 the claim about one curve fails (ranges overlap; for N = 8 the smallest d_x is 6 and 2). eps = N^-2 also worked in the tests.
**Exact check** (walls k = 1..N; own program, all triples): eps = N^-3 gives 10,10,10,11 members at the hubs for N = 4; 18 (last hub 19) for N = 8; also N = 5, 12. All ranges disjoint, over all hubs together.
**Meaning.** Z has signs (+) after a change of coordinates, so (LQ-A) is "yes" even inside (+). Each hub uses about two q's, so a family gets at most a few members per hub: nothing about (LQ-B).

Programs: code/pp.py, z.py, a1.py, red.py, gap.py (fractions only). No program of the authors was opened.
