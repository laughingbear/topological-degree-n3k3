# REPORT B443 (cold reader, 2026-12-25; by Claude, no human check)
No statement is broken at its core. Theorem G and Theorem P4 hold. One statement (P8) is false as worded; four need small repairs.
D = derived again by hand, T = own program.

| Statement | Verdict | How |
|---|---|---|
| Counterexample to P1 | CORRECT, so P1 is WRONG | T exact |
| P1' (all lengths) | CORRECT AFTER REPAIR (case v = 0 missing) | D, T weak |
| Theorem P2, Corollary P3 | CORRECT | D |
| Chain lemma | CORRECT | D, T exact |
| P4 (a), (b) | CORRECT; one line of (b) to reword | D, class probability T |
| P5 | CORRECT AFTER REPAIR | D |
| P7 | CORRECT | D, T exact |
| P8 | WRONG as worded, CORRECT AFTER REPAIR | D, T exact counterexample |
| Theorem G | CORRECT; one consequence line to repair | D, cited theorem looked up |
| Lemma S, Theorem S | CORRECT | D, Lemma S T exact |
| Theorem V | CORRECT | D, T float |
| Proposition E | CORRECT (Ramsey remark only read) | D, T exact s = 4 |
| Lemma 2 | CORRECT | D, T exact |
| Theorem L0, Theorem L | CORRECT | D |

## Repairs
**P1'.** Old: "(3) v = αa - βb or v = αa or v = -βb." New: put first "(0) v = 0. Then x_i = z_(i+1) at every step. Between two pieces both have the same unique form on f, so all corners used are shared. Inside a piece h(x_i) = y_i(z_(i+1)) <= h(z_(i+1)) = y_(i+1)(x_i) <= h(x_i), so again all corners used are shared: no circle."
**P4 (b).** Old: "(sup_(v >= n/2^j) r(v) + e^(-n/(4*2^j)))" without a reason. With the usual cut at half the mean the exponent 1/4 is not reached (true rate 0.153); a cut at a quarter of the mean gives it. New, simpler: R is monotone, so for mu = n/2^j, E R(|X'|) <= E max(ceil(mu),|X'|)^2 * sup_(v >= mu) r(v) <= C mu^2 sup_(v >= mu) r(v). No exponential term is needed. The result does not change.
**P5.** Old: "Q_1 = the number of pieces with <= N points that hold a member". New: "assign each member to one piece (a triangle can be a common face of two pieces); Q_1 = number of pieces with <= N points that are assigned a member; N >= 8".
**P8.** Old: "Tiny clusters of m points at the corners of one triangle, with different distances from its plane". New: "Clusters of m points at the corners of one triangle, all distances from its plane different, and the size of the clusters times the largest distance small against the smallest difference of two distances in one cluster (for example a fixed cluster shape shrunk far enough)". Line that fails: "two members with the order of distances mixed cross". Counterexample: p8.py, clusters of size 10^-6, m = 2, 3 members (bound 2), distances between about 10^-13 and 10^-6. So "blowing up fails as soon as ..." is shown only for clusters of one scale; clusters with many scales are NOT excluded by P8.
**G, consequence line.** Old: "SOME full M x M grid has a circle for every position of its 4M-1 points". New: "for SOME M the full M x M grid has a crossing or a circle of three for every position of its 4M-1 points". (The property used is "free and circle-free". The old words are right only if v = 0 is allowed in the definition of a circle; COMMON.md does not say.) Also say in the theorem that X does not depend on the names of the points and that unused points may be added; the bound with ceil(m/M) needs the second.

## Why G and P4 hold
G: with F = [M]^2 the cited theorem gives (j0 + dj, k0 + dk), d >= 1, inside the kept index set. a-indices j0 - k0 + d(j-k) are different for different j-k, so this is a full grid. Deleting all else keeps X. The theorem as quoted by Fox and Zhao (Theorem 2, https://arxiv.org/abs/1307.4679) has exactly this order of quantifiers, with a positive whole dilation.
P4: checked in turn: |Y| <= (n+3)/2 off the chain; at most 3 common points also for pieces of different levels; non-hull pairs lie in one piece only; one set of heights serves all levels; a triangle common to two pieces does no harm (small class counts members, class j uses triangles without hull edges); class probability >= 0.0439; class sum 800AB; at most 4K^2 big pieces and Sum V <= n + 24K^4; K is chosen from A, α, β before B; induction closes because 2^(1-β) < 1. (b): c <= c/2 + Cη(K).

## Tests
- p1.py EXACT. p1prime.py, p1prime2.py, book.py FLOAT: about 9,700 cycles of 3 to 8 members without hull edges, 0 circles; weak, since members with hull edges gave 0 circles too.
- small.py EXACT: Lemma S 3000, Lemma 2 3000, E with 16 members, Pak's even sub-grids of size 3, 4, 5 free: 0 failures.
- chain.py EXACT: 3,334 thinned chains, 24,275 triangles, up to 4 levels, 0 failures.
- p7.py, p7ex.py EXACT: 3 own sets of four triangles; bodies with m = 6 (8 members, 24 points).
- v.py FLOAT: 47-grid, 277 to 313 overlapping pairs, bound 6.7.
- p8.py EXACT: counterexample above.
## Not checked
P6 beyond its count (same as Theorem V); "where it stops" paragraphs; Fox-Pach-Suk and Kwan-Sah-Sawhney-Simkin at the source; the authors' programs and numbers.
