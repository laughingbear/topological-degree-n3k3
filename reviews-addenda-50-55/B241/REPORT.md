# B241 REPORT: cold reading of claim T1 (and T2)

## (1) Verdict in five lines
1. Claim T1 is CORRECT as stated, constant 19 included. I re-derived every step by hand and found no wrong step.
2. Three places are not written out in the text. I have filled them in: lines with no cell of index <= m(b) (step 2), why the right side of D_b is one arc (step 3), and the range of m in step 7.
3. The third one matters for the constant. Hubs with m(b) = a have no right end, so m takes only a values. Without this the sum is 13aR + R, and the constant becomes about 19.3.
4. Corollary T2 is CORRECT (members stay members when points are deleted, plus Hoelder). The "not covered" remark (only B flat) is a remark, not a claim. I did not check it.
5. My own exact tests found 0 violations of (2a), (2b), the per-hub bound R + 2d(m) and the per-m bound a'. The control with P' not flat fails, as it must. No counterexample.

## (2) Step-by-step table
| step | verdict | reason (derived by me unless said) |
|---|---|---|
| general position | CORRECT | A member edge [c, b] has a direction where only c and b are highest. Then c = p + p' with p, p' the only highest points of P and P'. So members are strict and survive small moves of P, B, and of P' inside its plane. Moving P' and B by the same vector keeps M3. |
| 0 rows | CORRECT | With p' = (0, p'2, p'3), y.p' = x2 p'2 + p'3. Its maximum is convex and piecewise linear in x2, so the cells are horizontal strips, at most a' of them. The other chart works the same way. |
| 1 index | CORRECT | On a line, y.p = alpha x1 + const, so the cells come in order of alpha. b − K has slope b1 − alpha_i, which is concave in x1. This needs b1 != alpha_i (generic). |
| 2 reach, (2a), (2b) | CORRECT | Just right of v every hub is below K, so v ends a component of D on the line. [tau_m, v] lies in D_b and contains change-over points m..c−1. Extra case: if the line has no cell of index <= m, these points are at minus infinity. Only one component can be unbounded to the left, so disjointness still holds. Matches Lemma 2 of route 4 (P688). |
| 3 full crossings | CORRECT (one sentence added) | Visible pieces per chart are O(N): B-wall points (<= 2 per B-wall, Lemma 3.2, which does not depend on the convention), top and bottom points, equator points (<= 2 per D_b). Partial crossings are <= 2 per piece, with one member per (b, row). Outer rows give <= 2N. Added: D_b in a chart is a closed convex polygon. If one horizontal section is unbounded to the right, then (1,0) is a recession direction and every section is. So the right side is one graph over all heights. |
| 4 average reach | CORRECT | Integrate (2a) over each interior row and add up the rows: at most aa'. Markov's inequality, then integer reaches: some point has reach <= R. f <= aa' gives R >= 1. |
| 5 one hub | CORRECT | The members have different p, so at most R lie in I_b. Each other one needs a crossing of a wall between I_b and its outside, inside its own row. bd D_b meets a straight wall at most twice. The walls in a chart are <= edges of conv P <= 3a − 6, and each cell is counted for R values of m, so the sum of d(m) is <= 6aR. |
| 6 same m | CORRECT | A full right piece meets every line of its row. Then (2b) allows at most one per row, so <= a' per group. |
| 7 sum | CORRECT WITH REPAIR (wording) | min(x, y) <= sqrt(xy) and Cauchy-Schwarz. m runs over 0..a−1 only, because m(b) = a means b − K rises on every line and has no right end. So the sum is aR + 12aR = 13aR. Then f^3 <= 104 (aa')^2 N, f <= 4.703 ..., and times 4 this is 18.81 <= 19. |
| T2 | CORRECT | sum of a'_i^(2/3) <= k^(1/3) (sum of a'_i)^(2/3) |

## (3) Repairs in full
- Step 2: add "if no cell of index <= j meets the line, put the change-over point j at minus infinity. At most one component of D on the line is unbounded to the left, so (2a) and (2b) still hold."
- Step 3: add "D_b in the chart is a closed convex polygon. If one horizontal section is unbounded to the right, then all are. So the right side is one graph over the heights."
- Step 7: add "hubs with m(b) = a have no right end, so m takes the a values 0, ..., a − 1."

## (4) Computations (own code, exact, in this folder)
- `t1check.py MODE n seed [S= T= nb= rho= tilt=]`. It uses exact fractions. It sweeps horizontal lines (S per interior row) and finds the interval of each D_b on the line, the right and left ends of the components of D, the P-cell, and the reach. It tests reach >= 1, (2a) and (2b). A full piece S(b, j) counts as present when b has a visible right end at every sampled height of row j (the sampling is the only part that is not exact). On these pieces it builds a greedy family. It checks every family member with an exact edge test in conv((P+P') u B). Then it tests steps 4 to 7, including R + 2d for every window length 1..a, with d taken from the corner degrees of conv P.
- `batch.sh` (log `batch.log`): grid (paraboloid P tilted by T = 0, 20, 200; 60 disc hubs) and lattice. Further runs: `lattice 40 1 S=8 T=1|10|40 rho=3`.
- Results: about 3500 lines, 0 violations of anything. The largest family is 60 (a = a' = 40, N = 25), which is 0.032 of the bound: the examples do not stress the final bound. In the step 5 test the worst ratio is 0.15.
- `members_check.py 14 1 2 3 6`: all 51 triples seen by the sweep are exact edges, out of 61 exact members.
- Control: `tilt=10..30` (P' not flat). Reach <= 0 appears in 11 of 12 runs, up to 61 times. The test can fail.
- Runtime: each run takes under 10 s; `python3 -I`.

## (5) Not checked
- The "not covered" remark and P680b Lemma 1: only read.
- Full pieces and visibility are sampled, not computed exactly. The wall count uses corner degrees of conv P as an upper bound.
- No search for examples near the bound. No example of mine comes close to (aa')^(2/3) N^(1/3).
- The case T = 0 (P coplanar) is degenerate for my degree count: it gives d = 0, which only weakens that test.
