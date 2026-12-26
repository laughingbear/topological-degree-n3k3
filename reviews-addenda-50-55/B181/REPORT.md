# REPORT B181: review of Theorem S (walls, cells and hub borders in the plane picture)
Reader B181, 2026-12-24. I did not write the claim. Everything below is my own check; my own proofs are UNREVIEWED.

## 1. Verdict
**PASSED: Theorem S is correct.** I found no wrong step and no gap that needs a new idea. Four small points should be written into the text (part 4): the downward case of Step 1, the bound X <= 3n^2, what "relative distance" means in Corollary 2, and the remark on two planar sets in Corollary 2.
- Theorem S: **correct** (small repairs to the wording, part 4).
- Corollary 1: **correct**.
- Corollary 2: **correct once "relative distance d" is defined** (repair below). Its test remark is **correct only in part**: it does not give all of R12.
- Corollary 3 and the parallelogram remark: **correct**.
- Tests (part 5 of the brief): the theorem gives the right order n^(3/2) for the grid families and never claims less than occurs. The 1a examples are not covered: their walls point in all directions, so no window fits.

Where I use part 3 of 1a-REPORT (B179 found it correct): (a) A = O(n) steep left arcs per window. I rely on it without checking it again. The toll lemma, (c) and (d) I derived again, because Theorem S rests on them.

## 2. Statements with status
Setting: chart (x1,x2,1). U is a convex window with boundedly many sides. Every P-wall and P'-wall that meets U has slope in [-1,1]; the jump of a wall (the change of the gradient when it is crossed upwards) is (g1,g2) with g2 > 0 and |g1| <= g2. A = number of steep left arcs (exposed pieces of the border of a hub region D_b, with G1 < 0 and |G1| >= M|G2|). V = number of bad (arc, P'-cell) pairs. X = number of crossings of P-walls with P'-walls in U.
- **S (explicit form), PROVED by the finder, CHECKED by me step by step (derived again).** For M >= 7, the members on steep left arcs number at most A + 3n + 8V + (32 V X)^(1/2), with V <= 4A + 7n. The same holds for right arcs (reflect x1). So the count is at most C(n + (nX)^(1/2)) <= C n^(3/2).
- **S+ (stronger form; the same proof; my remark, UNREVIEWED).** Step 2 uses only this: the members on one arc have different p and different p'. Distinct pairs between different hubs are never used. So the bound holds for Sum over steep left arcs of f*_a, where f*_a is the longest chain of members on arc a whose p are all different and whose p' are all different.
- **Threshold.** The proof needs (1 - 1/M)(M/2 - 1) > 2, that is M > (7 + 41^(1/2))/2 = 6.70... (EXACT). So M = 7 is the first whole number that works.
- Corollaries 1, 2 (with the repair) and 3: correct, see part 3.

## 3. The check, step by step (D = derived again by me, R = only read)
**Background from part 3 of 1a.** Toll lemma: D. (c): D. Here the slope of G_b along W at a point of the arc is (G1,G2).(1,s) <= -|G1| + |G2| <= -(1 - 1/M)|G1|. Both one-sided gradients at z give the same slope, because the P-jump is normal to W. (d): D, since |g1' + s g2'| <= 2 g2'. (a), that A = O(n): R (B179).

**"2.3": an arc meets each cell once, from below (D).** A steep arc is a graph x1 = phi(x2) with |phi'| <= 1/M. Its tangent meets every wall jump with (tangent).(g1,g2) >= (1 - 1/M)|G1| g2 > 0. So it crosses each wall line once, always upwards. Inside U the cell is cut out by such half-planes (the sides of U are automatic for an arc inside U). Each half-plane gives an upward or a downward ray of the arc's parameter, so their intersection is one interval. The same holds for P-cells.

**Good and bad, the region R (D).** Full arcs in c are disjoint cuts of c ∩ U. They are ordered by the x1 of their entry points on the lower chain, which is a graph over x1. When (a,c_s) is good, a and a+ use the same lower wall and the same upper wall. So R is bounded by a, a+, one segment of the lower wall and one segment of the upper wall, and R lies in U because U is convex.

**Step 1 (brief item 1).**
- *W enters R at z*: D (just to the right of z, W lies in c_s, right of a, left of a+).
- *W meets a only at z*: D. W meets the border of the convex set D_b at most twice. At every point of a, moving right along W lowers G_b, so no point of a is an exit point.
- *W meets a+*: then that point is z', because R holds no other arc piece: D.
- *W ends inside R*: then no z' exists on W, so (a,W) is last. That is at most one pair per P-wall: D.
- *W leaves U*: impossible from R, because R lies in U. Later, outside the good cells, leaving U makes (a,W) last: D.
- *Up into c_(s+1)*: D. Let a'' be the next full arc of c_(s+1) after a. It uses the same lower wall (because the pair is good). If it crossed that wall left of a+, it would have a piece in R. If it crossed right of a+, the piece of a+ in c_(s+1) would lie between a and a''. So a'' = a+, the region of c_(s+1) between a and a+ is again of the same kind, and W enters it.
- *Down into c_(s-1) ("W going down")*: the claim says only "the lower one is the same". The argument is the mirror image: D (written out in part 4).
- *No turning back*: W and a wall are two straight segments, so they cross at most once. Hence W crosses the cells monotonically, all upwards or all downwards: D.
- *Gain in good cells*: at most 2 x (sum of g2 over the own walls crossed) <= 2 beta_a. For M >= 7 this is below (1 - 1/M)(M/2 - 1) beta_a, and beta_a >= g2(W) > 0. So a pair (a,W) that is not last reaches a bad cell c_j before z', after crossing at least |s - j| own walls: D.

**Count of V (brief item 2): D.**
- Pairs where a has an end in c: at most 2A. These include (a,c_1) and (a,c_t).
- Bad full arcs in c, for three reasons. First, the last full arc: at most one per cell, and there are at most n cells, since c ∩ U is convex and so connected. Second, a change of the wall pair: at most (number of walls of c), which sums to at most 2 x 3n. Third, a non-full piece lying between a and a+: such a piece has an end in c, so the sum is at most 2A. (A full piece in between would contradict "next".)
- Total: V <= 4A + 7n, exactly as claimed.

**Step 2 (brief item 3): D.**
- The members on a have different p and different p'. The arc meets P-cells in order, once each, so there is a P-wall W_i between members i and i+1. These walls are all different, because the arc crosses each wall once.
- n(p'_i) <= s_i <= n(p'_(i+1)) < n(p'_(i+2)) <= s_(i+2). So s is nondecreasing and s_i < s_(i+2): each value occurs at most twice.
- At most v(2r+1) cell numbers lie within distance r of a bad cell, so at most 2v(2r+1) of the W_i start there. Take r = floor(m/(8v) - 1/2). Then 2v(2r+1) <= m/2. The remaining at least m/2 walls each cross at least r + 1 > m/(8v) - 1/2 walls. So X_a >= m^2/(16v) - m/4 >= m^2/(32v) when m >= 8v. Hence m <= 8v + (32 v X_a)^(1/2).
- For fixed W the intervals I(a,W) are disjoint, since they run between consecutive crossings. So each crossing of W with a P'-wall lies in at most one interval, and Sum_a X_a <= X.

**Step 3: D.**
- Last pairs: one per P-wall, at most 3n.
- Cauchy-Schwarz gives Sum (32 v_a X_a)^(1/2) <= (32 V X)^(1/2).
- X <= 3n^2 holds because a P-wall meets each convex P'-cell at most once, so it crosses at most n - 1 P'-walls. The text should say this.

**Corollary 1: D, correct.**
- (x1,x2) -> (x1 + t x2, t x1 + x2) sends slope s to (s + t)/(1 + ts). This is tanh-addition: it fixes the slopes +-1 and keeps [-1,1].
- On u = 1/slope it is again tanh-addition. So the directions with |slope| >= M form an interval of hyperbolic length log((M+1)/(M-1)), and one class "|slope| >= 7" has length log(4/3). The number of classes is as claimed, and so is the factor C(1 + log(1/(M-1))).
- A linear change of chart is a linear map of R^3 applied to P, P', B. It keeps members and families, and it keeps the window convex with the same number of sides.

**Corollary 2: correct after a repair.**
- Any closed arc of directions can be sent to the slopes [-1,1] by a linear map, because the linear maps act 3-transitively on directions.
- "Relative distance d" must be defined so that it does not depend on the frame. For example: after the map, the members counted have |1/slope| <= 1 - d. Then the number of classes is about log(2/d)/log(4/3), which gives the factor C(1 + log(1/d)).
- Test remark: the walls of a planar set are concurrent. They run through the image of the plane's normal, so they are parallel only in the chart that puts both normals at infinity (third axis = nu x nu'). Even then the bound covers only members whose border direction is d-away from the two wall directions, with a factor log(1/d). It does **not** recover R12 for borders nearly parallel to the walls. The text says "up to the logarithm for directions very near the walls", which is right but should say plainly that R12 is not recovered.

**Corollary 3: D, correct.**
- Sum_i C(n + (n X_i)^(1/2)) <= C(Rn + (R n X)^(1/2)) <= C(Rn + (3R)^(1/2) n^(3/2)), since Sum X_i <= X <= 3n^2 for disjoint windows and A = O(n) in each window.
- This is o(n^2) when R = o(n).
- Parallelogram remark: X/2 <= C(n + (nX)^(1/2)) forces X = O(n). So that model cannot hold with X much larger than n, provided its hub borders are steep in the window's frame (or outside the wall sector by a fixed gap, by Corollaries 1 and 2).

## 4. Repairs (wording only) and what does not work
1. **Step 1, downward case**, to be written out. Let (a,c_(s-1)) be good, and let a' be the next full arc of c_(s-1) after a. It leaves c_(s-1) through the same upper wall as a, which is the lower wall of R. If it crossed that wall left of a+, it would have a piece in R. If it crossed right of a+, the piece of a+ in c_(s-1) (a+ enters c_s through that wall, so it comes from c_(s-1)) would lie between a and a'. So a' = a+.
2. **Step 3**: add one line saying why X <= 3n^2 (see part 3).
3. **Corollary 2**: define "relative distance" in a frame-free way (see part 3). Say that R12 is not recovered near the wall directions. Say which chart makes the walls of the two planar sets parallel.
4. **Arc ends**: exposed arcs of different hubs can meet only at end points, where b = b' = h_K. Shrinking them keeps every member.

What the theorem does not do:
- It counts only members whose hub border is steep (or, by Corollaries 1 and 2, outside the wall sector by a fixed gap) in one window. Members whose hub border is nearly parallel to the walls (the true "bundle" members) are not touched.
- The constant is large. On the grid at M = 7 the bound is about 100 times the count.
- The 1a examples could not be used as a test: their walls point in all directions, so no window with a missing sector carries the members.

## 5. Computer check (FLOAT; all runs in code/, about 2 minutes of computing; no program running)
`code/plane_check.py` builds real plane pictures from P, P', B in R^3 (window [-1,1]^2). Each hub region is cut out by all n^2 half-planes, and exposure is tested against all hubs. For every steep left arc it tests:
- T0, the toll lemma;
- T1, each cell met once and every wall crossed upwards;
- T2, Step 1: from a good cell, W crosses only own walls of a, in order, until a bad cell or its end, and reaches a bad cell before z' (with the distance bound);
- T3, V <= 4A + 7n;
- T4, the per-arc bound m <= 8v + (32 v X_a)^(1/2), and each s value used at most twice;
- T5, the total Sum f*_a <= A + 3n + 8V + (32 V X)^(1/2), testing the stronger form S+;
- T6, the gain in part 3(c).

| configurations | runs | pairs starting in a good cell | walls crossed from good cells | violations |
|---|---|---|---|---|
| fanned walls, P'-jumps equal or log-normal (spread e^2), greedy random hubs, M = 1.5, 3, 7 (run1.json) | 24 climbs, 1080 configurations | 1 | 1 | 0 |
| same with rows of side-by-side hubs (run2.json) | 18 climbs, 810 configurations | 0 | 0 | 0 |
| rotated grid (the exact M3 model of P680 part 1), wall slopes +-0.95 or +-0.5, n = 40, 56, 80, M = 1.2, 2, 4, 7 (run_grid.json) | 12 | 85 | 170, all own walls of a, in order | 0 |

- The random runs are a weak test of Step 1, because hubs placed at random almost never sit side by side in one cell. The grid is the real test there.
- Even at M = 1.2, where the toll argument does not apply, W never reached z' inside good cells in these runs.
- **Grid families (brief item 5):** the bound has the right order and is never below the count. Rotated grid, n = 80, rho = 4, 36 hubs, X = 5227, at M = 7: Sum f* = 31 against a bound of 3054.7. At M = 1.2: 119 against 4540.1 (the formula is proved only for M >= 7, but it still holds there).
  - In general, the grid family of Corollary 5 has n^(3/2)/4 members, and those with steep borders number about n^(3/2)/M. Theorem S gives C n^(3/2) with X of order n^2, so the order is right and the constant is loose.
- **1a table A (EXACT arithmetic on 1a's numbers):** members / (n + (nX)^(1/2)) = 1.41, 1.36, 1.30, 1.42, 1.30, 1.32, 1.33, 1.22, 1.17 for n = 5, ..., 16. The theorem does not cover these (no window), but whole families behave like C(n + (nX)^(1/2)) with C about 1.4. That is a GUESS-level hint in favour of a global version.

How to run again:
`python3 -c "import sys; sys.path.insert(0,'code'); import plane_check as pc, numpy as np; P,Q,B=pc.grid_config(80,4.0,np.random.default_rng(80)); print(pc.analyse(P,Q,B,7))"`
For the climbs: `climb_hubs.climb(n, M, seed, trials, gmax=..., sig=0.6, heavy=...)` and `climb_hubs.climb_rows(...)`, with the seeds as in the run files (run1: seed 100*s + int(10M) + int(heavy); run2: 1000 + the same).

## 6. Next step I suggest
1. Write the four repairs into the claim. Then Theorem S can go into the ledger as PROVED (1).
2. Use S+ (no distinctness across hubs is needed). It may combine with R16/R17: for every crowded place that is not a bundle in the strict sense (hub border outside the wall sector), the members are now C(n + (nX)^(1/2)) per window. What is left of O-A is exactly the members whose hub border lies inside the wall sector, that is, borders nearly parallel to both fans.
3. Corollary 3 needs R = o(n) windows. The next question is whether the windows of the nested-ring picture (P682 part 7) can be covered by o(n) frames, or whether the windows can be weighted so that Sum (n X_i)^(1/2) stays o(n^2).
