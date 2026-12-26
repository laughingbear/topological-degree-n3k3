# REPORT B179. Review of helper 1a (bundles, build side), 2026-12-24
## 1. Verdicts
| claim | verdict | how |
|---|---|---|
| 1a. Toll lemma | **correct** | derived again |
| 1b. Theorem of part 3, C(n + n^(3/2)(q/M)^(1/2)) | **correct**, one small repair ("general position", 2.7) | every step derived again |
| 2. Window picture | **correct after a tiny repair** (p+p' and b must be different points) | derived again |
| 3. Records 23, 27, 34, 39, 44, 61, 71, 86 for n = 6, 7, 8, 9, 10, 12, 14, 16 | **correct, EXACT** | own program |
| 4. Own question: can q be removed? | **Yes.** Members <= C(n + (nX)^(1/2)) <= C(n + n^(3/2)) without q, X = crossings of P-walls with P'-walls in the window | own proof, PROVED by me, **UNREVIEWED** (part 4) |

If part 4 survives a review, the hard case of 1a ("light walls of one fan with heavy walls of the other") cannot beat n^(3/2) either. What stays open in a window are members where the hub border runs in a direction that walls there also take.
Not checked: the n = 5 value 18 (not in EXAMPLES.txt), table B, the old toll check on 1858 pairs (data not in my folder), the passage from a real cluster to a window.

## 2. Part 3 of the claim, step by step (all derived again, not only read)
1. **Toll lemma.** Jump normal to the wall and slope in [-1,1] give |g1| <= g2. The arc is steeper than every wall, so going up it passes each wall from below: G2 grows by exactly beta, so |G2| >= beta/2 at one end and |G1| >= M beta/2 there; G1 changes by at most beta. Correct (useful for M > 2).
2. **(a) Number of arcs.** The part of a convex border whose outer normal lies in a cone below 180 degrees is connected (also for unbounded D_b). A window with s sides cuts it into at most s + 1 pieces. Cuts at B-walls: each B-wall meets the exposed border at most twice (P680, 3.2), at most 3n B-walls, each cut touches two hubs. So A <= C(s) n. The theorem is about one chart; for both charts apply it twice.
3. **(b)** Arc: x1 is a function of x2 with slope <= 1/M; wall: x2 is a function of x1 with slope <= 1. So the height above the line of the wall strictly increases along the arc: at most one crossing, from below. A P-wall is one segment per pair of cells. Correct.
4. **(c)** Along W to the right G_b has slope G1 + sG2 <= -(1-1/M)|G1| on both sides of W (both sides belong to the arc). So z is the left end of W ∩ D_b, and one hub gives at most one such point on W, also when it has several arcs. At z' the hub b' is exposed, so h_K = b' >= b there and G_b(z') >= 0. The slope growth of G_b along W is that of h_K, the same for all b, and the intervals [z,z'] do not overlap. Correct.
5. **(d)** h_P = p.y on W. A P'-wall that crosses W in U meets U, so its slope and jump are covered by the hypotheses; at most n - 1 crossings. Walls that end cause no loss, since only crossings with W are counted. Correct.
6. **(e), (f)** The constants are right: (1-1/M)(M/2-1) >= 3M/16 for M >= 4, 32/3, 32. Short arcs hold at most (k+1)A members, not kA, if k is not whole; harmless. If no P'-wall meets U, take q = 0; if no P-wall meets U, there are at most A members.
7. **Repair: general position.** Moving P itself to general position can create new short walls (a corner of the fan where 4 walls meet splits) with slope outside [-1,1] or a tiny jump, and then J and q change. Do not move P and P' separately point by point. Move the points of B a little, and P' as a whole by a linear map close to the identity. This keeps both fans combinatorially, keeps a finite family of strict members, and changes slopes and jumps by as little as one likes.
8. **May q use walls that merely meet the window?** Yes. A wall is straight and has one slope and one jump, so only "meets U" matters. It is even wasteful: J may be the smallest g2 of a P-wall that a counted arc crosses.
9. **Easy sharpening.** In (d) the total growth is (p'_end - p'_start).(1,s) <= S' = largest |difference in x1| + |difference in x2| between two points of P' with cells in U. So q n may be replaced by S'/J. Hence a different scale of the two fans is harmless even in 1a's version; only unequal jumps inside one fan could matter.
10. **Known families of size n^(3/2).** Turned grid (walls of slope +1 and -1, equal jumps, round caps of radius about c/n^(1/2)): members with border slope >= M number about n^(3/2)/M, below the bound n^(3/2)/M^(1/2). With one fan A times heavier: about n^(3/2)A^(-3/4)/M. "2n" pattern: covered by the term n. No conflict. (Hand calculation.)
11. FLOAT test on made-up bundles with light level walls and heavy slanted ones (check_arcs.py, make_bundles2.py): both inequalities hold in all cases. Smallest ratio left side / right side at M = 20: toll 1.17, interval 2.14.

**Window picture.** The affine piece of f through an inner point of its cell supports the convex f, so it is <= f on the window. The same for g and h_B = max of the hubs. At x with one highest piece of each kind and f + g = b, the direction (x,1) has its maximum over (P+P') ∪ B exactly at p+p' and b. This is an edge if p+p' and b are different points (a tiny shift of b repairs the other case). Correct.

## 3. Records (EXACT, whole numbers)
`python3 check_members.py claim/EXAMPLES.txt` (0.1 s). For each member, the directions y with y.(p+p') = y.b form a plane; the program cuts out in it the open cone of wanted directions with whole numbers, takes an inner y and tests it. All 8 families PASS: every listed triple is a member, the three kinds of pairs are all different, the sets have n, n, n different points.
Control (control.py): the test accepts only 56, 62, 85, 97, 114, 172, 197, 256 of all n^3 triples, so it does reject. For n = 6 to 16 table A also satisfies f0(K) = X + 2n - 2, as it must when all points are corners. The families are lower bounds; I did not test whether they are largest.

## 4. Own result: q can be removed (PROVED by me, UNREVIEWED)
**Theorem S.** Setting of part 3 of the claim: convex window U with a bounded number of sides (or the whole chart), all walls of both fans that meet U have slope in [-1,1]. Let X = number of crossings of P-walls with P'-walls in U. Then for M >= 7 a family has at most **C(n + (nX)^(1/2)) <= C(n + n^(3/2))** members in U at which the hub border has slope at least M. No condition on jumps.

Proof. Left arcs only (reflect). There are A = O(n) steep left arcs, pairwise disjoint (shrink them a little at their ends). beta_a = sum of g2 over all walls of both fans crossed by a.
*Cells of an arc.* By 2.3 an arc a passes through cells c_1, ..., c_t of P' in this order from below, each once. Its *own walls* are the P'-walls between c_j and c_(j+1).
*Good and bad.* Let a be an arc through c. It crosses c *fully* if it enters through a lower wall and leaves through an upper wall. The full arcs in c are cuts of the convex set c ∩ U, so they are ordered from left to right, and their lower and upper walls move monotonically. Call (a,c) **good** if a crosses c fully, there is a next full arc a+ to the right in c, a+ uses the same lower and the same upper wall as a, and no other arc has a piece in c between a and a+. Otherwise **bad**; (a,c_1) and (a,c_t) are always bad.
*Number V of bad pairs.* Pairs where a has an end in c: at most 2A. Full arcs in c that are bad: one last one, at most (number of walls of c) changes of the wall pair, and at most one for each arc piece with an end in c. Sum over c: **V <= 4A + 7n**, because the P'-fan has at most 3n walls.
*Intervals.* Let a cross the P-wall W at z, and let z' be the next point to the right on W where some steep left arc crosses W. If there is none, (a,W) is *last*; there are at most 3n last pairs. Otherwise I(a,W) = (z,z'). For fixed W these intervals are disjoint.
*Step 1: W cannot stay in good cells.* Let z lie in c_s and (a,c_s) be good. Then W enters the region R of c_s between a and a+. R is bounded by a, a+ and pieces of two own walls, and contains no arc. W cannot meet a again. If it meets a+, then I(a,W) ends. If it leaves through the upper own wall (the lower one is the same), it enters c_(s+1) between a and a+. If (a,c_(s+1)) is good, its next arc is a+ again: a+ crosses that wall and so has a piece in c_(s+1), and any other candidate crossing the wall between a and a+ would have a piece in R. So W is in the region of c_(s+1) between a and a+, and so on. Hence, as long as W meets only good cells before z', **it crosses only own walls of a**, each at most once, and h_K gains slope at most 2 beta_a on I(a,W).
 But part 3 (c) needs a gain of at least (1-1/M)|G1(z)| >= (1-1/M)(M/2-1) beta_a, which is > 2 beta_a for M >= 7 (beta_a > 0 since W is crossed). Contradiction. So W reaches a bad cell c_j of a inside I(a,W), and before that it crosses at least |s-j| P'-walls.
*Step 2: count.* Let a have f members of the family, with different p and different p'. Between members i and i+1 choose a P-wall W_i; these f - 1 walls are different. If s_i is the number of the cell of P' where a crosses W_i, then number(p'_i) <= s_i <= number(p'_(i+1)), so s_i < s_(i+2): each value occurs at most twice. Let m of the pairs (a,W_i) be not last, v = number of bad cells of a, X_a = number of P'-walls crossed by all W on I(a,W). At most 2v(2r+1) of the W_i start at distance <= r from a bad cell. With r = floor(m/(8v) - 1/2) this gives X_a >= m²/(32v) if m >= 8v. So **m <= 8v + (32 v X_a)^(1/2)**.
*Step 3: sum.* The intervals are disjoint on each W, so the sum of X_a is <= X. By Cauchy-Schwarz the members on left arcs are at most A + 3n + 8V + (32 V X)^(1/2), with V <= 4A + 7n = O(n) and X <= 3n². QED

This answers question 4 of the brief: a payment by a foreign P'-wall forces all walls W it serves into one cell of a. If many W do this, they must cross the own walls of a in between, and that costs about f² crossings per arc.

**Corollary 1 (every M > 1).** The map (x1,x2) -> (x1 + t x2, t x1 + x2), |t| < 1, keeps the slope range [-1,1] and moves any chosen direction outside it to the vertical. The directions of slope at least M are covered by about log((M+1)/(M-1))/log(4/3) + 1 classes, and each becomes "slope >= 7". So Theorem S holds for every M > 1 with the factor C(1 + log(1/(M-1))).
**Corollary 2 (gaps between wall directions).** Let S be an open sector of directions that no wall meeting U takes. A linear map takes the complement of S to [-1,1]. So members with border direction in S, away from its edges by a relative distance d, number at most C(1 + log(1/d))(n + (nX)^(1/2)). This needs no bundle. Test: for two planar sets (all walls in two directions) every border direction lies in a gap, and one gets the known bound R12 up to the logarithm for directions very near the walls.
**Corollary 3 (many windows).** With R disjoint windows, each with its own frame: the sum is <= C(Rn + (Rn)^(1/2) n), so o(n²) as long as R = o(n).
The parallelogram model at the end of P682c part 8 (about X/2 members, X much larger than n, hubs steep to nearly parallel walls) is therefore impossible in M3 when it lies in one such window.

**Tests.** (i) check_cells.py (FLOAT): the planar part (good and bad cells) alone, 1500 random pairs of fans with upright segments as arcs, 79,722 wall pieces, 26,079 starting in a good cell: no foreign wall is ever crossed out of a good cell; the number of bad pairs is at most 0.48(4A+7n). (ii) Made-up bundles: every one of the 173 pieces at M = 7 and 91 at M = 20 starts in or reaches a bad cell, as claimed. These bundles have short arcs (at most 4 members), so this is a weak test of the full theorem.
**Where a reviewer should look:** Step 1 (that a+ stays the same arc from one good cell to the next) and the count of V.

## 5. What does not work, or is not shown
- Nothing is claimed for members whose hub border runs in a direction that walls in the same window also take (within a small factor of the width of the wall cone). That is now the open part of "bundles".
- Many windows: useless when n or more windows are needed. The transfer from AE13's clusters to windows was not checked.
- M3 only: h_P linear on P-walls and hubs affine are used. For (2C) with bent walls the argument has to be redone.

## 6. Next step I suggest
1. An independent review of Theorem S; it replaces part 3 of 1a and makes the build plan "light P, heavy P'" pointless.
2. Then combine Corollary 2 with R16/R17: in a bundle, only members whose border runs inside the narrow cone of the walls remain. Stretch the window until the walls spread out, and ask how many windows are needed.

## 7. Files (all in /home/claude/pre-round-14/B179), about 2 minutes of computing, no program running
check_members.py, control.py (exact); check_arcs.py, make_bundles.py (first try, gave almost no steep arcs), make_bundles2.py (`python3 make_bundles2.py 6`), check_cells.py (`python3 check_cells.py 1500`); NOTES.md.
