# REPORT, reader B180: review of helper 2b (one flat set, proof side), 2026-12-24

## 1. Verdict
| claim | verdict | how checked |
|---|---|---|
| L0 (members against dips) | **correct** (constant can be improved: 2N_P instead of 4N_P) | derived again + random exact test |
| L1 (dip identity, also across valleys) | **correct** | derived again + test (1405 dips, 561 across valleys) |
| L2 (decay) | **correct** | derived again + test |
| L3 (where the sign changes) | **correct**; last sentence needs a small repair (3.4) | derived again + test (2234 chords) |
| Theorem A, A', A'' | **correct** as stated (R convex and inside the top region). The remark "covers the regions cut out by two pencils" is **correct after repair** (3.5) | derived again + test |
| E1 (n = 32, also 72) | **correct**; the column "R" is measured only at dip ends (repair 4.1) | given code read and run; own tool on related sizes |
| E2 | **correct**, EXACT | own program, n = 4, 10, 16 |
| E3 | numbers **correct**, EXACT; the side remark "P, P' are planar" is **wrong**, its conclusion stays true (4.3) | own program, m = 10, 20 |
| Consequences (i), (ii), (iii) in part 5 | **correct after small repairs** (section 5) | derived again |
| G1 (a GUESS there) | first step needs a repair; **the bound C n (log R + log Theta) is false as displayed**, even in ONE sign-coherent region with R <= 5.1 (section 6, own, UNREVIEWED) | hand proof + exact family |

The main text (Theorem A) stands. It is a true reduction, not progress towards o(n^2) by itself, and the helper says so.

## 2. Words
As in claim/REPORT.md. W: a P-wall, Y: a P'-wall, w: slope in the chart (s, h), t: height jump, u: top arch, kappa2: height of p + p' of the cell just above W, "dip": W runs below u.

## 3. Proof steps, one by one (all DERIVED AGAIN unless said otherwise)
**3.1 L0.** {h_K <= H} over one column is convex, so u is concave on one interval of s (it may stop inside the column). A side "above a line" or a vertical side cuts out an interval, a side "below a line" removes one: at most sigma + 1 pieces. Right.
- Two consecutive members on a piece have different p, so u leaves one P-cell inside R: a crossing with a P-wall in R. Different pairs give different crossings. Right.
- Each crossing is an end of exactly one dip. A dip containing an end of W n R is incomplete. W n R is one segment (W is one edge of the fan, R is convex), so at most 2 incomplete dips, **also when the wall ends inside R**. Right. An incomplete dip has at most ONE end that is a crossing, so X_P <= 2 D_P + 2 N_P; the text's 4 N_P is safe but not needed.
- "A dip cannot end where the arch stops": there u is the top of the set where h_K(s, .) is smallest, so W <= u there would put W outside the open top region. Right.
- Bottom members and bottom hub sides have kappa2 < 0 (the function still falls there), so none lies in R. The other half of the chart (y3 < 0) and the bottom part are treated by the same theorem after a reflection (factor at most 4 for a whole family). The report should say this once.
- A crossing exactly at a column end, or an arch through a corner of a fan, is removed by a small shift of B; members are strict, so the family stays.

**3.2 L1.** g = image of W is convex with slope kappa1 + kappa2 w_W; it bends by t_Y abs(w_Y - w_W) at Y; kappa2 changes by -t_Y if w_Y > w_W, by +t_Y otherwise. In R: W < u iff g < H. The bend of H is the sum of the valley jumps. So g'(b) - g'(a) = valley jumps + abs Q(a) + abs Q(b). Valleys only add on the right side: nothing goes wrong **across valleys**. The slope of H at a and b is that of the hub sides there. Right.

**3.3 L2, A, A', A''.** The p above W is constant along W, so with one crossing sign kappa2 is monotone on ALL of W n R, between dips too. Dips are connected components, hence disjoint. Only kappa2 of cells above W at points of W n R enters, so R_W is the right number, and the cell below W is never used. No crossing in J is impossible (left side 0, right side > 0), so M is defined and M > rho. A shallow dip has factor <= (lambda - 1)/(lambda + 1) = 1/2 for lambda = 3. Sum gives the bound. A': at most sigma_W dips hold a cut, sigma_W + 1 runs: the stated extra term is right. A'': the roles of P and P' can be exchanged in every step because members of a hub also have different p'. Right.

**3.4 L3.** After the shear, U - (height of W) is concave and D - (height of W) is convex between the two ends of the piece; the four cases are right. For cells without a leftmost or rightmost corner (unbounded cells) the upper and lower chain are still graphs and the proof works unchanged; the report defines the chains only by corners. Repair of the last sentence: "w_Y > w_W at every crossing" says "every piece enters by the upper and leaves by the lower chain" only for walls with at least two crossings; with a single crossing there is no piece with two ends.

**3.5 Repair: regions cut out by two pencils.** The sign formula of P680c 10.4(d) is right (derived again), and those regions are convex. But the top region {kappa2 > 0} is not convex in general, so (pencil region) n (top region) need not be convex and Theorem A does not apply word for word (no problem when all heights p + p' are positive). It is repaired by:
> **Remark A+ (own, UNREVIEWED).** Let C be a convex polygon with sigma sides in the chart in which all crossings have one sign (also those outside the top region). Then Theorem A holds for R = C n (top region).

Proof. The arch lies in the closure of the top region, so its pieces in R are its pieces in C: at most sigma + 1. Along W n C kappa2 of the cell above W is monotone, so the part of W n C with kappa2 > 0 is one segment; again at most 2 incomplete dips. On that part h_K(s, .) increases strictly above W, so W < u iff g < H, and L1, L2 hold. The rest is unchanged. QED

**3.6 Random exact test** (6000 configurations; 5 to 12 points in P and in P', hubs placed so that one wall dips often; rectangles inside the top region): 48774 wall pieces, 42138 of them ending inside, 1405 complete dips (561 across valleys, 73 with both signs, 83 shallow, 1249 steep). No violation of: crossings <= 2 dips + ends, dip identity, L2, monotone kappa2, Sum rho/M <= (1/2) log R_W, 2^(shallow) <= R_W^(sign changes + 1), L3. This is a check, not a proof.

## 4. Examples
**4.1 E1.** Run again: n = 32: 124 members, 28 walls, 224 dips, all steep, identity and decay 224 of 224, bound 716. n = 72 (without grid check): 396, 66, 792, all steep, bound 2210. E4 for n = 32: 93 dips, 0 shallow, 21 steep, 72 with both signs. All as in the report. Remarks:
- "R" in the table is the ratio at the dip ends only. Over all cells of the strips kappa2 lies between 1/4 and 5/4 (up to 1e-10), so R <= 5; the bound changes a little and still holds.
- The grid check of the strips (FLOAT) can be replaced by a proof: for s = 3i + t, 0 <= t <= 1, the points of group i beat those of group i - m by 3m(t + 3m/2 + 1/4) and those of group i + m by 3m(3m/2 - t - 1/4) >= 3/4, up to terms of size about 1e-10. So only walls of group i meet strip i.
- Part 5 (ii) says "M/rho up to 42 at n = 72"; 42 is the median, not the largest value.

**4.2 E2, own program.** n = 4, 10, 16: 2n strict members with all pairs different, n complete dips, one crossing and no valley in each, rho = 1/3, M = 1, kappa2 ratio exactly 1/2, largest/smallest kappa2 above W = 2^n. The lower cells also have positive height. The count "log2 R_W shallow dips" is reached with equality.

**4.3 E3, own program.** m = 10, 20 with m walls: 2m - 2 sign changes on every wall, totals 180, 760; the same after making the heights in a row different (tilt +-1/1000, m = 10), so the vertical walls of the example do no harm (new signs put into a list never lower the number of changes). **Wrong sentence:** "there P, P' are planar". P' lies in TWO parallel planes (x2 = 0 and x2 = 1), not in one. The conclusion is still true and even stronger: B and each half of P' lie in parallel planes, so R11 gives <= 2n for each half, together O(n) members (R11 is quoted, not checked here).

## 5. Consequences (item 4 of part 5), for a sign-coherent region with log R <= L and c n^2 members
- (i) Right, with the error written as O(n (L + 1 + sigma)) (for small L the text's O(nL) is too small). For both fans.
- (ii) Right: Sum rho/M <= L/2 over m dips gives M/rho >= m/L for at least half of the dips.
- (iii) Sum of the changes of kappa2 <= largest kappa2: right. "Typical jump sum about kappa2/n" is right with the LARGEST kappa2 on the wall. With the local value one gets (since 1 - 1/x <= log x) at most (2L/m) kappa2 for at least half of the dips: a factor L is missing if R is large.
- The picture after (iii) is a fair description, with one warning: only ONE crossing per dip must be steep (M is a maximum). "P- and P'-walls cross each other steeply" is not proved for the typical crossing.
- "c n^2 members force at least (c n^2 - (sigma + 1) n)/2 - 6n complete dips": right.

## 6. Own part: suggestion G1 (UNREVIEWED)
**6.1 First step.** In one cell the arch is one line of slope gamma, so if it enters the cell through W and leaves through Y (or the reverse), then abs(gamma - w_W) + abs(gamma - w_Y) >= abs(w_W - w_Y), and one of the two is at least half. PROVED (one line). But "at a member" is not right:
- A member's cell may be bounded on both sides by walls of the same fan. If another wall lies between, the inequality can fail: 180 of 1393 such cases in random exact configurations (check/first_step_of_G1.py).
- Repair: between two consecutive members of a hub the arch crosses both a P-wall and a P'-wall, so there is a cell entered through one fan and left through the other. Use that cell. This loses nothing in the count.
- W and Y need not cross at all: 2390 of 5131 such cells in the same test. So abs(w_W - w_Y) is in general not a crossing angle that occurs along a dip.
- rho uses the slope in the cell ABOVE the wall and a mean over both ends. If the member lies below W, its relative slope is larger than the one in rho by the factor kappa2(above)/kappa2(below), which has no bound. The other end is harmless: apart from log2 R dips per wall, kappa2 at the two ends differs by a factor < 2, so rho >= (slope at this end)/3 (in a sign-coherent region).

**6.2 The iteration does not close.** "members <= C n (log R + log Theta)" is false, even in one sign-coherent convex region.
> **Example (leaning groups).** Take E1 with g = k = f, n = f^2, and replace each point (x1, x2, x3) of P by (x1, x2 - eps x1, x3), eps = 1/(1000 n^2), eta = eps/(100 n). Then every P-wall has positive slope and every P'-wall is horizontal: the WHOLE upper half chart has one crossing sign. All heights kappa2 are positive, R <= 5.1, Theta is about 1/eps = 1000 n^2, and the family has at least n^(3/2)/8 - O(n) members.

EXACT (P-dips and P'-dips: complete dips in the rectangle -1/2 < s < 3g, -1/10 < h < 3, all steep):

| n | members | members/n^1.5 | sign changes | R (cells above walls) | Theta | n(log2 R + log2 Theta) | P-dips | P'-dips | Theorem A bound (better fan) |
|---|---|---|---|---|---|---|---|---|---|
| 9 | 27 | 1.00 | 0 | 3.91 | 8.1e4 | 164 | 18 | 16 | 140 |
| 16 | 60 | 0.94 | 0 | 4.33 | 2.6e5 | 321 | 48 | 45 | 293 |
| 25 | 110 | 0.88 | 0 | 4.56 | 6.3e5 | 536 | 100 | 96 | 518 |
| 36 | 180 | 0.83 | 0 | 4.68 | 1.3e6 | 811 | 180 | 175 | 826 |
| 64 | 425 | 0.83 | 0 | 4.82 | 4.1e6 | 1551 | 448 | 441 | 1740 |

At these sizes members < n(log2 R + log2 Theta). G1 is refuted by the growth n^(3/2) against n log n, which is the hand proof below, not by the table.

Proof (short). Put s = 3i + t.
- *Walls inside group i* of the untilted family are h = t - zeta_l, zeta_l = l^2/(10 k^2 f^2) = l^2/(10 n^2). The tilt replaces s by s - eps h, so these walls move by at most eps = 0.001/n^2 for 0 <= h <= 1 and get slope 1/(1 + eps).
- *Walls between groups i < i'* have height jump 3 eps (i' - i) up to 2 eta f, positive for the left group, so they have positive slope of size about 1/eps. So one sign everywhere.
- *Arch.* Near hub t_b, with delta = t - t_b, q = (t + h)/2 + 1/4 in (1/4, 5/4), and d <= 1/(2n) the distance of h to the nearest row point, it is t - h = (delta^2 - d^2)/(2q) up to the tilt. Its depth reaches 1/(8 k^2 q) >= 1/(10 k^2) = zeta_f, and the row error is <= 1/(4 n^2). The strip between walls l and l + 1 has width (2l + 1)/(10 n^2), more than this for l >= 3. So each of the n hubs meets all f labels of its group except at most a bounded number.
- *Family.* On the side delta > 0, delta grows by at least about 0.22/n per label. Taking every 8th label gives different rows at one hub. For one p, the points at different hubs of the group differ by about 1/k or more in h, so by many rows. Hence all pairs are different: at least n (f/8 - O(1)) members. QED

**6.3 The pattern that defeats it.** Every deep dip here belongs to a horizontal P'-wall and is steep only because of nearly vertical P-walls between the groups. Those walls have tiny jumps (about 3 eps), so they pay the dip identity while kappa2 hardly changes (no cost in log R), and there are n^(1/2) of them for each P'-wall. At the steeper crossing there is no hub side nearby, so there is no "next member" to which the step could be applied again: that is where the iteration stops. **Lesson: one crossing sign + bounded R + polynomial range of slopes still allows n^(3/2) members; no bound of the form n x (logarithms) can hold in such a region.** This does not contradict M3 = o(n^2), and it does not exclude G1 with an extra term of order n^(3/2).

## 7. How to run (folder check/, python3 -I, one process; about 5 minutes used in all)
- walls_and_dips.py: the exact tool (written from the definitions, not from the code under review).
- check_E2_E3.py; random_test_many_dips.py 2 6000 (85 s); random_test.py 2 4000 (few dips); first_step_of_G1.py 3 1500 (22 s); leaning_groups.py f 1/1000 1/100 (f = 3, 4, 5, 6, 8; 9 s for f = 8); leaning_groups.py f 0 0 is the untilted family.

## 8. Not checked
R11, R20, the review B176, and P680 beyond Part 8 (Lemma ST) and Part 10 items 1 and 4, which I read and used. E1 for n = 6, 50 and E3 for m = 40 were not run. The 72 run was made without the grid check.

## 9. Next step suggested
Record Theorem A (with Remark A+) as reviewed once. Do not start G1 in the form n(log R + log Theta). If the route goes on, test every new bound first on the leaning family. The real question it leaves: how many P-dips AND P'-dips can both be steep when neither fan has walls of tiny jump (jump ratio bounded)? The leaning family has heights p.e that are almost equal (jumps about 1e-5/n^3 inside a group, 3e-3/n^2 between groups, against 1/n for P'), so it does not answer this.
