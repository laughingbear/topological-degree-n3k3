**K: CORRECT AFTER REPAIR (two sentences; the core steps 1-5 are right). K2: CORRECT (small wording). No gap in either proof; three side sentences are false as written (R1, R2, R4 below).**
State: finished 12-26, 00:35 PT. Cold reader B519, every step re-proved by hand. One small EXACT check (`chk.py`). My own additions are UNREVIEWED. Read: CLAIM, P985, P983, sheet P980, and for the comparison P2/PROOF.md section 3-5 (not in material/). Not B518. (2C) stays open.

## Theorem K
| Step | Verdict |
|---|---|
| 1, ranks to distance | CORRECT. Sum of box widths <= 2 M0 x length, so <= C M0 n/K wide boxes for b, and the same for the hubs of each a. Tameness is not used. Two directions are enough. |
| 2, pairs (a,a') | CORRECT. Sum deg^2 >= c1^2 n^3; the pairs a = a' add only n^2. b -> x -> b' is one-to-one on labels, so repeated points do no harm. |
| 3, share of mass | CORRECT. Pair measures have marginals <= mu_n; this and "lies on the graph" survive the weak limit, and no mass is lost (compact). |
| 4, no atom | CORRECT. The partner count is right: with a' fixed, (a',b') fixes x, then (b,x) fixes a, so each pair (b,b') is used by one a. Sum over a' gives L(ball) <= (1/c') sup mu(ball 3Cr), which goes to 0. |
| 5, uncountably many psi | CORRECT, justified. mu has no atom, so the common set is uncountable; one of countably many pairs of compact pieces holds infinitely many common points; analytic arcs then share a piece, which contains a piece I from a countable list. Uncountably many psi over countably many (j,k,I): one class is uncountable. No measurability is needed. |
| 5, short chords | CORRECT. An uncountable set contains psi_0 as a limit of others in the set. Chord -> tangent needs A_j compact, without double points, with nonzero speed (cut at the isolated points of speed 0). The paths of u + tz are straight. At most one point of J has u + tz = 0. |
| Closed strictly convex curve | CORRECT, corners allowed. If ratio < 1 with centre c outside, three common points give near points x1,x2,x3 and far points y1,y2,y3 = the same triangle enlarged from c. The middle near point is on the c-side of its chord, so the middle far point is too; convexity wants it beyond. c inside: none; c on the curve: one; translations: same argument. |
| Contains S2; needs 2, not 6, directions | CORRECT |

**R1 (needed). "Affine maps change nothing" is false for the angle.** An affine map that depends on n can press two fixed directions together. EXACT example: Q_b = (b/n, k(b/n)^2), k = n^-4, D_x = (x/n, 0), s = 1, P_a = (a/n, 0). All n(n+1)/2 triples (a,b,a+b) are near with M0 = 1 in the fixed directions (1,0) and (1,1) (210, 820, 3240 triples at n = 20, 40, 80), and after y -> y/k the points lie on a fixed parabola. So K read with directions fixed BEFORE the map is wrong for arcs whose curvature goes to 0. *Repair:* "near in two directions at angle >= 30 degrees **measured after the affine map**". The corollary has this for free: Theorem C holds for every e with one constant, so e may depend on n. (Direction (0,1): 39, 79, 159 triples, so the example is no family.)

**R2 (wording). Clusters along a curve:** mu is not "that same limit" (clusters have different sizes) but mu <= C x that limit. This still gives no atom and the same arcs. Conclusion CORRECT.

**R3 (shorter and stronger step 5; UNREVIEWED).** The path argument can be avoided. An analytic arc that is not straight is, up to countably many points, a countable union of short strictly convex arcs. So assume only **(ii') mu is carried by countably many strictly convex arcs of any smoothness.** Finitely many of them carry all but c/4 of mu, so one compact arc A_j has a small neighbourhood U whose b's carry a fixed share of the triples, and U can be chosen with as little mass off A_j as we like. Keep only the triples with b in U; then b' is in U too. Steps 1-4 give uncountably many psi with infinitely many z in A_j and psi(z) in A_j. For psi not 1 at most 2 are possible. Contradiction. No analyticity is needed, and the pinched C^1,1 limits of P2 are included.

**R4. The sentence after "Limit form" ("curves other than lines do not have this") is FALSE for smooth curves that are not analytic.** Take E = all sums of e_j v_j, 0 <= e_j < 4^j, v_j = L_j (1, h_j), with L_j falling very fast and h_j = L_j^j, and mu the uniform measure on E. mu has no atom and E is not on a line. Points that first differ at digit j have a chord of slope about h_j, so by Whitney's extension theorem (memory) E lies on a smooth curve. Every translation by a sum of d_j v_j, d_j in {0,1}, carries a share >= product(1 - 4^-j) > 0.68 of mu into mu: uncountably many psi. K is not touched (E is on no strictly convex arcs), and this is not a dense near system: L would also have to satisfy L(ball r) <= C sup mu(ball 3Cr), and here the 0/1 translations are far too few. *Repair:* keep that inequality in the limit form; it is stronger than "no atom". The list of "only survivors" must then include such many-level sets on smooth curves until the inequality rules them out (GUESS: it does, because bounded doubling allows only boundedly many levels).

## Corollary for families (b1 = 0, t = 1, |a2| <= 1/2, no uphill direction)
CORRECT, given Theorem C of P983. s_a = 1 - a2 lies in [1/2, 3/2]. Take M0 so large that at most half of the c n^2 members fail in the two directions together. b's outside the share only shorten gaps. The grid theorem and the sum theorems are indeed not used.

## Theorem K2
- **(1) Local Step 0: CORRECT.** Per (a,i) and direction: <= 2M0 end b's of the cluster (their box may leave it), <= 2M0 g/K wide boxes, <= 4M0 hubs at the ends of the interval, O(M0 g/K) wide hub boxes. Total loss O(M0 n^2/g + M0 n^2/K). So first K, then g large against M0/c. The text's "all but M0 Cg/K" leaves out the 2M0 end b's; harmless. Dropping small (a,i) is not even needed.
- **(2) CORRECT.** One a0 has >= c'n partners a with >= c'n common hubs. Any two of a, b, b' fix the third (through x).
- **(3) CORRECT.** psi_a(cluster i) plus the error has diameter O(d), so it meets <= C clusters (both separation hypotheses give this). So there are <= C m^2 g triples (a,i,i'), and dropping those with < c6 g triples loses <= C c6 n^2. The average over m^2 pairs gives >= (c5/2) g^2; since (b,b') fixes a, there are <= C^2 g^2/(c6 g) different a.
- **Constants:** c2 depends on c, C, M0 (K is chosen from these). CORRECT. d and the centres never enter.
- **Consequences: CORRECT AFTER REPAIR.** (a) If an affine map is used first, the cluster hypotheses (diameter <= d, separation) and the 30 degrees must hold after it. (b) "Uniformly in i" must say: *every* weak limit of rescaled insides, for any choice of clusters i_n, has no atom and is carried as in (ii) or (ii'). Limits of analytic arcs can be straight, so curvature must stay bounded below after the rescaling by d. (c) The S1 consequence is right: a grid in (a,b,b') is a grid in (a,b,x), because x and b' correspond one-to-one through a0.
- **"Can be repeated": true only from the ranks.** The output is known in distance (error Kd/g), which is too coarse for clusters inside clusters. Go back to the original triples, or simply apply K2 at once to the finest clusters with g -> infinity; K2 asks nothing of the centres, so repetition is not needed.
- Remarks (a)-(c) for builders: the FLOAT numbers were not checked.

## Compared with S2' (bounded crowding, P2)
At most C0 points per piece of length 1/n makes mu of bounded density, so it has no atom: **K (with R1) contains S2' for one fixed arc**, and with R3 also for several arcs and for pinched arcs with curvature going to 0. K is truly stronger: it allows o(n) points in one place, for instance sqrt(n) clusters of sqrt(n) points at distance 2^-n, where S2' stops at its step (iii). S2' keeps one advantage: its proof is direct and can give an explicit n0; K works by a limit and gives none. Neither covers a fixed share of Q collapsing to one point; there K2 or a new affine map is needed.

## Tests
- **T6 (straight spheres):** K and K2 are plane geometry and do not see heights; what fails is the input. First false line: "Theorem C of P983 gives nearness", inside it "f <= p_a - a2 g everywhere, so H(u2) >= F_y(u2)" (no common heights).
- **T7 (one dimension up):** the same input line is the first false one; in Theorem C "u2 lies between c_1 and c_2 on W" (Gamma is a surface). The conclusion fails too: for e = (1,0,0) the slopes are a = -2i, b = 0, d = -2(i+j), so the members are not near. Besides, the Q_b = (0,-2j,0) are on a line, so (ii) fails as well.

## Tried without success to break K
Repeated points (o(n) are harmless, a fixed share is an atom); logarithmic spiral (its self-maps are a discrete set, L has no atom); countably many circles of radii 2^-j; dense countable unions of arcs; curves with corners; the many-level set of R4 (stopped by step 4).
**Weakest point:** R1. Whoever quotes K must say that the directions are chosen after the affine map.
Done: all items of the task. Left: nothing. R3 and R4 need a reader. Files: /home/claude/blitzT/r3/B519/REPORT.md, chk.py.
