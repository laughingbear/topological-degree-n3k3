**THEOREM (b1 = 0, any a2 < t_x, (DIR')): CORRECT.** At most N + 10(|P||Q|N)^(1/2) members per chart; O(n^(3/2)) if all t_x are equal. I found no gap in it. Corollary correct. Theorem C correct after a small repair. Remark correct after adding a case. One reader (B500). Read only SHEET, CLAIM, REMARK.

**(1) Plane picture: CORRECT.** Value on b >= 0 gives y2 = -g; value on a >= 0 gives y1 = -min(p - a2 g). So F_x = min_p(p - a2 g) + t_x g - w_x = min_p[p + (t_x - a2)g] - w_x, and T = t_x - a2 > 0 lets the minimum over q go inside. F_x is a minimum of affine functions, so concave. It increases strictly along e with slope bounded below, so {F_x >= 0} is the region above a convex graph, defined everywhere. Gamma is the lower envelope and arcs are convex. a2 need not be small. Used silently: c1 > 0 (x scaled to (1,t,w)). For c1, c2 both negative the theorem says nothing; the sheet covers that case separately.

**(2) Lemma: CORRECT.** Every sign rechecked: L_(pq''y)(b_j) = F_y(b_j) <= 0; strictly < 0 at c_j (downhill); q <= q'' at c_j and T > 0 give L_(pqy)(c_j) < 0; affine on G gives < 0 at a2; but it is >= F_y(a2) = 0. Special positions:
- b_j on G: only "<= 0" follows, so strictness is needed. On G between a1 and a3, q and q* tie for the minimum, so b_j is not a member. Fine.
- b_j where f, g or the hub changes: any active p, q'' will do. a2 at a hub change: take either hub. a_i at a corner of the g-diagram: only g(a_i) = q is used.
- G parallel to e cannot occur, since three points of a graph lie on G.

**(3) Count: CORRECT.** h - G_s is convex and 0 at a_s, so it is >= 0 on one whole side: min(s, r-s) members. A zero at a member there would force an arc edge along G_s, which general position excludes. The sum over s is floor(r^2/4). A line meets the arc at most twice, so at least half as many different (wall, p), since the p's on an arc differ. Five arcs with one pair give a,b,a,b,a, so at most 4. Walls <= 3|Q| (planar, convex cells). floor(r^2/4)/2 >= (r^2-1)/8, so sum(r^2-1) <= 96|P||Q|, and members <= N + 9.8(|P||Q|N)^(1/2). Two charts: a factor 2 overall.

**(4) N <= 2|X| - 1 for equal t: CORRECT.** x,y,x,y needs three common zeros on the line w_x = w_y. F_x is concave there, so it would vanish on a segment, which is not general position. The chord proof of solver 08 is also right.

**(5) General position: CORRECT under (DIR').** With b1 = 0 a dependent triple means w = p + (t-a2)q, so L is identically 0, against (DIR'). Independent members survive small changes. (DIR') and T > 0 are finitely many strict inequalities, so they are kept. Move only p, q, w; then b1 = 0 and equal t are kept.

**(6) Corollary, K values of b1: CORRECT.** For b1 = B: a2' = a2/(1-a2B), t' = t/(1-Bt), t' - a2' = (t-a2)/((1-Bt)(1-a2B)). With |a2| <= eps·min t and |B| <= eps·min 1/t all factors are positive, and equal t stays equal. (DIR') must be asked of the *new* forms p/(1-a2B) + (t'-a2')q - w/(1-Bt); solver 11 should say so, as solver 08 does. Sum: C(KK')^(1/2) n^(3/2) + O(Kn), and Kn <= K^(1/2) n^(3/2). The exchange of a and b needs c2 > 0 too.

**(7) Theorem C: CORRECT AFTER REPAIR.**
- *Error:* "general position (members survive small changes)" is false without (DIR). Example: one a, q_j in convex position, x_j = a + b_j. All {a, b_j, x_j} are members, and moving each x_j slightly into the inside of the cone destroys them all.
- *Second point:* with ties among the b_q or d_x the "2n/m mixed boxes" count can fail (if all b_q are equal and all d_x are equal, a line through that one point is mixed in every box).
- *Repair:* if a, b, x are dependent, the line passes exactly through (b_q, d_x), so the triple is not among the exceptions. Independent members survive a small general change. Apply the proof there, break ties in the order of the changed values, and let the change go to 0. "Passes through" then includes touching.
- *Rest checked:* rising line: at most 2n/m - 1 mixed boxes. sum|A_box| <= 4n^2/m. The two signs in a box (e and -e) together give 4m + 20m|A_box|^(1/2). Level sum 4n^2/m + 40n^2/m^(1/2), geometric over m = 2^r >= M. Top level m = n fits the same bound. Two charts double C.

**(8) REMARK: CORRECT AFTER REPAIR (one case missing).** For c1 > 0 > c2: y1 = -f', f' = min(w_x - t_x g), and P plays the hubs with t = 0, T = -t_x > 0. The new uphill condition is the old one with -e. Hence at most 2|P|-1 arcs and O(n^(3/2)) for free ratios of any size. For c1 < 0 < c2 this elimination is not available: exchange P and Q (scale c2 = 1, Q plays the hubs). Mixed signs: split X in two, factor 2. (DIR) must be asked as one sign of e·grad(c1 p + c2 q - w) in each part.

**(9) T6, T7.**
- *T7: CORRECT, a sharp test.* I recomputed the example (n = 6: 36 of 36 members). It has b1 = a2 = 0, t = 1, **and (DIR) holds** (e·grad L = 2 for all triples, e = minus the last direction). So every hypothesis holds, and only the order on Gamma is lost ("a2 is between c1 and c2"; also the arc count). The named line is the right one.
- *T6: acceptable, but weak.* The line F_y <= L_(pqy) for all p, q is undefined rather than false there, as no common f, g exist. Also, the spheres have ratios t = Q^(2i), all different, with the free group in the middle. So the equal-t bound and the corollary do not apply to them in any case; T6 tests only the lemma and the form with N.

**Float test** (under 1 min, own program, a2 up to about 3, 4 to 12 vectors per group): 988 cases with t = 1 and 779 with free t, all with (DIR'). Uphill patterns a,b,...,a (trimmed to start and end on the wall) never had more than 3 runs; the lemma forbids 5. Convexity held to rounding error. Arcs/(2|X|-1) at most 0.71 for t = 1. Downhill also reached only 3 here, so this test is weak evidence; I did not reproduce solver 11's "5". Signs in (6): 20000 exact cases, no failure.

**Scope.** Not (2C). Open: b1 = 0 without (DIR'); a2 and b1 both with order n values; free ratios with c1c2 > 0. Solver 11's sentence "otherwise both a2 and b1 must take order n values" holds only if (DIR') is assumed.
