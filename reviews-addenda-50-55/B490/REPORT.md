# REPORT B490: cold reading of P834
**Verdict: no wrong theorem. Theorem 12 (a), (c) CORRECT, (b) CORRECT AFTER REPAIR; Lemma B CORRECT (a little stronger than stated); Lemma C and section 4 CORRECT; Proposition 13 CORRECT AFTER REPAIR; example confirmed EXACTLY (25, 113, 265). The table of gaps needs corrections. Test T7: every bound breaks in 5-space, at Lemma 3 / Theorem 6 (section 6). Nothing here claims (2C).**

## 1. Theorem 12 (derived again)
**(a) CORRECT.** Class t: with q -> tq this is M3 with the same f. Leaving out hubs, or p's and q's that are not in the member, changes neither f(v), g(v) nor F_y(v) of the hubs kept: members stay. For a class: arcs <= 2|X_i|-1, so 4|X_i| + 27*sqrt2*(|P||Q||X_i|)^(1/2), 27*sqrt2 = 38.2 < 39. Cauchy gives K under the root. (DIR) is needed only inside each class.
**(b) CORRECT AFTER REPAIR.** The statement stays.
- R-b1. Corollary 8 as stated (all sizes n), added over K classes, gives only K n^(3/2) log n. Use its proof with three sizes: for P or Q flat a halving step costs C|X_i| + C n|X_i|^(1/2); Cauchy over the classes gives K^(1/2).
- R-b2. X flat: "Theorem 5's argument" stops at 2^I = n^(1/2). The pairs (p,q) not yet separated depend on t, so each class can have others: in total K n^2/2^I = K n^(3/2), too much. Stop at 2^I = (Kn)^(1/2) <= n: 2^I|X| + K n^2/2^I + C I n (Kn)^(1/2) <= C K^(1/2) n^(3/2) log n.
- R-b3. "Flat" should mean: the group lies in a hyperplane through 0 of R^5, l(z) = alpha y1 + beta y2, l not 0. Then every class is flat in the sense of Corollary 8, also after scaling.
**(c) CORRECT, CONDITIONAL on P926** (through Corollary 11; Lean, P854, has only "for some M no complete circle-free M x M grid", not P833).
- Corollary 11 may be used for small classes: it is about all sizes <= n and gives delta(n) n^2, delta depending on n only.
- Order of limits: fix eps, then n -> infinity: at most (K(eps) delta(n) + eps) n^2; each left-out hub has <= n members. The classes and their t may change with n.
- K may even grow, as long as K(n) delta(n) -> 0; "for K growing (c) stops" should read "for K growing at a given speed".

## 2. Lemma B (derived again, with Lemmas 1*, 2*, 3 and Theorem 6 for free t): CORRECT
- Every F_x is concave and grows to the east at a speed bounded below, so each hub curve is a convex graph over ALL heights.
- Shorter proof, no general position: go up along the curve of x; in the cell (p,q) it enters, F_y changes at the rate det(N_pqx,N_pqy)/(first coordinate of N_pqx). So F_y is monotone along that curve; the order of x and y changes at most once. Walls, corners, tangent hubs and common segments do no harm; sign >= 0 is enough.
- Sign: det(N_pqx,N_pqy) > 0 means y is west of x just above v. The sign may depend on the pair (x,y).
- Envelope: no pattern x y x, so at most |X| arcs; Theorem 6 gives 2|X| + 27(|P||Q||X|)^(1/2).
- (DET) is needed for fewer (p,q): only those whose closed common cell contains a common point of the curves of x and y.
- (PP): det = (t_y - t_x) det(grad p, grad q) is right. The "useful form" is right as a formula, but "never parallel" is not enough for finitely many p, q. Say: det(N_pqx, grad q - r_xy), times the sign of t_x - t_y, keeps one sign for the pair.

## 3. The rest
| item | verdict | remarks |
|---|---|---|
| Lemma C | CORRECT (derived) | the count r^(1/2) n^(3/2) log n after it is also right IF the arcs were O(size of Y); stop at 2^I = (rn)^(1/2) |
| "What would come after" | not a claim | Elekes' theorem is quoted correctly as far as I remember; not looked up |
| Nearly equal t | CORRECT (derived) | the change (t-t_x)(q-q0)(v) is never 0 for q not q0, as q(v) < q0(v). "No saving" is about this method only |
| Section 4, both > 0 | CORRECT | setting (H) |
| Section 4, t1 t2 < 0 | CORRECT | t1 > 0 > t2: a = x + s b; t1 < 0 < t2: b = (a + x)/s. One value of s is M3 with P (or Q) as hubs. Theorem 12 (b) also survives: P as hub group costs K n log n; if P is flat stop at 2^I = (n/K)^(1/2) |
| Section 4, both < 0 | CORRECT | y1 = -f, y2 = -g; border of one convex set, each wall met at most twice, one member on each stretch without change: C(P+Q) for each of the two charts |
| missing case | small | t1 = 0 or t2 = 0 is not named; a small move removes it, the same move for all hubs of a class |
| Proposition 13 | CORRECT AFTER REPAIR | see below |
| Section 6 (T6) | CORRECT, read only | first line that fails on P822: "p' - p >= 0 at a and a'" in Lemma 1*: there is no common f |

**Proposition 13, repairs.** (i) "New coordinates y1 + A y2, B y1 + y2" are right only for the values (y1,y2) of the supporting function (as in row 4 of the table). For the vectors they are (y1 - B y2, y2 - A y1)/(1-AB); the page's formula read on vectors would send a to (1+A^2, A+B). The stated image of x is right. (ii) Scaling x to (+-1,+-t,w) divides w by a factor that differs from hub to hub, so "w in a plane" would be lost: use R-b3. (iii) If AB = 1 for a pair of classes, move that class a little. (iv) c1:c2 counts with its signs: up to 4K classes, harmless.

**Table of gaps: corrections**
- Row 1 is partly settled. The position (PP) (hubs with constant w, t free) is P832 Theorem 5: C n^(3/2) log n. **The example of section 1 lies exactly there**, so its order n^2 arcs carry at most C n^(3/2) log n members: it refutes Lemma A, not the goal. Ledger: R87 (free ratios, X in few separating hyperplanes), R89 (iv) (order n^2 changes, only 2r members).
- Row 4, "nothing proved", is too strong. By the ledger R84 and R87 settle bent walls with a2 free, b1 = 0, q in a plane, one t (or K values) with t > a2; also c1c2 < 0 with one a2. Open: b1 not 0, or no flat group. (Ledger lines read, proofs not.)
- Theorem 12 (b) with P or Q flat is, by the same ledger line, already R84 without the logarithm; new here is X flat with K ratios.
- Missing rows: faces with two corners in one group (gap D7-1, named in P833 section 5); large a2 b1 (the pair (y1,y2) is fixed by v only for |a2 b1| < 1); both signs negative with bent walls (the linear bound uses straight walls).
- Row 6: the grid statement of P926 is now in Lean (P854); "no rate" stays.

## 4. Example of section 1: CONFIRMED (own program b490.py, EXACT; and by hand)
Arcs 25, 113, 265 at sizes (5,4,4), (9,8,8), (13,12,12), over all heights; 97 at (7,6,9); always 2k(m-1)+1. (DIR): e.N = 1 + t > 0, smallest 32/19, 64/39, 96/59; all t > 0.
By hand: with d = f - g, the curve of hub s is at y^2 - (E+O)/2 - d^2/8 + (s-d)^2/8 (E, O = squared distance to the nearest even, odd centre): the hub with s nearest to d is seen, and d runs 2k times through [-1,1].

## 5. Random EXACT tests of Lemma B (two seeds, 46,768 configurations, |P| = |Q| 2 to 7, |X| 2 to 6; coarse data with many ties included)
| test | cases | result |
|---|---|---|
| (DET) strict: at most one change of order | 140,810 pairs | 0 failures |
| (DET) weak (zeros allowed) | 16,695 pairs | 0 failures |
| sign rule (det > 0: y west above) | 141,789 pairs with a crossing | 0 failures |
| all pairs (DET): arcs <= size of X | 16,748 configurations | 0 failures |
| control: (DET) violated | 170,081 pairs | 71,000 pairs cross twice or more (up to 10 times); 5,893 configurations have more arcs than hubs |
So the test can fail. The member bound itself is not tested.

## 6. Test T7 (one dimension up, P961 (III)): where each item breaks
Example with chart (X,Y,Z): p_i = i^2 - 2iX, q_j = j^2 - 2jY, w_z = z^2 + 2zX + 2zY + 2Z, t = 1; member (i,j) at the point (i,j,ij). t7.py, EXACT, n = 4, 8, 16, 24: all n^2 members are there.
**(DIR) HOLDS in the example** (e = (0,0,-1): e.N = 2 for all p, q, x), all t are equal, and P and Q are flat. So (a) with K = 1 and (b) with K = 1 would be false there for large n (for (a): n > about 3100). They must break inside the proof, and they do:

| item | first line that breaks | what stays true there |
|---|---|---|
| Lemma 1*, 2*, 3 | "height" is a point of a plane, not a number: c need not lie between a and a', and "a1 b1 a2 b2 a3 by height" has no meaning | the inequality of Lemma 1* if c lies in the hull of points a in W and Gamma with f = p |
| Theorem 6 | "the word contains (ab)^r, so r <= 5": there is no single order of all hubs. Counted: one pair of walls serves 5, 13, 21 hubs at n = 8, 16, 24 (n - 3; plane: at most 5) | an f-wall and a g-wall still meet the strip of a hub in order |
| Theorem 12 (a), (b) | only through Corollary 7, that is Theorem 6 | cutting into classes, q -> tq, deleting, Cauchy, halving work in every dimension |
| Theorem 12 (c) | Theorem 9 (uses Corollary 7), and P926 has no analogue. Theorem 9 itself is false there: for a generic e the median of max(D_p,D_q,D_x) is 5, 10, 16 at n = 8, 16, 24 | |
| Lemma B | "the two curves cross at v": hub curves are surfaces, they meet in curves, and det of two normals in R^3 is not defined; then Theorem 6 | **the conclusion "at most size of X pieces" is TRUE in the example** (each hub is seen on one strip of X + Y) |
| Lemma C | does not break: a statement on numbers, true in every dimension. In the example all signs are equal, one box is enough. It can never prove a bound alone | all |
| Section 4, both < 0 | "border of a convex set is a curve, each wall is met at most twice": the border is a surface | |
| Proposition 13 | only through Theorem 12; the change of coordinates works in every dimension | the example is the case A = B = 0, K = 1 |

**Lesson for gap 1:** bounding the number of arcs is not where dimension 4 enters. In the example (DIR) and "one piece for each hub" both hold and there are still n^2 members. The plane is used in Lemma 3: all of Gamma has ONE order, so a pair of walls serves at most 5 hubs. Any new cutting or sums-and-lines argument has to end in that count (or use P926).

## 7. Derived again / only read
Derived: Theorem 12, Lemma B, Lemmas 1*, 2*, 3, A, Theorem 6, Corollary 7, the halving of Corollary 8 with three sizes, Lemma C, section 4, Proposition 13, the example, section 6. Only read: Theorems 9, 10, Corollary 11 (used as a black box; checked only that they are uniform for sizes <= n), P926, P854, P822, P960, P961, ledger R84, R87 to R89.
Files in /home/claude/m3to2c/B490: b490.py (`ex`, or `r SEED SECONDS`), t7.py, NOTES.md, REPORT.md.
