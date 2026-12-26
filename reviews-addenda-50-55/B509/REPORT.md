STATE: DONE (B509, 12-25). (1) CORRECT AFTER REPAIR, (2) CORRECT, (3) partly settled (K directions: at most 2(K+K')n), rest open and at the border, (4) answered from P983/P982/P984
Full proofs: /home/claude/blitzT/r3/B509/PROOF.md. Exact tests: t.py, t2.py, output out.txt. Nothing here settles (2C).

**(1) B501's proof (b1 = 0, equal t, c1, c2 < 0, any a2 < t): CORRECT AFTER REPAIR.** The bound holds, and even without "per chart". Repairs, all small:
 - Dependent vectors: then alpha·a + beta·b + x = 0 with alpha, beta > 0, so every admissible function is 0 on all three, and the family has only this one member. B501's text does not mention this.
 - "At most one per edge" needs its reason: on the edge the sum alpha·a(L) + beta·b(L) + x(L) is 0 and its terms are >= 0, so a second member there is the same triple.
 - Unbounded, corners, two charts: work with the cone C in R^3. If C contains a line it has at most 2 facets (at most 2 members). Otherwise one plane cuts it in a bounded polygon that sees all members of both charts. Members lie inside edges, never at corners. So the factor 2 for charts is not needed.
 - n >= 2 and at least 3 members are needed for the cyclic count (fewer: trivial). Around-zero condition t > a2 is needed and follows from the sheet.
 - **Result: at most 2|Q| + 2|X| - 4 members in all** (both sizes >= 2).

**(2) Coordinator's remark (a2 = b1 = 0, any ratios, labels p and q): CORRECT**, at most 2|P| + 2|Q| - 4. It is the same theorem as (1): with negative hubs the three groups have equal rights (a linear change of the first two coordinates permutes them). One statement: *if two of the three groups each have only one direction in the first two coordinates, the third being arbitrary, families are linear.* If all three have one direction: at most |P| + |Q| + |X| - 3 (author, UNREVIEWED).

**(3) What is left (author, UNREVIEWED).**
 - Good in every case, also with a2, b1, t all free: the set C is convex, and each member lies inside its own edge of C.
 - A label is free of u,v,u,v as soon as its group has one direction. (Difference of two such vectors is a linear function of v; two crossing chords.)
 - **New: if two groups have K and K' directions, the third arbitrary, a family has at most 2(K+K')n members.** So o(n^2) unless at least two groups each have order n directions. No uphill direction is assumed.
 - Left: exactly one straight group ("a2, t free" and "a2, b1 free with equal t" are the SAME case by symmetry), and no straight group. Not settled.
 - **Where it fails, EXACT:** two a's, (1,0;0) and (1,1/10;0), with b's and hubs from two turned m-gons: around C the a-label alternates 2m times (8, 12, 16, 24 for m = 4, 6, 8, 12). So a bent group's label is not free of u,v,u,v. This is no large family.
 - With one straight group the family falls into at most 2n - 2 stretches of one b. If a pair a, a' meets in c* stretches on average, there are at most C(c*^(1/2) n^(3/2) + n) members. Trivial c* = 2n gives n^2, any c* = o(n) gives o(n^2). This is the same border as "average number of crossings" in item 1. The example shows that single pairs do reach order n; whether an average pair can is open.
 - This case is not easy: see T6.

**(4) Mixed signs c1 < 0 < c2** (nothing new; from P982 to P984). Then b lies between a and x, so b plays the hub and a, x are the outer groups (for c1 > 0 > c2: a is the hub). All of it assumes one uphill direction for the eliminated forms, per class:
 - a2 = b1 = 0, any ratios: C n^(3/2) (P983). Same if b1 = 0, equal ratios, a2 free.
 - a2 = 0 and equal ratios, b1 free: free hub ratios, P982. One outer group straight, everything else free: P984, C n^(2-1/60).
 - Missing: both outer groups bent (a2 and t free), even with b1 = 0. This is "bent walls on both sides" (item 1). Known there only: K and K' directions give C(KK')^(1/2) n^(3/2) (P983, corollary).
 - Without an uphill direction only partial results (P983 Theorem C, P985). The convex set C of (3) does not exist here: the three pairs do not surround zero.

**Tests.**
 - **T6.** False line: "every vector is >= 0 at every member" (no common heights, so no C). Besides, the hypothesis of (1), (2) fails: two groups bend. With A_i changed to (-delta,0,1,Q^(2i)) the straight spheres become a negative-hub picture with exactly ONE straight group and order m^2 triangles (by hand, resting on the sheet's description of P822, not computed). So the open case of (3) cannot be settled without using heights.
 - **T7.** False line: "members have a cyclic order" (the boundary of C is a surface). Exact example with negative hubs, all three groups straight, one dimension up: x_k = (-1,-1; k^2,2k,2k,1) with the sheet's a_i, b_j. All n^2 triples are members (checked for n = 7, 11, 17, 25).
 - **R^5, exact fractions:** 322 random cases, sizes 4, 6, 8, all seven choices of which groups bend. In each case with 3 or more members, every member had its own edge and the points were in convex position. Labels of straight groups never alternated more than twice. Largest families (whole-number program, floating solver) 7, 9, 10; the bound of (1), (2) is 12, 20, 28 and was never reached. This is only a check of the lemmas, no evidence about growth.

**Check first:** Lemma 1 and Theorem NK in PROOF.md; then the T6 change of A_i.
