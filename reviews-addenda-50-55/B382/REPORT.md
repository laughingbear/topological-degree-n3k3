# B382 — cold reading of the "tower" theorem (solver wave2/s01, judge's restatement)

Reader B382, 2026-12-25. I did not write the claim. Status words: PROVED = I derived it again here; EXACT = checked by my own program in whole numbers / fractions; READ ONLY = read, not re-derived (nothing below has this status).

**Verdict in one line.** The theorem is TRUE. Two small repairs are needed in the wording (sets V_i with fewer than 4 points; the constant 2.5 does not follow from the displayed formula but from a slightly finer count). The solver's constant C = 5 is right (the judge's 8 is not needed). I can prove better constants by a different last step: **at most sqrt(3)·n^(3/2) < 1.74·n^(3/2) for s = 1, and at most n(s−1)/2 + 3.47·n^(3/2) in general.** Whether the order n^(3/2) is actually reached inside the class I could NOT decide: I found no construction above linear, and no proof of O(n).

---

## 1. Table: claim | verdict | what I did

| # | claim | verdict | what I did |
|---|---|---|---|
| 1 | Hypothesis "for every i the tetrahedra of T with all four corners in V_i fill conv(V_i)" | CORRECT AFTER REPAIR | For s = 1 the sets V_1, V_2, V_3 have fewer than 4 points and contain no tetrahedron, so the hypothesis as written is false for them. Repair: ask it only for i with at least 4 points in V_i. For smaller V_i line (i) is true for a trivial reason (any two of at most 3 points span an edge of their hull). PROVED |
| 2 | Line (i): triangle abc of T, a, b in V_i, c not in V_i ⇒ ab is an edge of the polytope conv(V_i) | CORRECT | PROVED (Lemma 1 below; needs T face to face and no 4 points on a plane). EXACT: 24 822 cases in placing divisions, 0 failures; 2 570 more with blocks and heights, 0 failures; control with random heights: fails, as it should |
| 3 | Case "c lies inside conv(V_i) geometrically" | CANNOT HAPPEN | PROVED: under the hypothesis no corner of T outside V_i lies in conv(V_i) (Lemma 1, part a). So every block lies outside the hull of the earlier blocks |
| 4 | Number of edges of conv(V_i) at most 3·|V_i| − 6 | CORRECT AFTER REPAIR | True for |V_i| ≥ 3; for 2 points there is 1 edge. "At most 3·|V_i|" is true always and is all that is used. PROVED |
| 5 | Line (ii): for a fixed pair, the i for which it is a surface edge form an unbroken run | CORRECT | PROVED (Lemma 2; pure convexity, no hypothesis on T). EXACT on all pairs of all test sets |
| 6 | Members with two corners in one block: at most n·s/2 | CORRECT | PROVED; sharper: n(s−1)/2, zero for s = 1 |
| 7 | Members whose two highest corners are in blocks at most K apart: at most n·K·s | CORRECT | PROVED (charged to the top corner; second corners are distinct). Line (i) is not needed here |
| 8 | Other members: at most 3·n·m/K pairs | CORRECT | PROVED; sharper: E/(K+1), where E = sum over i < m of the number of edges of conv(V_i) |
| 9 | "hence at most 2.5·n^(3/2) + n for s = 1" | CORRECT AFTER REPAIR | From the displayed formula with s = 1, m = n one only gets 2·sqrt(3)·n^(3/2) + n = 3.47·n^(3/2) + n. The 2.5 needs E ≤ 3(1 + 2 + … + (n−1)) < 1.5·n² in place of 3·n·m. Then K = ceiling of sqrt(1.5n) gives 2.45·n^(3/2) + n. PROVED |
| 10 | "at most 1.5·n·s + C·n^(3/2) in general", C = 5 (solver) or 8 (judge) | CORRECT with C = 5 (in fact 4.9) | PROVED: merge neighbouring blocks while they have at most s points together; then (m−1)·s < 2n; take K = ceiling of sqrt(6n)/s. No lower-order term is left over |
| 11 | NEW (mine): at most n(s−1)/2 + sqrt(2·s·n·E); so < sqrt(3)·n^(3/2) for s = 1 and < n(s−1)/2 + sqrt(12)·n^(3/2) in general | PROVED by this reader only — needs its own reader | Replaces the choice of K by one use of the Cauchy–Schwarz inequality. The two inequalities behind it were also checked EXACT on every test family |
| 12 | Solver step 5: a family with eps·n² members admits no chain with blocks below eps·n/2 (n large) | CORRECT | PROVED; with row 11 even: blocks must have more than 2·eps·n − 7·sqrt(n) points |
| 13 | "Such a chain exists when every block lies above every affine function through the heights of four earlier points" | CORRECT but only sufficient | PROVED: the exact condition is weaker (section 3). EXACT: both the judge's and the exact condition give the chain in 24 of 24 trials each; random heights in 2 of 24 |
| 14 | "heights about Q^i with Q large" | CORRECT AFTER REPAIR | Q must be large compared with the positions (Q > 2B, section 3). A later point that lies inside the hull of the earlier blocks is then a corner of NOTHING; it has to be deleted before the theorem is applied. EXACT: 30 such points seen in the tower trials, none was a corner |
| 15 | Hypothesis "every point a corner of T" | NOT NEEDED | PROVED: points that are corners of nothing can be deleted; chain and bound survive with n = number of corners |
| 16 | "For s = 1 these are the placing divisions" | CORRECT | PROVED both directions (section 3). EXACT: chain checked in every placing division built |
| 17 | 4-space picture: "all later blocks infinitely close to ONE point at ever smaller scales" | RIGHT for heights Q^i; for the whole class I can only prove a weaker picture | Section 5 |
| 18 | Is n^(3/2) reached inside the class? | OPEN (for me) | No construction above linear found; best found N/n = 1.5 at n = 14 and n = 40. Section 4 |

---

## 2. The theorem in the form I stand behind, with full proof

**Words.** P is a set of n points of 3-space, no four on a plane. T is a division of the convex hull of P into tetrahedra whose corners are points of P, *face to face*: two tetrahedra of T meet in a common triangle, a common edge, a common corner, or not at all. A *triangle of T* is a side of a tetrahedron of T. A *family* is a set of triangles of T no two of which share an edge; its triangles are *members*; N is the number of members.

A *chain* is a growing sequence of sets V_1 ⊂ V_2 ⊂ … ⊂ V_m, where V_m is the set of all corners of T. The *blocks* are G_1 = V_1 and G_i = V_i minus V_(i−1); every corner lies in exactly one block, "its block", and blocks are numbered 1 to m. s is a number such that every block has at most s points. H_i is the convex hull of V_i. e_i is the number of edges of the convex body H_i (for one point 0, for two points 1). E = e_1 + e_2 + … + e_(m−1).

**Hypothesis (H).** For every i such that V_i has at least 4 points, the tetrahedra of T with all four corners in V_i fill H_i.

**THEOREM (tower).** Under (H):

- (a) for every whole number K ≥ 1: N ≤ n(s−1)/2 + n·K·s + E/(K+1) ≤ n·s/2 + n·K·s + 3·n·m/K;
- (b) N ≤ n(s−1)/2 + sqrt(2·s·n·E) ≤ n(s−1)/2 + n·sqrt(6·s·(m−1));
- (c) whatever m is: N < n(s−1)/2 + sqrt(12)·n^(3/2) < n·s/2 + 3.47·n^(3/2); (by route (a): N < 1.5·n·s + 4.9·n^(3/2));
- (d) for s = 1 (T is then the placing division for the order of the points): N < sqrt(3)·n^(3/2) < 1.74·n^(3/2); (by route (a): N < 2.45·n^(3/2) + n).

(These bounds say something only for large n: sqrt(3)·n^(3/2) is below the trivial bound n(n−1)/6 from about n = 110 on, and 2.5·n^(3/2) + n from about n = 240 on.)

**Lemma 1 (line (i)).** Assume (H). Let V_i have at least 4 points.
(a) No corner of T outside V_i lies in H_i.
(b) If abc is a triangle of T with a and b in V_i and c not in V_i, then ab is an edge of the convex body H_i.
For V_i with 2 or 3 points, (b) holds without any hypothesis.

*Proof.* (a) Let c be a corner of T in H_i. By (H), c lies in a tetrahedron S of T with corners in V_i. T is face to face and c is a corner of some tetrahedron of T, so c is a corner of S. So c is in V_i.
(b) First: no point p of the open triangle abc (the triangle without its three sides) lies in H_i. If it did, p would lie in a tetrahedron S of T with corners in V_i; T being face to face, the triangle abc and S meet in a common face of both, which contains the inner point p of abc, so it is abc; then c is a corner of S, so c is in V_i, against the assumption.
The segment ab lies in H_i. If an inner point q of ab were an inner point of the body H_i, a small ball around q would lie in H_i and would contain points of the open triangle abc; impossible. So the inner points of ab lie on the surface of H_i. A plane that touches H_i at an inner point of the segment ab contains the whole segment (the segment is in H_i and cannot cross the plane). That plane meets H_i in an edge or a side triangle of H_i (sides are triangles because no four points lie on a plane), whose corners are points of V_i lying on the plane. a and b are points of V_i on that plane too. No four points on a plane and no three on a line: so a and b are among the corners of that edge or triangle, and ab is an edge of H_i.
If V_i has 2 or 3 points, H_i is a segment or a triangle and any two of its points span one of its edges. ∎

**Lemma 2 (line (ii)).** Let a, b be in V_i and i < j. If ab is an edge of H_j, it is an edge of H_i. So for a fixed pair ab, the values i for which a, b are in V_i and ab is an edge of H_i form an unbroken run, starting (if not empty) at the first i for which both are in V_i.

*Proof.* ab is an edge of H_j: some plane touches H_j exactly in the segment ab. H_i is part of H_j and contains a and b, so the same plane touches H_i exactly in ab. (No hypothesis on T is used.) ∎

**Lemma 3.** e_i ≤ 3·|V_i| (for at least 3 points even 3·|V_i| − 6). So E ≤ 3·(|V_1| + … + |V_(m−1)|) ≤ 3·n·(m−1); for s = 1, E ≤ 3·(1 + 2 + … + (n−1)) = 1.5·n·(n−1). (Euler's formula for a convex body with triangles as sides.) ∎

**Proof of the theorem.** Take a family. Sort its members into two kinds.

*Kind A: two (or three) corners in the same block.* Choose such a pair of corners; it is an edge of the member, and two members share no edge, so different members get different pairs. A block with g points has g(g−1)/2 ≤ g(s−1)/2 pairs. Sum over the blocks: at most n(s−1)/2 members of kind A.

*Kind B: three corners in three different blocks.* Name them a, b, c with blocks j < k < i (c is the *top* corner, b the *second*, ab the *low pair*). For every t with k ≤ t ≤ i−1, a and b are in V_t and c is not; by Lemma 1, ab is an edge of H_t. So the low pair is an edge of H_t for i−k different values of t, all between 1 and m−1. Call each such (pair, t) an *incidence*. Different members of kind B have different low pairs (they share no edge), so different members give different incidences, and every incidence is one of the e_t edges of H_t. Hence

 (sum over members of kind B of (i − k)) ≤ E.  (*)

Also: two members of kind B with the same top corner c have different second corners (else they share the edge bc).  (**)

*Route (a), the solver's.* Fix K. Members of kind B with i − k ≤ K: for a fixed top corner c the second corners are different points in the K blocks before the block of c, at most K·s points; so at most n·K·s such members. Members with i − k ≥ K+1: by (*) there are at most E/(K+1). Together with kind A this is (a); E/(K+1) ≤ 3·n·m/K by Lemma 3.

*Route (b).* Let c be a corner in block i and M_c the number of members of kind B with top corner c. By (**), their second corners are M_c different points in blocks before i, at most s in each block; so the numbers i − k for them add up to at least s·(1 + 2 + … + q) + r·(q+1), where M_c = q·s + r with 0 ≤ r < s, and this is at least M_c²/(2s) (the difference is s·q/2 + r − r²/(2s) ≥ 0). By (*): sum over c of M_c² ≤ 2·s·E. By the Cauchy–Schwarz inequality, (sum of M_c)² ≤ n·(sum of M_c²) ≤ 2·s·n·E. This is (b), with Lemma 3.

*(c).* (H) stays true if some of the V_i are left out of the chain (V_m is kept). Go through the blocks in order and merge a block with the block before it as long as the merged block has at most s points. In the new chain every block still has at most s points, and any two neighbouring blocks have more than s points together. If the new chain has m' blocks, pairing them (1,2), (3,4), … gives (m'−1)·s < 2n. So E ≤ 3·n·(m'−1) < 6n²/s and (b) gives N < n(s−1)/2 + sqrt(12)·n^(3/2). By route (a) instead: if s ≤ sqrt(6n) take K = ceiling of sqrt(6n)/s; then n·K·s ≤ n·sqrt(6n) + n·s and E/(K+1) < 6n²/(s·K) ≤ n·sqrt(6n); total < 1.5·n·s + 2·sqrt(6)·n^(3/2). If s > sqrt(6n) take K = 1: total < 1.5·n·s + 3n²/s < 1.5·n·s + 1.23·n^(3/2).

*(d).* s = 1: kind A is empty, E ≤ 1.5·n·(n−1), so (b) gives N ≤ n·sqrt(3(n−1)) < sqrt(3)·n^(3/2). By route (a) with K = ceiling of sqrt(1.5n): N < n·(sqrt(1.5n) + 1) + 1.5n²/sqrt(1.5n) = 2·sqrt(1.5)·n^(3/2) + n. ∎

**Remarks on the hypotheses.**
- "Face to face" and "no four points on a plane" are both used in Lemma 1. Lower-face divisions from generic heights are face to face.
- "Every point a corner of T" is not needed: the theorem speaks about the corners of T only. If the chain is given on all points, delete the points that are corners of nothing; (H) and the block sizes survive, and n becomes the number of corners.
- By Lemma 1(a) the class is narrow in one visible way: every block lies outside the convex hull of all earlier blocks.

---

## 3. Heights: for which heights does the chain exist? (PROVED, and EXACT in test 2)

Heights h are generic (no five lifted points on a hyperplane), T = the division by lower faces. For a set V of points let S(V) be the division of conv(V) by the lower faces of V alone ("the lower tetrahedra of V").

**Exact condition.** (H) holds for the chain V_1 ⊂ … ⊂ V_m **if and only if** for every i and every lower tetrahedron of V_i, every point of the later blocks lies strictly above the affine function that takes the given heights at the four corners of that tetrahedron (evaluated at the position of the later point). Equivalently: S(V_1) ⊂ S(V_2) ⊂ … ⊂ S(V_m) = T, "what has been built is never destroyed".

*Proof.* If the condition holds, every tetrahedron of S(V_i) is a lower face for the whole set, so it is in T, and S(V_i) fills H_i. Conversely, if the tetrahedra of T inside V_i fill H_i, each of them is a lower face of the whole set, hence of V_i (fewer points to beat), so they form a part of S(V_i) that already fills H_i; hence they are all of S(V_i), and all of S(V_i) lies in T, which is the condition. ∎

- The judge's condition (above EVERY affine function through four earlier points) is sufficient, not necessary; only the lower tetrahedra of V_i matter.
- **Heights Q^i.** Put heights Q^i·g on block i with factors g between 1 and 2. Let B be the largest sum of absolute values of the four weights when a point of P is written as a weighted mean (weights adding to 1, signs allowed) of four other points of P. An affine function through four points of blocks ≤ i has absolute value at most 2·B·Q^i at any point of P. So **Q > 2B is enough**; "Q large" must mean large against the positions (flat quadruples force a huge Q), not an absolute number.
- **A later point inside the hull of the earlier blocks.** The condition can still hold, and with heights Q^i it does: the point then lies above the lower hull of the earlier points at its own position, so it is a corner of NOTHING in T. So "heights Q^i with Q large" always gives a chain, but the points that are corners are only those outside the hull of the earlier blocks (and, inside one block, those that survive against their block mates). A point of a later block that IS a corner is always outside the hull of the earlier blocks (Lemma 1a). In test 2 (tower heights, 48 trials): 290 later points were corners and outside, 0 corners inside, 30 non-corners inside, 4 non-corners outside (beaten by a mate in the same block).
- **s = 1.** (H) for the order x_1, x_2, … holds exactly when T is the placing division: x_1..x_4 a tetrahedron of T, each later x_i outside the hull of the earlier points and joined to all the side triangles of that hull that it sees. (If (H) holds, the tetrahedra with top corner x_i fill H_i minus H_(i−1); each is x_i over a triangle of T with corners in V_(i−1) lying outside the open body H_(i−1), i.e. a side triangle of H_(i−1) seen from x_i; they fill, so all seen triangles are used. The converse is clear.)

---

## 4. Tests with my own program (all geometry in whole numbers or fractions)

Files in this folder: geo.py (tools), test1.py / test1.out, test2.py / test2.out, test3.py / test3.out. Written before I opened the solver's check_tower.py; that script checks line (i) only for the last prefix and only for heights Q^i with n = 8, mine builds the placing divisions directly and checks every prefix.

**Test 1 (EXACT). Random whole-number points, random orders, placing divisions, n = 8..14** (220 divisions; orders in which a point falls inside the hull of the earlier ones are skipped and counted). Checked for each: T is a face-to-face division of the hull (every triangle in one or two tetrahedra, the two on opposite sides, volumes add up); (H) for every prefix (volumes); line (i) for every triangle of T and every prefix: **24 822 checks, 0 failures**; line (ii) for every pair; exact largest family N (integer program, cross-checked 60 times against my own branch-and-bound); for the largest family: inequality (*), the inequality sum of M_c(M_c+1)/2 ≤ incidences, the two counts of route (a) for every K, and N² ≤ 2·n·E. All hold.

| n | divisions | N min | N mean | N max | n(n−1)/6 | sqrt(3)·n^1.5 | 2.5·n^1.5+n |
|---|---|---|---|---|---|---|---|
| 8 | 40 | 5 | 6.4 | 7 | 9 | 39 | 65 |
| 9 | 40 | 6 | 7.9 | 9 | 12 | 47 | 77 |
| 10 | 40 | 7 | 9.4 | 11 | 15 | 55 | 89 |
| 11 | 40 | 10 | 11.0 | 13 | 18 | 63 | 102 |
| 12 | 20 | 10 | 12.2 | 13 | 22 | 72 | 116 |
| 13 | 20 | 12 | 14.5 | 16 | 26 | 81 | 130 |
| 14 | 20 | 14 | 15.7 | 17 | 30 | 91 | 145 |

At these sizes the theorem's bound is far above the trivial n(n−1)/6, so the final number cannot be tested here; only the lines of the proof can, and they pass.

**Test 2 (EXACT, fractions). Blocks and heights**, n = 10..12, s = 1, 2, 3, 4, lower faces by brute force over all quadruples. Three kinds of heights, 24 trials each: (all4) each block above every affine function through four earlier points: chain holds 24/24, line (i) 0 failures of 1 212; (low) each block only just above the lower tetrahedra of the earlier points (my exact condition, heights not far apart): chain 24/24, line (i) 0 of 1 358; (rand) random heights: chain 2/24, line (i) fails 252 of 1 440. The bound (b) was never violated (it is far from tight at this size).

**Test 3 (EXACT N, positions in whole numbers). How large inside the class s = 1?**

| family | n = 12 | 20 | 30 | 40 |
|---|---|---|---|---|
| moment curve, natural order | 11 | 19 | 29 | 39 |
| random points on a paraboloid, random order | 12 | 26 | 43 | 59 |
| random points near a sphere, random order | 12 | 26 | 42 | 60 |

Hill climbing over positions and orders (exact N at each step, 3 restarts, 250 steps): best N = 8, 10, 12, 14, 17, 18, 21 for n = 8..14 (n(n−1)/6 = 9, 12, 15, 18, 22, 26, 30). N/n creeps from 1.0 to 1.5. This is a small search; it shows nothing about the order of growth. (For n = 30, 40 general position was not tested, only for n ≤ 20.)

**Is n^(3/2) reached inside the class? Honest answer: I do not know.** What I found by thinking (PROVED where marked, otherwise attempts):

- The known example with n^(3/2) members (two arcs with all segments, hubs joined to cells on a circle) is not a tower in the natural orders: each hub lies inside the hull of arc points on both sides of it, and the tetrahedra around a hub use arc points up to sqrt(m)/2 steps ahead, so the prefixes are not filled. (Argument only, not a proof that no order works.)
- PROVED from (*) and (**): for N ≥ c·n^(3/2) with s = 1, a fixed share of ALL surface edges of the growing hull, at a fixed share of all times, must be low pairs waiting for their top corner, with waiting times of order sqrt(n); and most new points must see a region of the hull with about sqrt(n) corners on its rim.
- PROVED: no "banded" design works (every member lies within 3R consecutive points of the order, R members at each top corner, R > 18): the waiting pairs at any time lie among the last 3R points, which span at most 9R surface edges, but by (*) and (**) the average number of waiting pairs is at least R(R+1)/2.
- The moment curve (every new point sees all earlier ones, about n²/2 edges in T) gives only N = n − 1: every triangle contains two neighbours in the order.
- Parallel "rails" (points on a slightly bent cylinder; a new point just outside a flat strip between two rails sees the whole ladder and takes all its rungs, about sqrt(n) members at once) give only O(n): the number of pairs of rails that are ever neighbours on the hull is linear in the number of rails.
- A new point's fresh edges all end at that point, so at most one of them can be used by any one later point; a point with sqrt(n) fresh edges needs sqrt(n) different later points that each see it on the rim of their visible region without burying its other edges. I could not arrange this, and could not show it impossible.

So the class might give only O(n) (or n times a slowly growing factor), but I have no proof; the gap between n and n^(3/2) inside the class is open as far as this reading goes. A clean sub-question: points on a paraboloid, where the placing division is the history of adding points one by one to a Delaunay triangulation in the plane, and members with top corner c are a set of disjoint edges on the closed hole that c opens.

---

## 5. The picture in 4-space (one paragraph)

Lift each point to (x_i, h_i) in 4-space; the convex shape is the hull of the lifted points with everything above it, and the lower faces are its bounded sides. The exact condition of section 3 says: every later lifted point lies above the hyperplanes of all lower sides built so far, and (if it is a corner) outside the upright cylinder over the hull of the earlier points; so a new block never removes a side, it only sees the upright (unbounded) sides and adds a rim around what exists. For heights Q^i the judge's picture is right: the map (x, h) → (x/h, 1/h) is a projective map (heights positive) that sends the upward direction at infinity to one finite point O; the shape becomes the hull of O and the image points, the lower faces become the sides that do not contain O, and block i lands at distance about Q^(−i) from O, in the directions (x, 1): each later block is a copy of its 3-space picture shrunk by another factor Q toward the ONE point O (O itself is not one of the points; seen from O the whole set looks like the original points in 3-space). For s = 1 this is the placing construction in 4-space seen from O. What I can NOT confirm is the same sentence for the whole class: the chain condition is weaker than "heights Q^i", and I did not prove that every division with a chain (for blocks, s > 1) can also be produced by heights of that kind; for s = 1 it can, because the division is fixed by positions and order.

---

## 6. What I did not check

- Row 11 (the constants sqrt(3) and sqrt(12)) is my own derivation; no second person has read it.
- The final bound cannot be tested numerically at n ≤ 40 (it is above the trivial bound until n is about 110); only the lines of the proof were tested.
- Largest families come from an integer-program solver (HiGHS), cross-checked against my own exact search on 60 small cases only.
- No test with blocks at n > 12; no test of a tower with large blocks near the bound n·s/2.
- Whether every tower with s > 1 comes from heights of type Q^i; whether the known n^(3/2) example becomes a tower in some cleverer order; whether the class is O(n). All open here.
- No literature search (not allowed in this task).
