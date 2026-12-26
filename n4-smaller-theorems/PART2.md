# Part 2. Smaller theorems on edge-disjoint triangles of convex shapes in 4-space (Addendum 55)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in.
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
> Nothing in this part is checked in Lean.

## Plain-language summary

**The question.** Take a convex shape in 4-dimensional space with n corners whose surface is made of tetrahedra. Pick triangles of its surface so that no two of them share an edge. Can their number stay above a fixed share of n² for large n? We expect the answer no. If the answer is no, the constant in Bihan's question for four variables is 1/8 (see Addendum 50). Nobody has a proof.

**What is shown here.** Statements about special classes of shapes, about special positions, and about triangles in ordinary space.

1. If the surface can be built by placing the points (or blocks of points) one after another, each outside the hull of the earlier ones, there are only about n^(3/2) such triangles.
2. The largest share of n² cannot jump up and down with n: a large example contains good examples of every smaller size.
3. For shapes that have one edge joined to every corner, the question is about a polygon with corners that move up and down at constant speed. If all changes go one way, there are at most about n^(3/2) triangles. In the version without heights we know one pattern that had a fixed share of n² triangles at every size that we ran. It cannot be carried out with heights in its natural order (the six-triangle theorem).
4. For the small sizes that we settled, everything that counting pairs allows is reached. So small examples say nothing about large n.
5. Several statements say exactly when triangles in ordinary space can be faces of one convex shape in 4-space.

**What this does not say.** None of these statements proves the general claim, and none of them brings the constant 1/8 nearer by itself. Each one covers a class, or is a tool, or tells us which arguments cannot be enough.

## B0. Setting and words

- *Shape*: the convex hull of n points of 4-space, no five of them on a hyperplane, all of them corners. Its surface is made of tetrahedra. *Face*: here always a triangle of the surface.
- *Family*: a set of faces, no two with a common edge. Its triangles are *members*. **L(n)** is the largest size of a family over all shapes with n corners.
- *Pair bound*: the three pairs of corners of the members are all different, so a family on n corners has at most n(n−1)/6 members.
- *Edge-disjoint triangle statement* (open): L(n)/n² → 0.
- *Heights.* Give every point p of a finite set in 3-space a number h_p. A triangle abc of the set is a *lower face* if some affine function is equal to h at a, b, c and smaller than h at all other points. A set of triangles has *common heights* if one choice of h makes all of them lower faces. The points (p, h_p) lie in 4-space, and lower faces are faces of their convex hull. (Points that are not corners of this hull can be left out; L does not fall when n grows, see B2, step (3).) Conversely, a point placed just outside one tetrahedron of a shape sees only that tetrahedron. Send it to infinity by a projective map. Then the other tetrahedra become the lower ones. Every face lies in two tetrahedra, so every face becomes a lower face. So L(n) is also the largest number of triangles with common heights, no two with a common edge, on n points of 3-space in general position.
- *Free* triangles in 3-space: two of them never cross and never share an edge.
- *Order n^(3/2)*: at most, or at least, a fixed multiple of n^(3/2), as said.

Tags say how a statement was checked. ONE READER means: one reader (Claude) who did not write the proof derived it again.

---

## B1. Points placed one after another: the tower theorem

**Words.** P is a set of points in 3-space, no four on a plane. T is a division of the convex hull of P into tetrahedra with corners in P, *face to face*: two tetrahedra meet in a common triangle, edge or corner, or not at all. A family is now a set of triangles of T, no two with a common edge. A *chain* is a growing sequence V_1 ⊂ V_2 ⊂ … ⊂ V_m, V_m the set of all n corners of T. The *blocks* are V_1 and V_i minus V_(i−1). Every block has at most s points. H_i is the hull of V_i, and e_i is its number of edges (1 for two points).

**Hypothesis (H).** Whenever V_i has at least 4 points, the tetrahedra of T with all corners in V_i fill H_i.

For s = 1 this is exactly the *placing division* for the order of the points: each point lies outside the hull of the earlier ones and is joined to all sides of that hull that it sees.

**Theorem B1 (THREE READERS).** Under (H) every family has at most 1.5·n·s + 5·n^(3/2) members. For s = 1 it has at most 2.5·n^(3/2) + n members.

*Lemma 1.* Let abc be a triangle of T with a, b in V_i and c not in V_i. Then ab is an edge of the convex body H_i.
*Proof.* For at most three points in V_i this is clear. Otherwise no inner point p of the triangle abc lies in H_i. If it did, p would lie in a tetrahedron S of T with corners in V_i. The triangle abc and S meet in a common face that contains the inner point p of abc, so this face is abc, and c is a corner of S, which is false. The segment ab lies in H_i. If an inner point of ab were an inner point of H_i, points of the open triangle abc near it would lie in H_i. So the inside of ab lies on the surface of H_i. A plane that touches H_i at an inner point of ab contains ab, and it meets H_i in an edge or a side triangle, because no four points lie on a plane. The points a and b are among the corners of that edge or triangle. ∎

*Lemma 2.* If ab is an edge of H_j and a, b lie in V_i, i < j, then ab is an edge of H_i. (The plane that touches H_j exactly in ab touches H_i exactly in ab.) ∎

*Proof of the theorem.*
(1) *Members with two corners in one block.* Different members have different pairs of corners, and a block with g points has at most g(s−1)/2 pairs. So there are at most n·s/2 of them, and none for s = 1.
(2) *Members with corners in three different blocks* j < k < i; c is the corner in block i, b in block k, a in block j. For every t with k ≤ t ≤ i − 1 the pair ab is an edge of H_t (Lemma 1). Different members have different pairs ab. So the numbers i − k, added over these members, give at most E = e_1 + … + e_(m−1).
(3) Fix a whole number K ≥ 1. Members with i − k ≤ K: for a fixed c their corners b are different (two members do not share the edge bc) and lie in the K blocks before block i. So there are at most n·K·s of them. Members with i − k ≥ K + 1: at most E/(K+1) by (2).
(4) *s = 1.* A convex body with v ≥ 3 corners has at most 3v edges, so E ≤ 3(1 + … + (n−1)) < 1.5·n². Take K = ⌈(1.5n)^(1/2)⌉. The sum is less than n((1.5n)^(1/2) + 1) + 1.5n²/(1.5n)^(1/2) = 2·(1.5)^(1/2)·n^(3/2) + n < 2.5·n^(3/2) + n.
(5) *General s.* (H) stays true if some V_i are left out. Merge a block with the block before it as long as the merged block has at most s points. Then two neighbouring blocks have more than s points together, so for the new number m′ of blocks (m′ − 1)·s < 2n, and E ≤ 3n(m′ − 1) < 6n²/s. If s ≤ (6n)^(1/2), take K = ⌈(6n)^(1/2)/s⌉: the sum is less than n·s/2 + n(6n)^(1/2) + n·s + n(6n)^(1/2) < 1.5·n·s + 4.9·n^(3/2). If s > (6n)^(1/2), take K = 1: the sum is less than 1.5·n·s + 3n²/s < 1.5·n·s + 1.3·n^(3/2). ∎

**Remarks.** (i) Heights that belong to the class: heights near Q^i on block i with Q large compared with the positions. In 4-space all later blocks then lie closer and closer to one point. (ii) So a family with ε·n² members cannot come from such a chain with blocks smaller than about ε·n/2 points, when n is large. (iii) It is not known whether the order n^(3/2) is reached in this class. (iv) The bound is below the pair bound only for n above about 240.

**Checks.** 24,822 cases of Lemma 1 on 220 placing divisions (n = 8 to 14) and 2,570 cases with blocks and heights, exact arithmetic, no failure. Control with random heights: the statement fails, as it should.

---

## B2. The share of n² cannot jump: Theorem Q

**Theorem B2 (ONE READER, given the published shallow cutting lemma).** There is a constant c such that for all whole numbers 3 ≤ k ≤ n

 L(n) ≤ c·(n/k)²·L(2k).

**Consequences.** (a) If L(K)/K² tends to 0 along one sequence of sizes K, then it tends to 0 for all n. (b) If L(n) ≥ ε·n² for infinitely many n, then L(K) ≥ (ε/4c)·K² for every even K ≥ 6, and for every k each of those large sets has a subset of at most 2k points that holds at least (ε/c)·k² members of the family.

**The lemma used** (Matoušek, *Reporting points in halfspaces*, Computational Geometry 2 (1992) 169 to 186). Take n hyperplanes in d-space, none vertical. The level of a point is the number of hyperplanes strictly below it. For 1 ≤ k ≤ n and 1 ≤ r ≤ n there are at most C_d·r^⌊d/2⌋·(1 + kr/n)^⌈d/2⌉ simplices (some may be unbounded) that cover all points of level at most k, each crossed in its inside by at most n/r of the hyperplanes. We read this lemma as quoted in two later papers (Har-Peled, Kaplan, Sharir, arXiv 1601.04755; Chan, Tsakalidis, SoCG 2015), not in the paper of 1992.

*Proof.* A *cap* of a point set P is the part of P on one open side of a hyperplane.
(1) *Few sets hold all small caps.* Claim: there are at most c_0·(n/k)² subsets of P, each with at most 2k points, so that every cap with at most k points lies in one of them. If k ≥ n/2, take P itself. Let k < n/2. To a point p = (p′, p_4) belongs the hyperplane p\* : x_4 = p′·x′ − p_4. To a hyperplane g : x_4 = a′·x′ − a_4 belongs the point g\* = (a′, a_4). Then p lies strictly above g exactly if p\* lies strictly below g\*. Given a cap, shift and tilt its hyperplane a little, so that it contains no point of P and is not vertical; the cap stays the same. Caps above g: apply the lemma to the n hyperplanes p\* with d = 4 and r = n/k. There are at most 4·C_4·(n/k)² simplices, each crossed by at most k hyperplanes. Keep a simplex D only if it contains a point x of level at most k that lies on no p\*. Let S_D be the set of p whose p\* passes strictly below some point of D. If p is in S_D, then p\* lies below x (at most k such p), or p\* lies above x and below another point of D, so it crosses the inside of D (at most k such p). So S_D has at most 2k points. A cap with at most k points is the set of p with p\* below g\*, and g\* lies in some kept D, so the cap lies in S_D. Caps below g: reflect the fourth coordinate and do the same. This proves the claim.
(2) *A face with its three corners is a cap.* A function that is 0 on the face and positive at all other points, lowered by a small number, cuts off exactly the three corners.
(3) *L does not fall.* Place an additional point very near the centre of one tetrahedron of the shape, just outside. Every old corner stays a corner, and every old face stays a face: add the functions of its two tetrahedra; at least one of them is clearly positive at the additional point and the other is as near to 0 as we like. So L(n+1) ≥ L(n).
(4) *Count.* Take a set P with a family of L(n) members and the subsets of (1). The three corners of each member lie in one of them, S say. After the other points are deleted the member is still a face, and two members still share no edge. So S holds at most L(2k) of them. Add over the at most c_0(n/k)² subsets. ∎
(a) and (b) follow at once; for odd K use L(K−1) ≤ L(K).

**What this does not do.** The argument works in 5-space as well, with the same power of n. So it cannot tell dimension 4 from dimension 5. Any gain over the constant c would be the open statement itself.

---

## B3. Points on chains of one diagonal map

Work with vectors of R⁵; a point p of 4-space is the vector (1, p), and positive multiples count as the same point. A triple is a face if a linear function is 0 on it and positive on all other vectors. Let D be a diagonal map with five different positive entries d_1, …, d_5. Put Λ = d_max/d_min, θ = (smallest |d_l − d_l′|)/d_min, ρ = smallest |log(d_l/d_l′)|, κ = θ/(3Λ(Λ−1)), B = 1 + 4·log(1/κ)/ρ. A point set P splits into *chains* a, Da, D²a, … (longest runs inside P). A point that D only multiplies by a number is a chain of its own and counts as a point without neighbours. R is the number of chains.

**Theorem B3.** Let P have n points on R chains of D. Suppose that every point whose two chain neighbours Da and D⁻¹a lie in P has no zero coordinate. Then every family has at most (10B + 1)·R·n members.
(ONE READER for the statement in this form; Lemmas 1 and 2, with a smaller constant, were read by more. See "Checks".)

So a box {G_1^(i_1)···G_k^(i_k) h : 0 ≤ i_1, …, i_k < m} with n = m^k different points, none with a zero coordinate, and G_1 diagonal as above, carries at most (10B + 1)·n^(2−1/k) members (take D = G_1; there are at most m^(k−1) chains). The other maps need not be diagonal.

*Lemma 1.* Let t_1, …, t_5 be real, not all 0, with Σ t_l = 0, Σ d_l t_l ≥ 0 and Σ t_l/d_l ≥ 0. Let M be the largest |t_l|. Then at least three indices have |t_l| ≥ κM.
*Proof.* Five numbers with gaps at least θ·d_min give Λ ≥ 1 + 4θ, so κ < 1/12. Let |t_l| = M. If all other |t| are below κM, then |Σ t| ≥ M − 4κM > 0, which is false. Suppose exactly one other index l′ has |t_l′| ≥ κM. Put T = t_l and t_l′ = −T − (sum of the other three t_j). Then Σ d t = T(d_l − d_l′) + Σ_j (d_j − d_l′)t_j and Σ t/d = T(1/d_l − 1/d_l′) + Σ_j (1/d_j − 1/d_l′)t_j. The two main terms have opposite signs, so one of them is negative. If it is the first, it is at most −Mθd_min, and the rest is smaller than 3κM(d_max − d_min) = Mθd_min/Λ. So Σ d t < 0, which is false. If it is the second, it is at most −Mθd_min/d_max², and the rest is smaller than 3κM(1/d_min − 1/d_max) = Mθd_min/d_max². So Σ t/d < 0, which is false. ∎

Call {a, b} *balanced* if κ² ≤ |a_l b_l′|/|a_l′ b_l| ≤ κ⁻² for two indices l ≠ l′.

*Lemma 2.* A face whose three corners all have both chain neighbours in P contains a balanced pair.
*Proof.* Let y be the function of the face and a a corner. Put t_l = y_l a_l. Then Σ t_l = y(a) = 0, Σ d_l t_l = y(Da) ≥ 0, Σ t_l/d_l = y(D⁻¹a) ≥ 0. The t_l are not all 0, because a has no zero coordinate. By Lemma 1 the set I(a) of indices with |y_l a_l| ≥ κ·max_j |y_j a_j| has at least three elements. Three subsets of {1, …, 5} with at least three elements each cannot pairwise share at most one element, because 9 − 3 = 6 > 5. So for two corners a, b there are l ≠ l′ in both sets. Then |y_l a_l|/|y_l′ a_l′| and |y_l b_l|/|y_l′ b_l′| both lie between κ and 1/κ. Divide them. ∎ (Here dimension 4 is used. With six coordinates the count of indices does not close.)

*Proof of the theorem.* A corner without both neighbours is an end of a chain. There are at most 2R of these, and each lies in at most (n−1)/2 members. So they account for at most R·n members. All other members contain a balanced pair, and a pair lies in at most one member. The corners of this pair have both neighbours, so no point of their chains has a zero coordinate. Between two such chains {D^i h} and {D^j h′} the quotient of the pair (i, j) is (d_l/d_l′)^(i−j) times a constant. So for given l, l′ the number i − j has at most B values, and each value has at most as many pairs (i, j) as the shorter chain has points. There are 10 pairs {l, l′}. Added over all pairs of chains this gives at most 10·B·R·n. ∎

---

## B4. Shapes with an edge joined to every corner

### B4.1 The polygon form

Let the shape have an edge uv that forms a face with each of the other m corners.

**Polygon form.** z_1, …, z_m are the corners of a strictly convex polygon in the plane, in this cyclic order. Each corner has a height s_i + θ·d_i at time θ. A triangle of corners *occurs at time θ* if all other corners lie strictly above the plane of its three lifted corners. At a general time the occurring triangles divide the polygon. Two members of a family may have only one common corner; the sides of the polygon count as edges. **R2(m)** is the largest size of a family of triangles that occur, over all polygons and heights with m corners.

**Proposition B4.1 (ONE READER).** Among shapes with m + 2 corners that have such an edge uv, the largest family has at least R2(m) and at most R2(m) + m members. So for these shapes the edge-disjoint triangle statement is the same as **R2(m)/m² → 0**. This is open.
*Proof.* Send a hyperplane that meets the shape exactly in uv to infinity. The points u and v become two directions, and the other corners become points (z_i, s_i, t_i), z_i in the plane, u and v being the directions of the last two coordinates. The triangle uvz_i is a face exactly if z_i is a corner of the convex hull of all z_j. So the z_i form a strictly convex polygon. A face without u and v is given by a function that is smallest exactly on its three corners and grows in both directions u and v. So it is a lower face for the heights αs + βt with α, β > 0. Divide by α + β and put θ = β/(α + β). So the heights are (1 − θ)s + θt with 0 < θ < 1, and these have the form s + θ·d. Read backwards, let a polygon with heights s + θ·d be given. Each occurring triangle occurs on an open interval of times, so there is a number T such that all of them occur at times between −T and T. Take the points (z_i, s_i − T·d_i, s_i + T·d_i) and the two directions u, v. The time θ′ = (θ + T)/(2T) lies between 0 and 1, and (1 − θ′)(s − Td) + θ′(s + Td) = s + θd. So all these triangles are faces of the shape. All conditions are strict, so the points can be moved a little into general position. A family has at most one member with both u and v, and the members with u only, or with v only, use different corners in pairs. So at most m members contain u or v. ∎

Without heights the statement may be false. There is a rule, the *honeycomb*, for a sequence of divisions of a polygon in which no diagonal comes back after it was removed, and which showed about m²/32 triangles, no two with two common corners, at every size that we ran: three programs, 580 pairs of parameters up to m = 138, and m = 222. A proof for all sizes is not written. If the rule holds for all sizes, a proof of the statement must use that the heights move at constant speed.

### B4.2 All changes one way

When the division changes, one diagonal of a quadrilateral of corners i < j < k < l is replaced by the other. The sequence is *monotone* if {i, k} is always replaced by {j, l}.

**Theorem B4.2 (TWO READERS).** In a monotone sequence every family has at most 32·m^(3/2) + 2m members.

*Proof.* Let 1 ≤ p < q < m, X = {1..p}, Y = {p+1..q}, Z = {q+1..m}.
(1) *Every division has exactly one triangle with a corner in each group.* Count pairs (edge between X and Y, triangle that contains it). The side {p, p+1} lies in one triangle, every such diagonal in two. A triangle with corners in X and Y only has two such edges, a triangle with corners in all three groups has one. So the number of the latter is odd. A second one would lie in one of the three parts cut off by the first, and each part misses a group. Call it the *central* triangle (a, b, c) for (p, q).
(2) *How it changes.* It changes only when one of its edges is replaced. Edge ab, other corner v with a < v < b: in a < v < b < c the diagonal ab is of the kind {i, k}, so this is allowed. Then a rises to v or b falls to v. Edge bc, other corner b < v < c: bc is of the kind {j, l}, not allowed. Edge ac, other corner v > c: allowed, c rises. Edge ac, other corner v < a: ac is of the kind {j, l}, not allowed. So a never falls, b never rises, c never falls.
(3) So for intervals I, J, K there are at most |I| + |J| + |K| − 2 central triangles for (p, q) with a in I, b in J, c in K. A triangle a < b < c of the sequence with a ≤ p < b ≤ q < c is central for (p, q).
(4) *Count.* Let h ≥ 1. Members with b − a ≤ h are fixed by (a, b): fewer than mh. The same for c − b ≤ h. The other members fall into classes G < b − a ≤ 2G, H < c − b ≤ 2H with G = 2^u h, H = 2^v h. Let p be the least multiple of G that is ≥ a, and q the least multiple of H that is ≥ b. Then a > p − G, b ≤ p + 2G, b > q − H, c ≤ q + 2H. There are at most m/G values of p. For each of them there are fewer than 2G/H + 2 values of q. For each (p, q) there are at most G + min(H, 2G) + 2H members by (3). For G ≥ H the product is at most (m/G)(4G/H)(4G) = 16mG/H. For G < H there are at most three values of q, and the product is at most (m/G)·3·3.5H = 10.5mH/G. So each class has at most 16·m·2^|u−v| members. The sum of 2^|u−v| over the classes is below 8m/h. Together: at most 2mh + 128m²/h members. Take h = ⌈8m^(1/2)⌉. ∎

If every corner of the central triangle changes its direction at most k times, for every (p, q), the bound becomes 32·(3k+1)^(1/2)·m^(3/2) + 2m (ONE READER; same proof on 3k + 1 stretches of time). In the honeycomb k is about m/8.

### B4.3 The six-triangle theorem

**Theorem B4.3 (TWO READERS; hand proof).** Let p, q, r, y1, y2, y3, y4, z1, z2, z3, z4 be corners of a strictly convex polygon in this cyclic order, with any heights s + θ·d. There are no times t1 < t2 < t3 < t4 < t5 < t6 at which the triangles

 M1 = (q, y4, z1), M2 = (r, y3, z1), M3 = (p, y4, z2), M4 = (q, y2, z3), M5 = (r, y1, z3), M6 = (p, y2, z4)

occur in this order.

**Three rules.** Let four corners 1, 2, 3, 4 lie in this cyclic order. At a general time exactly one of the diagonals 1-3 and 2-4 is the lower one.
- *Rule 1. The lower diagonal changes at most once.* The diagonals cross, so there are positive numbers with λ1·P1 + λ3·P3 = λ2·P2 + λ4·P4 and λ1 + λ3 = λ2 + λ4. Put W = λ1h1 + λ3h3 − λ2h2 − λ4h4. The λ depend on the positions only, so W is a linear function of θ. W < 0 means diagonal 1-3, W > 0 means diagonal 2-4.
- *Rule 2.* If abc occurs and k is another corner, then the lower diagonal of {a, b, c, k} is the one that does not end at k. (abc is a lower face of these four corners.)
- *Rule 3. The lower faces of five corners form a fan:* all three of them share one corner v, and each of the four quadrilaterals with v has its lower diagonal at v. (A division of a pentagon is a fan. Take away a corner w other than v. A fan triangle without w stays a lower face, and it contains a diagonal from v of the remaining quadrilateral.) So a member whose corners lie among the five is one of the three fan triangles.

*General position.* The conditions "M_i occurs at t_i" are strict. For a quadrilateral and a time, W = 0 is one non-trivial linear condition on s. So s can be moved a little until W ≠ 0 for all quadrilaterals at all six times.

*Proof of the theorem.* "(a,b,c,d): x-y at t" says that x-y is the lower diagonal of these four corners at time t.
- **A.** At t2, five corners q, r, y3, y4, z1: M2 has the diagonals r-z1 and y3-z1, so the fan is at z1, and (q,r,y4,z1): r-z1. At t1, M1 and Rule 2 give (q,r,y4,z1): q-y4. By Rule 1: **(q,r,y4,z1): r-z1 at t3.**
- **B.** At t4, M4 and Rule 2 give (q,r,y2,z3): q-y2. At t5, five corners q, r, y1, y2, z3: M5 has the diagonals r-z3 and y1-z3, so the fan is at z3, and (q,r,y2,z3): r-z3. By Rule 1: **(q,r,y2,z3): r-z3 at t6.**
- **C.** At t6, five corners p, r, y2, z3, z4: M6 has the diagonals p-y2 and y2-z4, so the fan is at y2, and (p,r,y2,z3): p-y2. Now take the five corners p, q, r, y2, z3 at t6. The last fact excludes fans at r and z3. Step B excludes fans at q and y2. So the fan is at p: **(p,q,r,z3): p-r at t6.**
- **D.** At t4, five corners p, q, r, y2, z3: M4 has the diagonals q-y2 and q-z3, so the fan is at q, and (p,q,r,z3): q-z3. With C and Rule 1: **(p,q,r,z3): q-z3 at every time before t4, in particular at t3.**
- **E.** At t3. Five corners p, r, y4, z1, z2: M3 has the diagonals p-y4 and y4-z2, so the fan is at y4, and (r,y4,z1,z2): y4-z2. Five corners q, r, y4, z1, z2: the last fact excludes r and z1, step A excludes q and y4. So the fan is at z2, and (q,r,y4,z2): r-z2. Five corners p, q, r, y4, z2: M3 has the one diagonal p-y4, so the fan is at p or y4; r-z2 in (q,r,y4,z2) excludes y4. So the fan is at p: **(p,q,r,z2): p-r at t3.** Five corners p, q, y4, z2, z3: M3 has the diagonals p-y4 and p-z2, so the fan is at p: **(p,q,z2,z3): p-z2 at t3.**
- **F.** Five corners p, q, r, z2, z3 at t3. A fan at p would give (p,q,r,z3): p-r, against D. A fan at q would give (p,q,z2,z3): q-z3, against E. A fan at r would give (p,q,r,z3): p-r, against D. A fan at z2 would give (p,q,r,z2): q-z2, against E. A fan at z3 would give (p,q,z2,z3): q-z3, against E. No fan is left, against Rule 3. ∎

The proof uses only t1 < t2 < t3 < t4 and t4 < t5 < t6. A second reader's chain needs only t5, t6 > t4.

**Orders of time (EXACT and computer proof).** Of the 720 orders of the six triangles exactly 268 occur with real heights; for each there is an example in whole numbers or fractions, found by two searches. The other 452 contradict the three rules (solver runs, and plain forcing without case distinction).

**A second list (TWO READERS, one of them by solver).** With thirteen corners p, q, r, y1..y4, z1..z6 the triangles (q,y4,z1), (r,y3,z2), (p,y4,z3), (q,y2,z4), (r,y1,z5), (p,y2,z6) never occur in this order. The proof is a list of 16 given facts and 29 forced steps, found by machine and checked by hand.

**Consequence for the honeycomb.** Its corners are X_1..X_A, Y_1..Y_B, Z_1..Z_C in cyclic order with R rows, B = A + 2R − 1, C = 2R − 1. Row 1 has the members (X_a, Y_(B+1−a), Z_1), a = 1..A; then (X_A, Y_(B−A), Z_2); row 2 has (X_a, Y_(B−1−a), Z_3), a = A−1..1; then (X_1, Y_(B−3), Z_4); row 3 has (X_a, Y_(B−3−a), Z_5), a = 1..A; then (X_A, Y_(B−4−A), Z_6); row 4 has (X_a, Y_(B−5−a), Z_7), a = A−1..1; and so on. For R ≥ 4 and A ≥ 4 put p, q, r = X_a, X_(a+2), X_(a+3) with 1 ≤ a ≤ A − 3, b = A + 2R − 2 − a, y1..y4 = Y_(b−5), Y_(b−4), Y_(b−1), Y_b and z1..z4 = Z_1, Z_3, Z_5, Z_7. Then M1 to M6 are members in this order. **So for R ≥ 4 and A ≥ 4 no convex polygon with heights s + θ·d shows the honeycomb's members in the order of its walk or in the reversed order.** Already the first 3A + 5 members cannot be shown in that order. Not excluded: the same triangles in another order of time.

### B4.4 One turn costs nothing: rules for every length

**Theorem B4.4 (ONE READER; proof plus a finite exact computation).** For every A ≥ 1 a convex polygon with 2A + 6 corners and heights exist that show one row of the honeycomb and then the next row back: 2A members in the order of the walk. Put q = 1/64. The corners, in cyclic order X_1..X_A, Y_1..Y_(A+3), Z_1, Z_2, Z_3, are

- X_a = (−16^(−a), −16^(−2a)/1000), s = 256^(−a), d = 4^(−a);
- Y_b = (2·16^(−j), −4·16^(−2j)/1000), j = A + 4 − b, s = 256^(−j), d = −4^(−j);
- Z_1 = (q^A/100, −1000/q^A), s = 0, d = 1; Z_2 = (0, −1000/q^A − 1), s = d = 0; Z_3 = (−q^A/100, −1000/q^A), s = 32q^A, d = −1.

The members are (X_a, Y_(A+4−a), Z_1) at θ = −12q^a for a = 1..A; (X_A, Y_3, Z_2) at θ = 8q^A; (X_a, Y_(A+2−a), Z_3) at θ = q^a for a = A−1..1.

*Proof idea.* X and Y lie on one flat arc, the Z are far away. The plane through a member (i, j, Z) differs from the line through the two lifted arc points by a term with factor β, |β| < 1. After the scaling x → 16^a x, s → 256^a s, θ → 64^a θ every member of a row gives the same six polynomials of degree 4, for every a and A. They are positive at all powers of 4 that belong to other corners: 48 evaluations and 12 sign certificates in exact arithmetic. Full proof: file [proofs/P869.md](proofs/P869.md), part 3.

In the same way (ONE READER): the turn at the other end of a row, for every A ≥ 1; three rows of the honeycomb in the order of its walk (3A + 1 members on 2A + 10 corners), and a rule with four rows (4A members on 2A + 11 corners), for every A ≥ 2. The added row of the four-row rule is not the fourth row of the honeycomb, so there is no conflict with B4.3. Full proofs: file [proofs/P870.md](proofs/P870.md). All these families are linear in the number of corners.

### B4.5 Exact values for small polygons

**Theorem B4.5 (EXACT).** R2(m) = 4, 7, 8, 12, 13, 17 for m = 6, 7, 8, 9, 10, 11, and 19 ≤ R2(12) ≤ 20.

*Upper bounds.* Each corner lies in at most ⌊(m−1)/2⌋ members, so there are at most ⌊m⌊(m−1)/2⌋/3⌋ = 4, 7, 8, 12, 13, 18, 20 members for m = 6 to 12. For m = 11, 18 members would use 54 of the 55 corner places. Then one corner lies in 4 members and misses two pairs, and the other ends of these two pairs lie in 5 members, that is, have all pairs covered. Contradiction. So at most 17.

*Example for m = 11* (heights (1 − θ)s + θt, 0 < θ < 1; corners 0 to 10 in counterclockwise order):

| corner | z | s | t |
|---|---|---|---|
| 0 | (8623224, 6002698) | 5000000000000 | 195000000000000 |
| 1 | (3155837, 8539202) | 41777607307500 | 158222392692500 |
| 2 | (−2704302, 11239898) | 81292717884000 | 118576020176000 |
| 3 | (−6981013, 7785743) | 101834613568500 | 46863106331500 |
| 4 | (−8157086, 947632) | 38508352382500 | 134064271577500 |
| 5 | (−9139745, −4874952) | 5000000000000 | 195000000000000 |
| 6 | (−4198754, −7566511) | 99724224300000 | −90275775700000 |
| 7 | (−886578, −9117183) | 70658039677500 | −61034341657500 |
| 8 | (3429939, −7886346) | 20206865594500 | 22967151945500 |
| 9 | (8019365, −6355165) | −1960994037500 | 78803126857500 |
| 10 | (10142559, 0) | −12489275976500 | 161858543156500 |

The 17 members: 1-2-5, 0-5-10, 5-8-9, 4-9-10, 0-3-4, 4-5-7, 4-6-8, 1-3-10, 2-8-10, 0-1-8, 2-3-9, 3-7-8, 1-6-9, 3-5-6, 0-7-9, 0-2-6, 6-7-10. Each one occurs during an interval of times of its own; the shortest interval has length 0.00023.
The example with 19 members on 12 corners is in the file `r2_m12_19.json`.
Values for m ≤ 10 were confirmed by a reader with a program of his own. The examples for m = 11 and 12 passed three separately written programs (four with the one of this text), and reader B546 confirmed both with a program of its own.

**Meaning.** Up to 11 corners real heights reach everything that counting pairs allows. So small sizes say nothing about R2(m)/m² for large m.

### B4.6 What the sign rules cannot do

**Theorem B4.6 (ONE READER; computer proof in two encodings for 5, 6 and 7 corners, which is enough).** Call a *sign solution* a choice of signs for all fivefold determinants of the lifted corners and the two directions at infinity that obeys all three-term relations between determinants. Take any assignment of times and directions to the quadrilaterals that obeys Rule 1 and the exact form of Rule 3 for five corners (20 types), with all times on one line. Then it comes from a sign solution with the same lower faces.

So no rule that follows from the three-term relations, on any number of corners, forbids a family that these two rules allow. And they allow largest packings: 7, 8, 12, 13, 17, 20 triangles for m = 7 to 12 (EXACT solutions, checked by a second program). So the method of B4.3 alone cannot settle whether R2(m)/m² → 0. A proof must use something that real positions have and that does not follow from these relations. "All times lie on one line" is such a condition: there is a sign solution on 7 corners that breaks it (EXACT).
Full proof: file [proofs/P875.md](proofs/P875.md), part 5.

---

## B5. Triangles in ordinary space and common heights

### B5.1 Two triangles

**Proposition B5.1 (TWO READERS).** Two triangles in 3-space with at most one common corner that do not cross always have common heights.
*Proof.* Only the corners of the two triangles matter: other points can be given very large heights. *Disjoint:* an affine function f separates them, f < 0 on t and f > 0 on t′. Put h = |f| at the corners. For t use −f, for t′ use f. *Common corner v:* the two cones from v over the triangles meet only in v. So a linear function g is positive on the first cone and negative on the second, outside v. Put h(x) = |g(x − v)|. For t use g(x − v), for t′ use −g(x − v). ∎
**Consequence.** A contradiction that uses only two faces is a statement about triangles in 3-space. There, order n² free triangles exist (Pak, hexagon:2612.06757). So an argument for the edge-disjoint triangle statement that compares two faces at a time cannot work. Convexity acts through three or more faces.

### B5.2 Any number of triangles

Write C_i for the cone in R⁴ over the points (x, 1), x in the triangle t_i.

**Theorem B5.2 (ONE READER).** Triangles t_1, …, t_k of 3-space, any two of which share at most one corner, have no common heights exactly if there are vectors w_ij = −w_ji in C_i − C_j, one for each pair, with Σ_j w_ij = 0 for every i, such that in at least one of them a corner that t_i and t_j do not share is used with positive weight.
If k = 3 and no two of the triangles cross, this means that from some viewpoint (a point or a direction) the three triangles overlap in a circle: 1 before 2, 2 before 3, 3 before 1, or the other way round (see Addendum 52). If two of them cross, there are no common heights either, but a viewpoint need not exist.
*Proof.* Common heights exist exactly if there are linear functions y_i with (y_i − y_j)(p) > 0 for corners p of t_i that are not corners of t_j, and = 0 for shared corners. (Put h_p = y_i(p).)
*A system w excludes heights.* Write w_ij = u_ij − u_ji with u_ij in C_i. Then 0 = Σ_i y_i(Σ_j w_ij) = Σ_(i<j) (y_i − y_j)(w_ij) = Σ_(i<j) [(y_i − y_j)(u_ij) + (y_j − y_i)(u_ji)]. No term is negative, and one is positive. Contradiction.
*No heights give a system w.* By Motzkin's theorem of the alternative there are weights ≥ 0 for the strict conditions, not all 0, and real weights for the equalities, whose combination vanishes. A shared corner p of t_i and t_j occurs in the equality for (i, j) and for (j, i). Put a positive total into (i, j), and a negative total with changed sign into (j, i). Collect the terms: vectors u_ij in C_i with Σ_j (u_ij − u_ji) = 0 for every i. Put w_ij = u_ij − u_ji. ∎

**Example B5.3 (EXACT).** For four triangles one viewpoint is not enough. The triangles
(2,1,0)(−4,2,0)(2,4,−1); (3,−3,0)(3,−4,0)(−4,1,−3); (−3,−3,−3)(3,−2,4)(1,−3,0); (−3,4,−3)(−1,3,−2)(−2,−3,2)
are pairwise disjoint. Every three of them have common heights, and no viewpoint sees a circle of three or of four of them. All four together have no common heights.

### B5.4 Two groups on two lines

**Theorem B5.4 (TWO READERS).** Let A, B, C be finite sets in 3-space, A on a line, B on a second line skew to the first, C arbitrary. A set of free triangles abc (a in A, b in B, c in C) has at most
 (2r + 2q + 4)|C| + 4⌈|A|/r⌉⌈|B|/q⌉(r + q − 1) + |A| + |B| + |C|
members, for all whole numbers r, q ≥ 1. With n points in each set this is at most 8·2^(1/2)·n^(3/2) + O(n). No heights and no convexity are used.

*Proof.* Pass to R⁴ by p → (p, 1). The two lines become planes V_1, V_2 through 0 with V_1 + V_2 = R⁴, and the triangles become cones that meet only in 0 or in the ray of a common corner. Write c = u + v, u in V_1, v in V_2.
(1) *Key.* Let u, v ≠ 0. Members abc and a′b′c′ with a′ strictly inside the cone of u and a, and b′ strictly inside the cone of v and b, cannot both occur. For a positive multiple of a′ is u + xa and a positive multiple of b′ is v + yb, x, y > 0. The sum of these two is c + xa + yb. It is an inner point of the cone abc and lies in the cone of the edge a′b′.
(2) *u = 0 or v = 0.* If u = 0, then c lies in V_2 and the edge bc fills a sector of V_2. Sectors of different members do not overlap. With the mirror case there are at most |A| + |B| + |C| such members.
(3) *The others.* For fixed c each a occurs at most once. Let I_c(a) be the set of points of A strictly inside the cone of u and a. On each side of u the sizes of I_c(a) are 0, 1, 2, …. So at most (2r + 2)|C| members have |I_c(a)| < r or a parallel to u, and at most (2q + 2)|C| have the same for b with q. The other members have one of four types (turning directions from a to u and from b to v). Cut A into ⌈|A|/r⌉ runs of at most r neighbouring points and B into ⌈|B|/q⌉ runs of at most q. If two members of one type have a, a′ in one run and b, b′ in one run, and a′ comes after a and b′ after b in the turning directions, then a′ is one of the r − 1 points next to a, so a′ lies in I_c(a). In the same way b′ lies strictly inside the cone of v and b. This is impossible by (1). So within a pair of runs the pairs (a, b) contain no two that are ordered in both coordinates, and there are at most r + q − 1 of them. Add over the types and the pairs of runs. ∎

The order n^(3/2) is reached: there are examples with (|A||B||C|)^(1/2) members (ONE READER; the coordinates are not printed here). Compare: with only one group on a line, order n² free triangles exist (Pak's points).
**For convex shapes:** if A and B lie in two planes of 4-space that meet in one point o, o not in the hyperplane of a tetrahedron of the surface, and C is arbitrary, a family of faces abc has at most twice this bound. If the planes meet in a line, there are at most 3(|A| + |B|).

### B5.5 Large sets of free triangles

**Theorem B5.5 (TWO READERS).** Let F be a set of N free triangles on n points, 3N ≥ 4n. From every general viewpoint at least 3N³/(64n²) pairs of members overlap. For N = εn² this is a share of at least 3ε/32 of all pairs.
*Proof.* Project from the viewpoint to a sphere. The 3N edges of the members are different, so they form a simple graph drawn on n points. By the crossing lemma it has at least (3N)³/(64n²) crossings of edges. Two members have at most 9 crossings of their edges with each other. If two edges cross in the picture, their triangles overlap from the viewpoint. ∎

**Theorem B5.6 (ONE READER).** Let A, B, C be disjoint groups in general position, v = |A| + |B| ≥ 3, and let the planes through three points of A ∪ B cut C into K classes. Then F has at most K(2v − 4) members abc. So εn² members force K of order εn.
*Proof.* Let c1, c2 lie on the same side of each of the four planes through three of a, a′, b, b′. If the segments ab and a′b′ cross as seen from c1, then the triangles abc1 and a′b′c2 cross. To see this write c1 in the basis a, a′, b, b′ (in R⁴). Crossing means that the signs are (+,−,+,−) or (−,+,−,+), and c2 has the same signs. In the first case c2 plus positive multiples of a′ and b′ equals a positive combination of a and b, so the segment ab meets the triangle a′b′c2. In the second case the segment a′b′ meets the triangle abc1. So for the members with c in one class the arcs ab, seen from one point of the class, do not cross. A planar graph with two groups and v points has at most 2v − 4 edges. ∎

---

## B6. Patchworks

A *patchwork* is a division of a point set by lower faces of heights H into pieces X_i, where each piece carries its own heights h^(i) and its own family F_i of triangles that are lower faces of X_i for h^(i); no two triangles of the whole union share an edge. Such a union can have triangles without common heights. Can patching refute the statement? Write R(n) for the largest size of a family with common heights on n points of 3-space, r(n) = R(n)/n².

**Theorem B6.1 (ONE READER).** A patchwork on n points has at most 2^N·R(n) + 4n²·sup_(v>N) r(v) members, for every N ≥ 8. So if R(n) = o(n²), every patchwork has o(n²) members. The same follows for patchworks inside patchworks, for every fixed number of layers.
*Proof.* Big pieces, with V_i > N points: a pair of points that is no edge of the hull of its piece lies in one piece only. A piece with V points has at most 3V − 6 hull edges, so the sum of V_i² over the pieces with V_i ≥ 8 is at most 4n². The piece X_i has at most R(V_i) = r(V_i)·V_i² members. Small pieces, with V_i ≤ N: give every point a random mark s = 0 or 1, and take the heights H + δs with a small δ > 0. If s = 0 on a member of F_i and s = 1 on the rest of X_i, this member is a lower face. This has probability at least 2^(−N). For one choice of marks all these members are lower faces for one choice of heights, and no two of them share an edge, so there are at most R(n). Take the mean. ∎

**Theorem B6.2 (ONE READER).** Let the number of layers be arbitrary. (a) If R(m) ≤ A·m^α for all m with 1 < α < 2, then patchworks have O(n^β) members for every β > α. (b) If Σ_i sup_(v ≥ 2^i) r(v) is finite, they have o(n²) members.
*Proof idea.* Follow the largest piece from layer to layer until it has at most n/2 points. The side pieces can be thinned at random at each size so that one triangle of each survives, and all survivors have one set of common heights. This bounds the number of side pieces of each size by R. The rest is an induction on n. Full proof: file [proofs/P924.md](proofs/P924.md), part C.

---

## B7. Busy edges

The *degree* of an edge is the number of tetrahedra around it. For a triangulated 3-sphere with V corners and F tetrahedra call the k edges of largest degree at a corner its *busy* edges (all edges, if there are fewer). U_k is the number of pairs (corner a, tetrahedron T at a) such that T contains none of the k busy edges at a.

**Theorem B7 (ONE READER).** Every family of edge-disjoint triangles in every triangulated 3-sphere has at most
 2U_k + 8kV + 2DkV + 6F/D members, for all whole numbers k, D ≥ 1.
So if for every δ > 0 there is a k with U_k ≤ δV² for all convex shapes, the edge-disjoint triangle statement holds.

*Proof.* (1) The degrees add up to 6F, so at most 6F/D edges have degree ≥ D. Each lies in at most one member. The other members have three edges of degree < D. Call such a triangle *low*, and let T_D be their number.
(2) Let N_D be the number of tetrahedra without two opposite edges of degree ≥ D. In a tetrahedron that contains a low triangle each pair of opposite edges has one edge in this triangle. So the tetrahedron is counted in N_D. Each low triangle lies in two tetrahedra, and a tetrahedron has four triangles. So T_D ≤ 2N_D.
(3) N_D ≤ U_k + 4kV + DkV: All but U_k tetrahedra contain at each corner a busy edge of that corner. Edges of a tetrahedron that reach all four corners contain two opposite edges, or the three edges at one corner. In the second case let h be this corner and a, b, c the others. Then abc is a triangle in the link of h, and a, b, c are among the d_h busy neighbours of h. The link is a triangulated 2-sphere, so there are at most 2d_h such triangles. The numbers d_h add up to at most 2kV. This gives at most 4kV tetrahedra. In the first case, if the tetrahedron is counted in N_D, one of the two busy edges has degree < D. There are at most kV busy edges, so at most D·kV tetrahedra.
(4) For the last sentence use F ≤ V(V−3)/2. Choose k for a given δ, then D of order 1/δ, then V large. ∎

Whether convex shapes satisfy the condition is open. In our data U_8 ≤ 0.04·V² for all convex shapes measured (up to 249 corners), and it grows to 0.2·V² and more for non-convex spheres with many edge-disjoint triangles (EXACT counts on examples, no proof).

---

## B8. One group of points on a line

**Position.** Rays in R⁴: hubs A_t = (0, 0, 1, t); B_j = (−1, −β_j, 0, b_j); C_k = (1, −γ_k, c_k, 0); all t, b_j, c_k > 0, all β_j + γ_k > 0, all c_k different. A member is a triangle (t, j, k). (Pak's points can be brought into this form.) Two members do not cross exactly if some linear function is negative on the corners of the first only, positive on the corners of the second only, and 0 on shared corners. Written out: there are numbers x, χ, η, ζ with

 (P) P_1 ≤ ζ ≤ P_2, (Q) Q_2 ≤ ζ ≤ Q_1, (A) t_1 x ≤ χ ≤ t_2 x, where P_i = b_i x − β_i η, Q_i = c_i χ + γ_i η,

strict for corners that are not shared. *Member 1 comes before member 2* if x > 0. If t_1 < t_2 and the members do not cross, then x > 0: (A) gives x ≥ 0; if x = 0, then χ = 0, (P) and (Q) give (β_1 + γ_1)η ≥ 0 ≥ (β_2 + γ_2)η, so all four numbers are 0, against the strict conditions.
A member is *descending* if b_j < c_k t. Its *depth* is the number of C-corners k′ with b_j/t < c_k′ ≤ c_k.

**(Good)** For all c_a < c_b and all j: c_b/(β_j + γ_b) ≥ c_a/(β_j + γ_a). (It is enough to ask it for the smallest β_j.)

**Lemma B8.1 (ONE READER).** Assume (Good). Let member 1 come before member 2 without crossing, c_1 < c_2 for their C-corners. Then b_2 > c_2·t_1 for the B-corner of member 2.
*Proof.* Q_2 < Q_1 gives (c_2 − c_1)χ < (γ_1 − γ_2)η, and χ ≥ t_1x > 0. So γ_1 ≠ γ_2. If γ_1 > γ_2, then η > 0. From Q_2 < ζ ≤ P_2: b_2x > c_2χ + (β_2 + γ_2)η > c_2t_1x. If γ_1 < γ_2, then η < 0. From P_1 ≤ ζ < Q_1: (β_1 + γ_1)|η| < c_1χ. With (c_2 − c_1)χ < (γ_2 − γ_1)|η| this gives c_2(β_1 + γ_1) < c_1(β_1 + γ_2), against (Good). ∎

**Theorem B8.2 (deep members are few; ONE READER).** Assume (Good). A family of descending members, no two of which cross or share two corners, has for every D ≥ 0 at most |B||C|/(D+1) + (2|A||B||C|)^(1/2) + |A| + |B| members of depth more than D.
*Proof.* Order C by c; the *rank* is the place in this order. Take the members of one B-corner j by growing hub, with C-corners κ_1, κ_2, …. By Lemma B8.1 the ranks fall strictly. (Otherwise b_j > c_κ′t > c_κt, and the earlier member would not be descending.) So the falls rank κ_i − rank κ_(i+1) add up to less than |C| for each j, and to less than |B||C| in all. (a) The last members of the B-corners: at most |B|. (b) Members x = (t, j, κ) with next member (t⁺, j, κ⁺) such that some member at the hub t has a C-corner with smaller c than κ⁺: Lemma B8.1 gives b_j > c_κ⁺·t, so the depth of x is at most its fall. So at most |B||C|/(D+1) of them have depth more than D. (c) The other members x: every member of the hub t has rank at least that of κ⁺. If the hub t has a_t such members, their ranks are different, so their falls are at least 0, 1, …, a_t − 1 in some order. So Σ a_t(a_t − 1)/2 < |B||C|, and with Σ a_t² ≥ (Σ a_t)²/|A| we get Σ a_t ≤ |A| + (2|A||B||C|)^(1/2). ∎

**Theorem B8.3 (ONE READER).** Assume (Good). A family of descending members without crossing, without two common corners and without a circle of three has at most 4.9·(|A||B||C|)^(1/2) + 2|A| + |B| members.
*Proof.* Use a bound for members of depth at most D: at most (2|A||B||C|)^(1/2) + D|A| (this is where circles of three are needed). Add Theorem B8.2 and take D = ⌈(|B||C|/|A|)^(1/2)⌉. The proof of the bound for small depth is in the file [proofs/P924.md](proofs/P924.md), part B (Theorems 5 and 5′). ∎

**Rising pairs.** Let c_a < c_b and γ_a < γ_b. The lines z = c − γs of the two C-corners cross at the point X = (s_X, z_X), s_X = (c_b − c_a)/(γ_b − γ_a) > 0, z_X = c_a − γ_a s_X. Put θ_j(a, b) = z_X − β_j s_X.

**Lemma B8.4 (passing times; ONE READER).** Let member 1 come before member 2 without crossing. (I) If their C-corners are a, b in this order, then b_1 < θ_1(a,b)·t_2 for the B-corner of member 1. (II) If their C-corners are b, a in this order, then b_2 > θ_2(a,b)·t_1 for the B-corner of member 2.
*Proof.* Divide by χ and put τ = χ/x, s = −η/χ, z = ζ/χ. Then t_1 ≤ τ ≤ t_2, b_1/τ + β_1s ≤ z ≤ b_2/τ + β_2s, and z lies strictly between the two C-lines, above that of member 2 and below that of member 1. (I): c_b − γ_bs < z < c_a − γ_as gives s > s_X. So b_1/τ + β_1s_X − z_X ≤ −(β_1 + γ_a)(s − s_X) < 0, that is b_1/τ < θ_1, and τ ≤ t_2. (II): in the same way s < s_X and b_2/τ > θ_2, and τ ≥ t_1. ∎

**Theorem B8.5 (ONE READER).** Let γ grow strictly with c. Suppose that b_j ≤ θ_j(a,b)·t_min for all j and all pairs of C-corners, or that b_j ≥ θ_j(a,b)·t_max for all j and all pairs. Then a family without crossings and without two common corners has at most |A| + |C| − 1 members.
*Proof.* In the first case (II) shows that a later member never has a smaller c. In the second case (I) shows that a later member never has a larger c. So the sets of C-corners used at the hubs, in the order of the hubs, overlap only in end points. Their sizes add up to at most |A| + |C| − 1. Members of one hub have different C-corners. ∎

What lies between the two cases of Theorem B8.5 is open for families without common heights. For faces of one convex shape, and for order n² without a rate, see Addendum 54.

---

## B9. General facts about limits and other forms

**B9.1 Null-face theorem (ONE READER).** Let K be a closed convex cone in R⁵, μ a probability measure on K, and ν a measure on triples (a, b, x) of K whose three pair marginals are absolutely continuous with respect to μ × μ. Then for almost every triple (with respect to ν) every linear function that is ≥ 0 on K, not 0, and 0 at a, b, x has positive μ-measure on its zero set.
*Use.* If a sequence of shapes had families with more than εn² members, a limit of the point sets would have to put positive mass on a supporting hyperplane. So families of order n² are impossible for sequences of point sets whose limits charge no supporting hyperplane, for example points spread out on fixed analytic arcs that do not lie in hyperplanes.
*The theorem is false in R⁶.* Take the cone of positive semidefinite 3 × 3 matrices, μ the distribution of vvᵀ for v uniform on the 2-sphere, and ν the distribution of (vvᵀ, wwᵀ, uuᵀ) for v, w, u uniform on a random great circle.
Full proof: file [proofs/P654.md](proofs/P654.md), clean proof (about one page and a half).

**B9.2 Circle form (ONE READER).** Let X be n points in general position in R⁴ with general coordinates (x1, x2, α, β). For an angle φ let D_φ be the division of the plane point set (x1, x2) by lower faces for the heights α·cos φ + β·sin φ. A triangle is a face of conv X exactly if it occurs in D_φ for some φ. The set of these φ is one open arc. The lengths of the arcs of all faces add up to at most 2π(2n − 5).
*Proof.* The functions that are 0 on a face T and positive elsewhere form an open pointed cone of dimension 2. Its projection to the (α, β)-parts is one-to-one for general coordinates, so it is a convex sector with an angle less than π. A function with (α, β)-part s·(cos φ, sin φ), s > 0, that is smallest exactly on T shows T as a lower face in D_φ, and the other way round. A division of n points of the plane has at most 2n − 5 triangles. Integrate over φ. ∎
So a family with N members has an average arc of at most 4πn/N. The same holds for shapes one dimension higher. So this form alone cannot decide the question.

**B9.3 Shapes with all corners on a round 3-sphere (ONE READER).** Let c be the upper limit of L_s(n)/n², where L_s is L for such shapes, and suppose c > 0. Take largest families and move each point set by a Möbius map of the sphere so that its points add up to 0 (possible for at least three different points). Then in every limit a single point has mass at most 1/2, and at least half of the triples of the limit do not have all three corners at one point.
*Proof.* Möbius maps are projective maps that keep the ball, so they keep faces. If a point v has mass m, then 0 = ∫ v·x dμ ≥ m − (1 − m). So m ≤ 1/2. Members with all corners near a point of mass m_i are a family of a shape of the same kind, so they carry at most the share c·m_i². And Σ c·m_i² ≤ c·max m_i ≤ c/2. ∎
*Exact examples:* 2,178 members on 1,322 points, 5,122 on 2,664, 11,778 on 5,350, 26,626 on 10,724, all on a round sphere (EXACT, two programs).

---

## B10. Two theorems on the model problem that hold for more general weights

The *model problem* has finite sets P, P′, B in 3-space. A member is an edge from a sum p + p′ to a point b of the convex hull of (P + P′) ∪ B, and in a family all pairs (p,p′), (p,b), (p′,b) are different. Addendum 54 proves o(n²) for it. The two statements here were proved earlier. They cover weights and give explicit bounds. The points b are the *hubs*. The *walls* of P are the borders between the directions in which different points of P are extreme. In a flat chart the member lies where the border of the region of a hub meets one cell of P and one cell of P′.

**Theorem B10.1 (TWO READERS).** Take a unit square and the square of side 2 with the same centre. Suppose that in the larger square every convex arc of length l crosses at most ρl + c_0 walls of P, and at most as many of P′, with c_0 ≥ 1 and ρ ≤ C_1n. Then for every κ > 0 a family has at most κρn + C(κ, C_1, c_0)·n members with their place in the unit square. This stays true if the points of P′ are multiplied by a factor that depends on the hub. So such families have o(n²) members.
*Proof idea.* Throw away members in large cells, near ends of walls, and at places where a hub border meets a wall at a small angle or turns fast. For the others look at a thin sector of directions at the member. If the region of the hub contains this sector, exposed members near each other lie almost on a line and are few. If not, one wall would have to bend the hub function so strongly that two walls of one family would cross. Full proof: file [proofs/P677.md](proofs/P677.md), clean proof.

**Theorem B10.2 (ONE READER).** Let U be a convex window with a bounded number of sides, and let all walls of P and P′ that meet U have slope between −1 and 1. Let X be the number of crossings of a P-wall with a P′-wall in U. Then a family has at most C(n + (nX)^(1/2)) members in U at which the hub border has slope at least 7. No condition on the sizes of the bends at the walls is needed.
*Proof idea.* Along a steep border the hub function bends. Between two neighbouring steep borders a wall must collect this bend from crossings with walls of the other set. If it meets only walls that the border itself crosses, the bend is too small. So the wall has to leave towards the ends of the border, and this costs many crossings. Full proof: file [proofs/P684.md](proofs/P684.md), section 1.

---

## B11. Exact examples for small sizes

**Largest families for few corners.** The upper bound of B4.5, from counting pairs at each corner, is reached for n = 7, 9, 10 and 12: L(7) = 7, L(9) = 12 (every pair of the 9 corners lies in exactly one member), L(10) = 13, L(12) = 20. Upper bounds as in B4.5; the examples are exact (two programs).

**Lower bounds for L(n) (EXACT examples found by search; not claimed to be best):**

| n | 15 | 20 | 25 | 30 | 40 | 50 | 60 |
|---|---|---|---|---|---|---|---|
| L(n) ≥ | 30 | 48 | 67 | 83 | 116 | 147 | 183 |

**Model problem (B10), n points in each of P, P′, B, largest family λ(n) (EXACT, two programs each):** λ(n) = n² for n = 2, 3, 4. Lower bounds:

| n | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| λ(n) ≥ | 20 | 25 | 29 | 36 | 39 | 44 | 61 | 71 | 86 |

Divided by n^(3/2) the values fall from 2.0 at n = 4 to between 1.34 and 1.47 for n = 9 to 16. For large n the best known examples have order n^(3/2) in both problems. For L(n) this order is due to Nevo, Santos and Wilson.

---

## What Lean covers

Nothing in this part is checked in Lean.

## What is quoted

| theorem | where used | read? |
|---|---|---|
| J. Matoušek, *Reporting points in halfspaces*, Comput. Geom. 2 (1992) 169 to 186 (shallow cutting lemma) | B2 | not the paper itself; as quoted in Har-Peled, Kaplan, Sharir (arXiv 1601.04755) and Chan, Tsakalidis (SoCG 2015) |
| Motzkin's transposition theorem | B5.2 | standard, no source looked up |
| crossing lemma for graphs, constant 1/64 | B5.5 | standard, no source looked up |
| I. Pak, hexagon:2612.06757 (23 Dec 2026): order n² free triangles in 3-space | B5.1, B5.4, remarks | web page and abstract; the coordinates are taken from there |
| E. Nevo, F. Santos, S. Wilson, *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x (arXiv 1408.3501): order n^(3/2) | B11 | relevant parts of arXiv version 1; journal version not compared |
| Möbius balancing of points on a sphere | B9.3 | standard; citation not checked |
| Fubini, Lusin, differentiation of measures | B9.1 | textbook facts |

## Credit

The question for polytopes and maps is Bihan's (arXiv 2610.29808 and 2611.34336). Order n² triangles in 3-space, on which several remarks rest, are due to Pak (hexagon:2612.06757). The order n^(3/2) for edge-disjoint faces of convex shapes, and the method of stripes and local choices behind many examples, are due to Nevo, Santos and Wilson. That faces of one convex shape never overlap in a circle, of any length, is Edelsbrunner's acyclicity theorem (*An acyclicity theorem for cell complexes in d dimension*, Combinatorica 10 (1990), doi 10.1007/BF02122779; seen as quoted by others). That "no circle" is not enough for heights in larger families is also in the literature (Jaume, Rote, arXiv 1310.4372). The honeycomb and the polygon form were found by Claude.

## Literature

- **B5.2:** we found no earlier source for the direction "no common heights, then a circle" for three triangles (search of 2026-12-25). The other direction is Edelsbrunner's.
- **B4:** monotone sequences are, as far as we know, the triangulations of the cyclic 3-polytope, and there is a literature on them (higher Bruhat orders; Manin and Schechtman, Ziegler, Rambau). We have not opened these papers for this purpose. For the polygon with moving heights a short search was made on 2026-12-25 (two web searches, one OpenAlex search, 15 titles): we found no earlier source; the search was short. Work on divisions that change with time or weights exists (Edelsbrunner and Shah 1996; Vigo Anglada, Pla, Cotrina 2002; Kaplan, Rubin, Sharir 2010); by title, none counts edge-disjoint triangles.
- **B1:** two web searches and one OpenAlex search (20 titles) on 2026-12-25: we found no earlier source; the search was short.
- **B9.1:** only one web query has been made for this statement; it found nothing.
- **B2, B3, B5.1, B5.4, B5.5, B5.6, B6, B7, B8, B9.2, B9.3, B10:** no literature search has been made for these statements. B2 is a direct use of a standard tool. Parts of B5.1, B9.2 and B9.3 may well be known.
- MathSciNet and Google Scholar have never been searched. zbMATH and X were not searched for the statements of this part.

## What is not claimed

- Nothing here proves the edge-disjoint triangle statement or c\* = 1/8. Nothing here refutes them.
- B4 speaks only about shapes with an edge joined to every corner, and the question for them is open. The six-triangle theorem does not bound the size of a family; it forbids one order of time for one pattern.
- B1 and B3 cover special classes of point sets. B8 covers one position of three groups. B6 says only that patching cannot help if the statement is true.
- The condition of B7 is not proved.
- Small exact values (B4.5, B11) say nothing about the growth.
- "No example found" is never a proof.

## Checks

| statement | readers and programs |
|---|---|
| B1 | found by a solver (window D), checked by judges J3, J4 and reader B382. Pages P868 |
| B2 | reader B383, given the quoted lemma. P867 |
| B3 | Lemma 1 (with a smaller κ) and Lemma 2 found by a solver, read by J3, J4, B383. The constant κ used here and the count in the form of Theorem B3 are B383's own; they were derived again by reader B546. The form for boxes was the solver's and was confirmed by B383. Exact tests on sets of 80 and 90 points: 2,418 faces, no exception. P867 |
| B4.1, B4.2 | B381; B4.2 also derived again by a second helper; the version with k by B385. P864, P869. The written-out proof of B4.1 was made for this text and derived again by reader B546, who closed one gap (times outside 0 to 1) |
| B4.3 | hand proof found by machine; B390 (own program and own chain of 8 steps), B391 (line by line, second list too). Three programs for "impossible"; 720 orders by B390, B391, B392. P873, P874. Repeated for this text by plain forcing: contradiction for the list, none if one triangle is left out, 452 of 720 orders |
| B4.4 | proofs by B386 and B387, read by B393; exact to A = 64. P869, P870, P875 |
| B4.5 | m ≤ 10: B392. m = 11, 12: three checkers, and B546 with an own program. P874, P875. Both examples checked again for this text with a fourth program |
| B4.6 | helper and reader B394, two encodings, several solvers; B394's written hand proof has one author. P875 |
| B5.1 | B343, B427. P824 |
| B5.2, B5.3 | B440 (three triangles, and the remark for more), B384 (k triangles, own programs, 8,890 exact triples). P922, P866. The four triangles checked again for this text (z3, exact) |
| B5.4 | B342, B426; examples for the order: B426, read by B429. P823, P903 |
| B5.5 | B443, B523. B5.6: B443. P924 |
| B6 | B443, with repairs worked in. P924 |
| B7 | B440 (part 3 of the proof), B380 and B423 (part 2). P922, P860 |
| B8 | B460 (B8.1 to B8.3), B461 (B8.4, B8.5); the bound for small depth B442, B460. Exact tests without failure: 6,000 pairs for B8.1, 3,435 crossing-free pairs for B8.4. P941, P942, P924 |
| B9.1 | B130. P654. B9.2, B9.3: B187; largest examples also B213. P688 |
| B10.1 | B165, B169, and an audit. P677. B10.2: B181. P684 |
| B11 | L(n): P656, P659, P665, P700, P802, P903 (R4, B199, B428). λ(n): P684 (1a, B179), P700 (R4, B199) |

## Files

- `proofs/`: the parts of the working pages P651, P654, P677, P684, P869, P870, P875 and P924 that are cited here, with the readers' reports on them. Other page numbers named above are pages of ours that are not public.
- `data/r2_m11_17.json`, `data/r2_m12_19.json`: 17 edge-disjoint triangles on 11 corners, 19 on 12.
- `check/six.py`, `check/fam.py`, `check/four.py`, `check/tworow.py`: small programs written for this text.
- Reports of the readers and their programs: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md).
